{-# OPTIONS --without-K --safe #-}

-- Cutflow & inefficiency scale-factor backend algebra.
--
-- Closes the `TODO`s in `haskell-atlas` (`src/Atlas/Histogramming.hs` and
-- `src/Atlas/PhysObj.hs`) where failing a cut dropped inefficiency scale
-- factors. Every `when` / `branch` records BOTH `passW` and `failW` (plus
-- unweighted `passN` / `failN` counts), making cutflow efficiencies exact and
-- composable via a pointwise commutative monoid. Cutflows are NOMINAL only:
-- every `varied` takes its nominal value.
module HEP.Backend.Cutflow where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Maybe.Base using (nothing)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _*_)
open import Data.String.Base using (String)

open import HEP.DSL.Types using (Schema; Event; Row; row; weight; joinPath)
open import HEP.DSL.Analysis using (Analysis)
open import HEP.DSL.Algebra using (AnalysisAlg; foldAnalysis)
open import HEP.Backend.Eval using (evalExpr)

-- Pass/fail weighted and unweighted counts at a cut or channel.
record CutEntry : Set where
  constructor mkCutEntry
  field
    cutPath : String
    passN   : ℕ
    failN   : ℕ
    passW   : ℚ
    failW   : ℚ

open CutEntry public

-- Context carried through cutflow evaluation: (row, channel path, weight).
record CutCtx (Γ : Schema) : Set where
  constructor mkCutCtx
  field
    cRow    : Row Γ
    cPath   : String
    cWeight : ℚ

open CutCtx public

CutflowM : Schema → Set
CutflowM Γ = CutCtx Γ → List CutEntry

private
  cutEntry : String → Bool → ℚ → CutEntry
  cutEntry path p w =
    if p then mkCutEntry path 1 0 w 0ℚ else mkCutEntry path 0 1 0ℚ w

-- Cutflow backend algebra:
--   * `onBranch` records the condition's pass/fail like `onWhen` (pass = the
--     then-arm was taken) and then descends into the selected arm.
--   * `onWhen` records (pass=1, fail=0, passW=w, failW=0) when the cut passes,
--     and (pass=0, fail=1, passW=0, failW=w) when the cut fails — preserving
--     the accumulated SF weight `w` even on failure!
--   * `onSF` updates the running weight before descending into children.
cutflowAlg : ∀ {Γ} → AnalysisAlg Γ (CutflowM Γ)
cutflowAlg = record
  { onEmpty  = λ _ → []
  ; onPar    = λ a b ctx → a ctx ++ b ctx
  ; onChan   = λ label body ctx →
                 body (record ctx { cPath = joinPath (cPath ctx) label })
  ; onWhen   = λ cond body ctx →
                 let p = evalExpr nothing (cRow ctx) cond
                 in cutEntry (cPath ctx) p (cWeight ctx)
                      ∷ (if p then body ctx else [])
  ; onBranch = λ cond t f ctx →
                 let p = evalExpr nothing (cRow ctx) cond
                 in cutEntry (cPath ctx) p (cWeight ctx)
                      ∷ (if p then t ctx else f ctx)
  ; onSF     = λ _ wExpr body ctx →
                 body (record ctx { cWeight = cWeight ctx * evalExpr nothing (cRow ctx) wExpr })
  ; onHist1D = λ _ _ _ _ → []
  }

evalCutflow : ∀ {Γ} → Analysis Γ → Event Γ → List CutEntry
evalCutflow a e = foldAnalysis cutflowAlg a (mkCutCtx (row e) "" (weight e))

-- Merge two aligned cutflow entries pointwise (same associative-commutative
-- monoid pattern as `mergeHist` / `hadd`).
mergeCutEntry : CutEntry → CutEntry → CutEntry
mergeCutEntry a b = mkCutEntry
  (cutPath a)
  (passN a ℕ.+ passN b)
  (failN a ℕ.+ failN b)
  (passW a + passW b)
  (failW a + failW b)

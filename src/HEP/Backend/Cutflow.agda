{-# OPTIONS --without-K --safe #-}

-- Cutflow & inefficiency scale-factor backend algebra.
--
-- Closes the `TODO`s in `haskell-atlas` (`src/Atlas/Histogramming.hs` and
-- `src/Atlas/PhysObj.hs`) where failing a cut dropped inefficiency scale
-- factors. Every `when` / `branch` records BOTH `passW` and `failW` (plus
-- unweighted `passN` / `failN` counts), making cutflow efficiencies exact and
-- composable via a pointwise commutative monoid.
module HEP.Backend.Cutflow where

open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.Nat.Base using (ℕ; _+_; _*_)
open import Data.String.Base using (String) renaming (_++_ to _++ₛ_)

open import HEP.DSL.Types using (Event; weight)
open import HEP.DSL.Analysis using (Expr; Analysis)
open import HEP.DSL.Algebra using (AnalysisAlg; foldAnalysis)
open import HEP.Backend.Eval using (evalExpr; asBool; asNat)

-- Pass/fail weighted and unweighted counts at a cut or channel.
record CutEntry : Set where
  constructor mkCutEntry
  field
    cutPath : String
    passN   : ℕ
    failN   : ℕ
    passW   : ℕ
    failW   : ℕ

open CutEntry public

-- Context carried through cutflow evaluation: (event, channel path, weight).
record CutCtx : Set where
  constructor mkCutCtx
  field
    cEvent  : Event ℕ
    cPath   : String
    cWeight : ℕ

open CutCtx public

CutflowM : Set
CutflowM = CutCtx → List CutEntry

private
  joinPath : String → String → String
  joinPath "" name = name
  joinPath p  name = p ++ₛ "/" ++ₛ name

  ifBool : ∀ {A : Set} → Bool → A → A → A
  ifBool true  x _ = x
  ifBool false _ y = y

-- Cutflow backend algebra:
--   * `onBranch` records the condition's pass/fail like `onWhen` (pass = the
--     then-arm was taken) and then descends into the selected arm.
--   * `onWhen` records (pass=1, fail=0, passW=w, failW=0) when the cut passes,
--     and (pass=0, fail=1, passW=0, failW=w) when the cut fails — preserving
--     the accumulated SF weight `w` even on failure!
--   * `onSF` updates the running weight before descending into children.
cutflowAlg : AnalysisAlg CutflowM
cutflowAlg = record
  { onEmpty  = λ _ → []
  ; onPar    = λ a b ctx → a ctx ++ b ctx
  ; onChan   = λ label body ctx →
                 body (record ctx { cPath = joinPath (cPath ctx) label })
  ; onWhen   = λ cond body ctx →
                 let w = cWeight ctx
                     p = asBool (evalExpr (cEvent ctx) cond)
                     entry = ifBool p
                       (mkCutEntry (cPath ctx) 1 0 w 0)
                       (mkCutEntry (cPath ctx) 0 1 0 w)
                 in entry ∷ ifBool p (body ctx) []
  ; onBranch = λ cond t f ctx →
                 let w = cWeight ctx
                     p = asBool (evalExpr (cEvent ctx) cond)
                     entry = ifBool p
                       (mkCutEntry (cPath ctx) 1 0 w 0)
                       (mkCutEntry (cPath ctx) 0 1 0 w)
                 in entry ∷ ifBool p (t ctx) (f ctx)
  ; onSF     = λ _ wExpr body ctx →
                 let sfVal = asNat (evalExpr (cEvent ctx) wExpr)
                 in body (record ctx { cWeight = cWeight ctx * sfVal })
  ; onVar    = λ _ body ctx → body ctx
  ; onHist1D = λ _ _ _ _ → []
  }

evalCutflow : Analysis → Event ℕ → List CutEntry
evalCutflow a e = foldAnalysis cutflowAlg a (mkCutCtx e "" (weight e))

-- Merge two aligned cutflow entries pointwise (same associative-commutative
-- monoid pattern as `mergeHist` / `hadd`).
mergeCutEntry : CutEntry → CutEntry → CutEntry
mergeCutEntry a b = mkCutEntry
  (cutPath a)
  (passN a + passN b)
  (failN a + failN b)
  (passW a + passW b)
  (failW a + failW b)

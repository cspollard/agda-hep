{-# OPTIONS --without-K --safe #-}

-- Cutflow & inefficiency scale-factor backend algebra.
--
-- Closes the `TODO`s in `haskell-atlas` (`src/Atlas/Histogramming.hs` and
-- `src/Atlas/PhysObj.hs`) where failing a cut dropped inefficiency scale
-- factors. Every `tally` (and so every `when` / `branch`) records BOTH `passW` and `failW` (plus
-- unweighted `passN` / `failN` counts).
--
-- There is one cutflow per variation, as for histograms. Every event yields the
-- same list of entries, one per cut in the analysis and in the order written
-- (all zero where an outer cut was not passed), so cutflows of different events
-- merge entry by entry and different variations can be compared line by line.
--
-- This is a direct evaluator. The specification is
-- `HEP.Semantics.Specification`, and `HEP.Semantics.Meaning.Cutflow` proves that
-- this agrees with it where the rows have distinct keys, as they do for every
-- analysis that compiles.
module HEP.Backend.Cutflow where

open import Data.Bool.Base using (Bool; true; false; _∧_; not; if_then_else_)
open import Data.List.Base
  using (List; []; _∷_; _++_; map; concatMap; foldl; zipWith; filterᵇ)
open import Data.Maybe.Base using (nothing)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _*_)
open import Data.String.Base using (String)

open import HEP.DSL.Types using (Schema; Event; Row; row; weight; joinPath)
open import HEP.DSL.Analysis
open import HEP.DSL.Algebra using (AnalysisAlg; foldAnalysis)
open import HEP.DSL.Point using (Point)
open import HEP.DSL.Variations using (universes; defaultPoints)
open import HEP.DSL.Generators using (belowᵍ)
open import HEP.Semantics.Generators using (gen)
open import HEP.Semantics.Weighted using (W)
open import HEP.Semantics.Output using (Payload; fillᵖ; tickᵖ; notedᵖ; payloadˡ)

open import HEP.DSL.Sites public using (cutSites)
open import HEP.Semantics.Output public
  using (module CutEntry; CutEntry; mkCutEntry; cutVar; cutPath; cutName; passN; failN; passW; failW)

-- Context carried through cutflow evaluation.
record CutCtx (Γ : Schema) : Set where
  constructor mkCutCtx
  field
    cRow     : Row Γ
    cPath    : String
    cWeight  : ℚ
    cVar     : Point
    cReached : Bool      -- did the event pass every enclosing cut?

open CutCtx public

CutflowM : Schema → Set
CutflowM Γ = CutCtx Γ → List CutEntry

-- The line one event contributes at one cut: it counts only if every enclosing
-- cut was passed (`reached`), and then as a pass or a fail.
cutEntry : Point → String → String → ℚ → Bool → Bool → CutEntry
cutEntry u path name w reached p =
  if reached
  then (if p then mkCutEntry u path name 1 0 w 0ℚ else mkCutEntry u path name 0 1 0ℚ w)
  else mkCutEntry u path name 0 0 0ℚ 0ℚ

-- Merge two entries for the same cut (same associative-commutative monoid
-- pattern as `mergeHist` / `hadd`).
mergeCutEntry : CutEntry → CutEntry → CutEntry
mergeCutEntry a b = mkCutEntry
  (cutVar a)
  (cutPath a)
  (cutName a)
  (passN a ℕ.+ passN b)
  (failN a ℕ.+ failN b)
  (passW a + passW b)
  (failW a + failW b)

-- A table with nothing counted.
zeroRows : Point → List (String × String) → List CutEntry
zeroRows u = map (λ (p , n) → mkCutEntry u p n 0 0 0ℚ 0ℚ)

-- The tables of some rows, added up line by line; `zero` if there are none.
addRows : List CutEntry → List (List CutEntry) → List CutEntry
addRows zero []       = zero
addRows zero (t ∷ ts) = foldl (zipWith mergeCutEntry) t ts

-- The line a leaf's record adds to the cutflow, if it is a tick.
tickEntry : Point → String → ℚ → Bool → Payload → List CutEntry
tickEntry u path w reached (fillᵖ _ _ _) = []
tickEntry u path w reached (tickᵖ n p)   = cutEntry u path n w reached p ∷ []
tickEntry u path w reached (notedᵖ _ _ _) = []

-- The context of a row that a generator gives.
rowCtxᶜ : ∀ {Γ Δ} → CutCtx Γ → W × Row Δ → CutCtx Δ
rowCtxᶜ ctx ((p , w) , r) =
  mkCutCtx r (foldl joinPath (cPath ctx) p) (cWeight ctx * w) (cVar ctx) (cReached ctx)

-- Cutflow backend algebra:
--   * a tick records pass or fail, with the accumulated SF weight even on
--     failure;
--   * a generator's action adds up the body over the rows the generator gives.
--     With no rows, as after a failed cut or over no objects, the body's lines
--     are there with nothing counted (`cutSites`).
cutflowAlg : AnalysisAlg CutflowM
cutflowAlg = record
  { onEmpty = λ _ → []
  ; onPar   = λ a b ctx → a ctx ++ b ctx
  ; onLeaf  = λ l ctx →
                concatMap (tickEntry (cVar ctx) (cPath ctx) (cWeight ctx) (cReached ctx))
                  (payloadˡ (cVar ctx) l (cRow ctx))
  ; onAct   = λ g a body ctx →
                addRows (zeroRows (cVar ctx) (cutSites (belowᵍ (cPath ctx) g) a))
                  (map (λ y → body (rowCtxᶜ ctx y)) (gen (cVar ctx) g (cRow ctx)))
  }

-- One event, under each point of `universes vs`.
cutflowUnder : ∀ {Γ} → List Point → Analysis Γ → Event Γ → List CutEntry
cutflowUnder vs a e =
  concatMap (λ u → foldAnalysis cutflowAlg a (mkCutCtx (row e) "" (weight e) u true))
            (universes vs)

evalCutflow : ∀ {Γ} → Analysis Γ → Event Γ → List CutEntry
evalCutflow a = cutflowUnder (defaultPoints a) a

-- Every row with nothing counted: the cutflow of no events.
zeroCutflow : ∀ {Γ} → Analysis Γ → List CutEntry
zeroCutflow a =
  concatMap (λ u → zeroRows u (cutSites "" a)) (universes (defaultPoints a))

-- The cutflow of a stream of events.
cutflowStream : ∀ {Γ} → Analysis Γ → List (Event Γ) → List CutEntry
cutflowStream a []       = zeroCutflow a
cutflowStream a (e ∷ es) =
  foldl (λ t e′ → zipWith mergeCutEntry t (evalCutflow a e′)) (evalCutflow a e) es

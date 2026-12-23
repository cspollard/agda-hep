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
module HEP.Backend.Cutflow where

open import Data.Bool.Base using (Bool; true; false; _∧_; not; if_then_else_)
open import Data.List.Base
  using (List; []; _∷_; _++_; map; concatMap; foldl; zipWith; filterᵇ)
open import Data.Maybe.Base using (nothing)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _*_)
open import Data.String.Base using (String)

open import HEP.DSL.Types
  using (Schema; Event; Row; row; weight; joinPath; inner; ORow; innerRow; zeroObj;
         lookupRow; bindRow; _∷_; [])
open import HEP.DSL.Analysis
open import HEP.DSL.Algebra using (AnalysisAlg; foldAnalysis)
open import HEP.DSL.Variations using (Universe; universes; variations)
open import HEP.Backend.Eval using (evalExpr; evalExprs; ⟦_⟧⇒)

-- Pass/fail weighted and unweighted counts at one cut, in one universe.
record CutEntry : Set where
  constructor mkCutEntry
  field
    cutVar  : Universe
    cutPath : String    -- channel path
    cutName : String    -- the name the analysis gives the row
    passN   : ℕ
    failN   : ℕ
    passW   : ℚ
    failW   : ℚ

open CutEntry public

-- Context carried through cutflow evaluation.
record CutCtx (Γ : Schema) : Set where
  constructor mkCutCtx
  field
    cRow     : Row Γ
    cPath    : String
    cWeight  : ℚ
    cVar     : Universe
    cReached : Bool      -- did the event pass every enclosing cut?

open CutCtx public

CutflowM : Schema → Set
CutflowM Γ = CutCtx Γ → List CutEntry

-- The line one event contributes at one cut: it counts only if every enclosing
-- cut was passed (`reached`), and then as a pass or a fail.
cutEntry : Universe → String → String → ℚ → Bool → Bool → CutEntry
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

private
  entryAt : ∀ {Γ} → CutCtx Γ → String → Bool → CutEntry
  entryAt ctx name =
    cutEntry (cVar ctx) (cPath ctx) name (cWeight ctx) (cReached ctx)

  below : ∀ {Γ} → Bool → CutCtx Γ → CutCtx Γ
  below p ctx = record ctx { cReached = cReached ctx ∧ p }

-- Cutflow backend algebra:
--   * `onTally` records pass or fail, with the accumulated SF weight even on
--     failure.
--   * `onGuard` visits its body, which counts only if the cut passed.
--   * `onSF` updates the running weight before descending into children.
cutflowAlg : AnalysisAlg CutflowM
cutflowAlg = record
  { onEmpty  = λ _ → []
  ; onPar    = λ a b ctx → a ctx ++ b ctx
  ; onChan   = λ label body ctx →
                 body (record ctx { cPath = joinPath (cPath ctx) label })
  ; onGuard  = λ cond body ctx →
                 body (below (evalExpr (cVar ctx) (cRow ctx) cond) ctx)
  ; onTally  = λ name cond ctx →
                 entryAt ctx name (evalExpr (cVar ctx) (cRow ctx) cond) ∷ []
  ; onSF     = λ _ wExpr body ctx →
                 body (record ctx
                   { cWeight = cWeight ctx * evalExpr (cVar ctx) (cRow ctx) wExpr })
  ; onHist1D = λ _ _ _ _ → []
  -- A cut inside `each` counts objects. The blank object gives the body's
  -- lines with nothing counted, which is the result when there are none.
  ; onEach   = λ {_} {fs} c es body ctx →
                 let bound = bindRow (evalExprs (cVar ctx) (cRow ctx) es) (cRow ctx)
                     at : ORow fs → Bool → CutCtx (inner fs _)
                     at o reached = mkCutCtx (innerRow {fs} o bound) (cPath ctx)
                                             (cWeight ctx) (cVar ctx) reached
                 in foldl (λ t o → zipWith mergeCutEntry t (body (at o (cReached ctx))))
                          (body (at zeroObj false))
                          (lookupRow (cRow ctx) c)
  ; onLet    = λ es body ctx →
                 body (mkCutCtx (bindRow (evalExprs (cVar ctx) (cRow ctx) es) (cRow ctx))
                                (cPath ctx) (cWeight ctx) (cVar ctx) (cReached ctx))
  ; onArr    = λ f body ctx →
                 body (mkCutCtx (⟦ f ⟧⇒ (cVar ctx) (cRow ctx))
                                (cPath ctx) (cWeight ctx) (cVar ctx) (cReached ctx))
  }

-- The cuts of `a`, placed at channel path `p`, as (path, name), in the
-- order of its cutflow (`HEP.Semantics.Dependence.cutflow-sites`). Kernels use
-- the position in this list as the cut's row.
cutSites : ∀ {Γ} → String → Analysis Γ → List (String × String)
cutSites p empty          = []
cutSites p (a ∥ b)        = cutSites p a ++ cutSites p b
cutSites p (channel s a)  = cutSites (joinPath p s) a
cutSites p (guard c a)    = cutSites p a
cutSites p (tally n c)    = (p , n) ∷ []
cutSites p (withSF k w a) = cutSites p a
cutSites p (hist1D n x e) = []
cutSites p (each c es a)  = cutSites p a
cutSites p (bind es a)    = cutSites p a
cutSites p (along f a)    = cutSites p a

-- One event, under each universe in `universes vs`.
cutflowUnder : ∀ {Γ} → List ℕ → Analysis Γ → Event Γ → List CutEntry
cutflowUnder vs a e =
  concatMap (λ u → foldAnalysis cutflowAlg a (mkCutCtx (row e) "" (weight e) u true))
            (universes vs)

evalCutflow : ∀ {Γ} → Analysis Γ → Event Γ → List CutEntry
evalCutflow a = cutflowUnder (variations a) a

-- The cutflow of a stream of events (no events: no entries).
cutflowStream : ∀ {Γ} → Analysis Γ → List (Event Γ) → List CutEntry
cutflowStream a []       = []
cutflowStream a (e ∷ es) =
  foldl (λ t e′ → zipWith mergeCutEntry t (evalCutflow a e′)) (evalCutflow a e) es

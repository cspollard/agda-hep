{-# OPTIONS --without-K --safe #-}

-- Static-analysis backend algebra (`Const M` Selective homomorphism).
--
-- Walks the entire `Analysis` AST WITHOUT executing any event and reports:
--   * all reachable histograms and their axes (static output tensor schema),
--   * all systematic variations any expression depends on (`HEP.DSL.Variations`),
--   * all scale-factor slot IDs touched,
--   * whether any SF slot is applied twice along a single execution path.
--     INVARIANT: `a ∥ b` evaluates both sides on the same event with the same
--     weight context, so siblings may freely use the same slot (each histogram
--     sees the SF once). Double counting is NESTING: `withSF k (… withSF k …)`.
--     `branch` arms are mutually exclusive, so they may share a slot too.
--   * `hasHistConflict`: two histograms with the same path but different axes
--     (they would alias one tensor slot).
module HEP.Backend.Static where

open import Data.Bool.Base using (Bool; true; false; _∨_; not; if_then_else_)
open import Data.Bool.ListAction using (any)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Nat.Base using (ℕ; _≤ᵇ_)
open import Data.Nat.Properties using (_≟_)
open import Data.Product using (_×_; _,_)
open import Data.String.Base using (String)
import Data.String.Properties as StrP
open import Relation.Nullary.Decidable using (yes; no; does)

open import HEP.DSL.Types using (Axis; nBins; sameAxis; joinPath)
open import HEP.DSL.Analysis using (Analysis)
open import HEP.DSL.Algebra using (AnalysisAlg; foldAnalysis)
open import HEP.DSL.Variations using (unionℕ; variations)
open import HEP.Core.Program using (Program; skip; _&_; guard; scale; put; each; moments; counts)
open import HEP.Core.Elaborate using (elaborate)

private
  elemℕ : ℕ → List ℕ → Bool
  elemℕ k = any (λ x → does (k ≟ x))

  insertUnique : ℕ → List ℕ → List ℕ
  insertUnique k xs with elemℕ k xs
  ... | true  = xs
  ... | false = k ∷ xs

-- On a clash (flagged separately) the axis with more bins is kept, so the
-- allocated tensor is large enough for both.
widerAxis : Axis → Axis → Axis
widerAxis x y = if nBins x ≤ᵇ nBins y then y else x

insertUniqueHist : (String × Axis) → List (String × Axis) → List (String × Axis)
insertUniqueHist h []               = h ∷ []
insertUniqueHist (k , x) ((nm , y) ∷ xs) with k StrP.≟ nm
... | yes _ = (nm , widerAxis x y) ∷ xs
... | no  _ = (nm , y) ∷ insertUniqueHist (k , x) xs

unionHists : List (String × Axis) → List (String × Axis) → List (String × Axis)
unionHists []       ys = ys
unionHists (x ∷ xs) ys = insertUniqueHist x (unionHists xs ys)

-- Same name, different axis.
histClash : (String × Axis) → List (String × Axis) → Bool
histClash _ [] = false
histClash (k , x) ((nm , y) ∷ xs) with k StrP.≟ nm
... | yes _ = not (sameAxis x y) ∨ histClash (k , x) xs
... | no  _ = histClash (k , x) xs

histConflict : List (String × Axis) → List (String × Axis) → Bool
histConflict xs ys = any (λ h → histClash h ys) xs

record StaticReport : Set where
  constructor mkReport
  field
    hists          : List (String × Axis)
    sfSlots        : List ℕ
    varIds         : List ℕ
    hasDuplicateSF : Bool
    hasHistConflict : Bool

open StaticReport public

emptyReport : StaticReport
emptyReport = mkReport [] [] [] false false

-- Combine two concurrent (parallel) reports. Siblings share one event and one
-- weight context, so SF overlap between them is NOT a double count.
mergePar : StaticReport → StaticReport → StaticReport
mergePar a b = mkReport
  (unionHists (hists a) (hists b))
  (unionℕ (sfSlots a) (sfSlots b))
  []
  (hasDuplicateSF a ∨ hasDuplicateSF b)
  (hasHistConflict a ∨ hasHistConflict b ∨ histConflict (hists a) (hists b))

-- Combine two mutually exclusive branches (`Selective` branch):
-- SF slots appearing in BOTH branches are NOT double-counted!
mergeBranch : StaticReport → StaticReport → StaticReport
mergeBranch a b = mkReport
  (unionHists (hists a) (hists b))
  (unionℕ (sfSlots a) (sfSlots b))
  []
  (hasDuplicateSF a ∨ hasDuplicateSF b)
  (hasHistConflict a ∨ hasHistConflict b ∨ histConflict (hists a) (hists b))

prefixHists : String → StaticReport → StaticReport
prefixHists p r = record r
  { hists = map (λ (name , x) → (joinPath p name , x)) (hists r) }

addSF : ℕ → StaticReport → StaticReport
addSF k r = record r
  { sfSlots        = insertUnique k (sfSlots r)
  ; hasDuplicateSF = hasDuplicateSF r ∨ elemℕ k (sfSlots r)
  }

-- The Static analysis backend as an `AnalysisAlg`.
staticAlg : AnalysisAlg (λ _ → StaticReport)
staticAlg = record
  { onEmpty  = emptyReport
  ; onPar    = mergePar
  ; onChan   = prefixHists
  ; onWhen   = λ _ r → r
  ; onBranch = λ _ t f → mergeBranch t f
  ; onSF     = λ k _ r → addSF k r
  ; onHist1D = λ name x _ → mkReport ((name , x) ∷ []) [] [] false false
  ; onEach   = λ _ _ r → r
  }

-- The histograms of a program, one per path.
programHists : ∀ {Γ} → Program Γ → List (String × Axis)
programHists skip                 = []
programHists (a & b)              = unionHists (programHists a) (programHists b)
programHists (guard c a)          = programHists a
programHists (scale v a)          = programHists a
programHists (put moments site e) = site ∷ []
programHists (put counts k e)     = []
programHists (each c es a)        = programHists a

-- `staticAlg` leaves `varIds` empty; they come from `variations`, the same
-- function that decides which universes the reference evaluator runs.
-- The histograms are read off the elaborated program rather than taken from
-- `staticAlg`, so their paths are the ones the evaluator and the kernels use.
analyze : ∀ {Γ} → Analysis Γ → StaticReport
analyze a = record (foldAnalysis staticAlg a)
  { hists = programHists (elaborate a) ; varIds = variations a }

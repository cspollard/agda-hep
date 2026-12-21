{-# OPTIONS --without-K --safe #-}

-- Static-analysis backend algebra (`Const M` Selective homomorphism).
--
-- Walks the entire `Analysis` AST WITHOUT executing any event and reports:
--   * all reachable histograms and bin counts (static output tensor schema),
--   * all systematic variation IDs touched (for sharing / dependency graphs),
--   * all scale-factor slot IDs touched,
--   * whether any SF slot is applied twice along a single execution path.
--     INVARIANT: `a ∥ b` evaluates both sides on the same event with the same
--     weight context, so siblings may freely use the same slot (each histogram
--     sees the SF once). Double counting is NESTING: `withSF k (… withSF k …)`.
--     `branch` arms are mutually exclusive, so they may share a slot too.
--   * `hasHistConflict`: two histograms with the same path but different bin
--     counts (they would alias one tensor slot).
--   * `hasNestedVar`: a `withVar` inside another `withVar`. Rule: nested
--     variation scopes are an ERROR (Eval/Kernel/Batch use the innermost one,
--     so the outer tag would silently be dropped for those fills).
module HEP.Backend.Static where

open import Data.Bool.Base using (Bool; true; false; _∨_; _∧_; not)
open import Data.Bool.ListAction using (any)
open import Data.List.Base using (List; []; _∷_; _++_; map; null)
open import Data.Nat.Base using (ℕ; _⊔_)
open import Data.Nat.Properties using (_≟_)
open import Data.Product using (_×_; _,_)
open import Data.String.Base using (String) renaming (_++_ to _++ₛ_)
import Data.String.Properties as StrP
open import Relation.Nullary.Decidable using (yes; no; does)

open import HEP.DSL.Analysis using (Analysis)
open import HEP.DSL.Algebra using (AnalysisAlg; foldAnalysis)

private
  elemℕ : ℕ → List ℕ → Bool
  elemℕ k = any (λ x → does (k ≟ x))

  insertUnique : ℕ → List ℕ → List ℕ
  insertUnique k xs with elemℕ k xs
  ... | true  = xs
  ... | false = k ∷ xs

  unionℕ : List ℕ → List ℕ → List ℕ
  unionℕ []       ys = ys
  unionℕ (x ∷ xs) ys = insertUnique x (unionℕ xs ys)

insertUniqueHist : (String × ℕ) → List (String × ℕ) → List (String × ℕ)
insertUniqueHist h []               = h ∷ []
insertUniqueHist (k , n) ((nm , m) ∷ xs) with k StrP.≟ nm
... | yes _ = (nm , n ⊔ m) ∷ xs
... | no  _ = (nm , m) ∷ insertUniqueHist (k , n) xs

unionHists : List (String × ℕ) → List (String × ℕ) → List (String × ℕ)
unionHists []       ys = ys
unionHists (x ∷ xs) ys = insertUniqueHist x (unionHists xs ys)

-- Same name, different bin count.
histClash : (String × ℕ) → List (String × ℕ) → Bool
histClash _ [] = false
histClash (k , n) ((nm , m) ∷ xs) with k StrP.≟ nm
... | yes _ = not (does (n ≟ m)) ∨ histClash (k , n) xs
... | no  _ = histClash (k , n) xs

histConflict : List (String × ℕ) → List (String × ℕ) → Bool
histConflict xs ys = any (λ h → histClash h ys) xs

record StaticReport : Set where
  constructor mkReport
  field
    hists          : List (String × ℕ)
    sfSlots        : List ℕ
    varIds         : List ℕ
    hasDuplicateSF : Bool
    hasHistConflict : Bool
    hasNestedVar   : Bool

open StaticReport public

emptyReport : StaticReport
emptyReport = mkReport [] [] [] false false false

-- Combine two concurrent (parallel) reports. Siblings share one event and one
-- weight context, so SF overlap between them is NOT a double count.
mergePar : StaticReport → StaticReport → StaticReport
mergePar a b = mkReport
  (unionHists (hists a) (hists b))
  (unionℕ (sfSlots a) (sfSlots b))
  (unionℕ (varIds a) (varIds b))
  (hasDuplicateSF a ∨ hasDuplicateSF b)
  (hasHistConflict a ∨ hasHistConflict b ∨ histConflict (hists a) (hists b))
  (hasNestedVar a ∨ hasNestedVar b)

-- Combine two mutually exclusive branches (`Selective` branch):
-- SF slots appearing in BOTH branches are NOT double-counted!
mergeBranch : StaticReport → StaticReport → StaticReport
mergeBranch a b = mkReport
  (unionHists (hists a) (hists b))
  (unionℕ (sfSlots a) (sfSlots b))
  (unionℕ (varIds a) (varIds b))
  (hasDuplicateSF a ∨ hasDuplicateSF b)
  (hasHistConflict a ∨ hasHistConflict b ∨ histConflict (hists a) (hists b))
  (hasNestedVar a ∨ hasNestedVar b)

prefixHists : String → StaticReport → StaticReport
prefixHists p r = record r
  { hists = map (λ (name , n) → (p ++ₛ "/" ++ₛ name , n)) (hists r) }

addSF : ℕ → StaticReport → StaticReport
addSF k r = record r
  { sfSlots        = insertUnique k (sfSlots r)
  ; hasDuplicateSF = hasDuplicateSF r ∨ elemℕ k (sfSlots r)
  }

addVar : ℕ → StaticReport → StaticReport
addVar v r = record r
  { varIds       = insertUnique v (varIds r)
  ; hasNestedVar = hasNestedVar r ∨ not (null (varIds r))
  }

-- The Static analysis backend as an `AnalysisAlg`.
staticAlg : AnalysisAlg StaticReport
staticAlg = record
  { onEmpty  = emptyReport
  ; onPar    = mergePar
  ; onChan   = prefixHists
  ; onWhen   = λ _ r → r
  ; onBranch = λ _ t f → mergeBranch t f
  ; onSF     = λ k _ r → addSF k r
  ; onVar    = λ v r → addVar v r
  ; onHist1D = λ name nBins _ → mkReport ((name , nBins) ∷ []) [] [] false false false
  }

analyze : Analysis → StaticReport
analyze = foldAnalysis staticAlg

{-# OPTIONS --without-K --safe #-}

-- Static-analysis backend algebra (`Const M` Selective homomorphism).
--
-- Walks the entire `Analysis` AST WITHOUT executing any event and reports:
--   * all reachable histograms and bin counts (static output tensor schema),
--   * all systematic variation IDs touched (for sharing / dependency graphs),
--   * all scale-factor slot IDs touched,
--   * whether any SF slot is applied twice along a single execution path
--     (notice: `par` checks overlap between concurrent paths, whereas
--      `branch` treats then/else as mutually exclusive so conditional barrel
--      vs. endcap SFs using the same slot ID are validly disjoint!).
module HEP.Backend.Static where

open import Data.Bool.Base using (Bool; true; false; _∨_; _∧_)
open import Data.Bool.ListAction using (any)
open import Data.List.Base using (List; []; _∷_; _++_; map)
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

  hasOverlap : List ℕ → List ℕ → Bool
  hasOverlap xs ys = any (λ x → elemℕ x ys) xs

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

record StaticReport : Set where
  constructor mkReport
  field
    hists          : List (String × ℕ)
    sfSlots        : List ℕ
    varIds         : List ℕ
    hasDuplicateSF : Bool

open StaticReport public

emptyReport : StaticReport
emptyReport = mkReport [] [] [] false

-- Combine two concurrent (parallel) reports: SF overlap IS a double-count!
mergePar : StaticReport → StaticReport → StaticReport
mergePar a b = mkReport
  (unionHists (hists a) (hists b))
  (unionℕ (sfSlots a) (sfSlots b))
  (unionℕ (varIds a) (varIds b))
  (hasDuplicateSF a ∨ hasDuplicateSF b ∨ hasOverlap (sfSlots a) (sfSlots b))

-- Combine two mutually exclusive branches (`Selective` branch):
-- SF slots appearing in BOTH branches are NOT double-counted!
mergeBranch : StaticReport → StaticReport → StaticReport
mergeBranch a b = mkReport
  (unionHists (hists a) (hists b))
  (unionℕ (sfSlots a) (sfSlots b))
  (unionℕ (varIds a) (varIds b))
  (hasDuplicateSF a ∨ hasDuplicateSF b)

prefixHists : String → StaticReport → StaticReport
prefixHists p r = record r
  { hists = map (λ (name , n) → (p ++ₛ "/" ++ₛ name , n)) (hists r) }

addSF : ℕ → StaticReport → StaticReport
addSF k r = record r
  { sfSlots        = insertUnique k (sfSlots r)
  ; hasDuplicateSF = hasDuplicateSF r ∨ elemℕ k (sfSlots r)
  }

addVar : ℕ → StaticReport → StaticReport
addVar v r = record r { varIds = insertUnique v (varIds r) }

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
  ; onHist1D = λ name nBins _ → mkReport ((name , nBins) ∷ []) [] [] false
  }

analyze : Analysis → StaticReport
analyze = foldAnalysis staticAlg

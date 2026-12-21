{-# OPTIONS --without-K --safe #-}

-- The static tensor plan: the one place that fixes the output tensor's shape
-- `[nVars × nHists × nBins × 3]` and the index of every histogram and
-- variation in it. Backends consume this instead of recomputing it.
module HEP.Backend.Plan where

open import Data.List.Base using (List; []; _∷_; length; foldr)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _⊔_)
open import Data.Nat.Properties using (_≟_)
open import Data.Product using (_×_; _,_; proj₂)
open import Data.String.Base using (String)
import Data.String.Properties as StrP
open import Relation.Nullary.Decidable.Core using (yes; no)

open import HEP.DSL.Types using (Axis; nBins)
open import HEP.DSL.Analysis using (Analysis)
open import HEP.Backend.Static using (analyze; hists; varIds)

record Plan : Set where
  constructor mkPlan
  field
    planHists : List (String × Axis)
    planVars  : List ℕ

open Plan public

planOf : ∀ {Γ} → Analysis Γ → Plan
planOf a = let r = analyze a in mkPlan (hists r) (varIds r)

-- Tensor extents. Slot 0 of the variation axis is nominal.
nVarSlots nHistSlots nBinSlots momentsPerBin : Plan → ℕ
nVarSlots p     = suc (length (planVars p))
nHistSlots p    = 1 ⊔ length (planHists p)
nBinSlots p     = foldr (λ h n → nBins (proj₂ h) ⊔ n) 1 (planHists p)
momentsPerBin _ = 3   -- (sumw, sumw2, sumwx)

-- Index of a histogram path (in bounds when present, see `StaticProofs`).
findHistIdx : String → List (String × Axis) → ℕ
findHistIdx _ []               = 0
findHistIdx k ((nm , _) ∷ xs)  with k StrP.≟ nm
... | yes _ = 0
... | no  _ = suc (findHistIdx k xs)

findVarIdx : Maybe ℕ → List ℕ → ℕ
findVarIdx nothing  _  = 0
findVarIdx (just v) xs = suc (go xs)
  where
    go : List ℕ → ℕ
    go []       = 0
    go (x ∷ ys) with v ≟ x
    ... | yes _ = 0
    ... | no  _ = suc (go ys)

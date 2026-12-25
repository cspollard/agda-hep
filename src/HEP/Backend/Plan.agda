{-# OPTIONS --without-K --safe #-}

-- The static tensor plan: the one place that fixes the output tensor's shape
-- `[nVars × nHists × nBins × 3]` and the index of every histogram and
-- point in it. Backends consume this instead of recomputing it.
module HEP.Backend.Plan where

open import Data.Bool.Base using (not)
open import Data.List.Base using (List; []; _∷_; length; foldr; map; concatMap; filterᵇ)
open import Data.Nat.Base using (ℕ; zero; suc; _⊔_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.String.Base using (String)
import Data.String.Properties as StrP
open import Relation.Nullary.Decidable.Core using (yes; no)

open import HEP.DSL.Types using (Axis; nBins)
open import HEP.DSL.Analysis using (Analysis)
open import HEP.DSL.Point using (Point; atShift; _≟ᵖᵗ_)
open import HEP.DSL.Dependence using (reaches; selects)
open import HEP.Backend.Static using (analyze; hists; varIds)

record Plan : Set where
  constructor mkPlan
  field
    planHists : List (String × Axis)
    planVars  : List Point   -- the points of a run other than nominal

open Plan public

planOf : ∀ {Γ} → Analysis Γ → Plan
planOf a = let r = analyze a in mkPlan (hists r) (map atShift (varIds r))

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

-- The slot of a point: 0 for nominal, and then its place in the list.
findVarIdx : Point → List Point → ℕ
findVarIdx []         _  = 0
findVarIdx π@(_ ∷ _)  xs = suc (go xs)
  where
    go : List Point → ℕ
    go []       = 0
    go (x ∷ ys) with π ≟ᵖᵗ x
    ... | yes _ = 0
    ... | no  _ = suc (go ys)

------------------------------------------------------------------------
-- What each variation has to recompute
------------------------------------------------------------------------

-- For every histogram, the points that can change it.
histVariations : ∀ {Γ} → Analysis Γ → List (String × List Point)
histVariations a =
  map (λ h → proj₁ h , filterᵇ (λ v → reaches a v (proj₁ h)) (planVars p))
      (planHists p)
  where p = planOf a

-- The points that can change the cutflow: those some cut or scale factor
-- depends on. At any other, the cutflow is the nominal one.
cutVariations : ∀ {Γ} → Analysis Γ → List Point
cutVariations a = filterᵇ (λ v → selects v a) (planVars (planOf a))

-- Point slots whose cutflow rows equal the nominal ones.
cutCopies : ∀ {Γ} → Analysis Γ → List ℕ
cutCopies a =
  map (λ v → findVarIdx v (planVars p))
      (filterᵇ (λ v → not (selects v a)) (planVars p))
  where p = planOf a

-- Tensor slots `(point, histogram)` that the point does not reach: they equal
-- the nominal slot (`HEP.Semantics.Dependence`), so kernels leave them empty
-- and copy them afterwards.
nominalCopies : ∀ {Γ} → Analysis Γ → List (ℕ × ℕ)
nominalCopies a =
  concatMap (λ v → map (λ h → findVarIdx v (planVars p)
                             , findHistIdx (proj₁ h) (planHists p))
                       (filterᵇ (λ h → not (reaches a v (proj₁ h))) (planHists p)))
            (planVars p)
  where p = planOf a

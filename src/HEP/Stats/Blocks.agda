{-# OPTIONS --without-K --safe #-}

-- THE RESULT OF AN ANALYSIS WITH A DECLARATION (`HEP.DSL.Blocks`): a
-- distribution of all its integrals, the product over blocks of what each
-- family says. That product is a choice of the analyser, who sets the
-- covariances between blocks to zero; it is not a theorem about the sample.
--
-- A type of families `F` has its meaning from any map to approximations. So any
-- approximation can be declared, whether or not kernels will support it.
open import HEP.Stats.Measures using (Measures)

module HEP.Stats.Blocks {ℓ} (𝕄 : Measures ℓ) where

open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (ℕ)
open import Data.Vec.Base using (Vec)

open import HEP.DSL.Types
open import HEP.DSL.Analysis using (Analysis)
open import HEP.DSL.Blocks hiding (point)
open import HEP.DSL.Blocks using () renaming (point to pointᶠ)
open import HEP.Semantics.Blocks
open import HEP.Semantics.Run using (run)
open import HEP.Stats.Approximation 𝕄

open Measures 𝕄

private variable
  F      : Set
  inputs : Fields
  Γ      : Schema

-- Families as approximations, in every dimension.
Meanings : Set → Set _
Meanings F = F → ∀ d → Approximation d

approximation : Meanings F → (D : Declaration F inputs) → Approximation (dimension D)
approximation ⟦_⟧ []       = point 0
approximation ⟦_⟧ (b ∷ bs) = ⟦ family b ⟧ (dims (members b)) ⊠ approximation ⟦_⟧ bs

-- The result on a sample. `result-↭`, `result-++` and `result-mass` of
-- `HEP.Stats.Approximation` hold of it.
estimate : Meanings F → Analysis Γ → (D : Declaration F inputs) → ORow inputs
         → List (Event Γ) → M (ℚ^ (dimension D))
estimate ⟦_⟧ a D θ = result (declared θ D) (approximation ⟦_⟧ D) (kept a D)

-- The families of the language, given the Gaussian, which is a parameter as in
-- `HEP.Stats.Approximation.moments`.
module _ (G : ∀ {d} → ℕ → ℚ^ d → Vec (ℚ^ d) d → M (ℚ^ d))
         (G-mass : ∀ {d} n (x : ℚ^ d) C → mass (G n x C) ≈ 1ᵂ) where

  families : Meanings Family
  families pointᶠ    = point
  families gaussian  = λ d → moments G G-mass
  families (apart f) = separately (families f 1)

{-# OPTIONS --without-K --safe #-}

-- Vectors of integrals of one event (`docs/Language.md`). An event keeps a finite
-- measure on `Y`, a bag of weighted values. An integrand `f : Y → ℚᵈ` turns it
-- into the vector `Σ w · f y`. Nothing here says how the integrals are known from
-- a sample: that is `HEP.Stats.Approximation`.
module HEP.Semantics.Integrals where

open import Algebra.Bundles using (CommutativeMonoid)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; foldr; map)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (map⁺)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _*_)
import Data.Rational.Properties as ℚP
open import Data.Vec.Base using (Vec; replicate; zipWith; lookup)
import Data.Vec.Base as Vec
import Data.Vec.Properties as VecP
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; cong₂; isEquivalence)

open import Categories.Category.Core using (Category)

open import HEP.Category.CMon
open import HEP.Semantics.Run using (foldr-↭)
open import HEP.Semantics.Written public using () renaming (vecs to vectors)

private variable
  Y : Set
  d : ℕ

ℚ^ : ℕ → Set
ℚ^ = Vec ℚ

ℚ-sum : CommutativeMonoid 0ℓ 0ℓ
ℚ-sum = ℚP.+-0-commutativeMonoid

-- Square matrices, added.
matrices : ℕ → CommutativeMonoid 0ℓ 0ℓ
matrices d = record
  { Carrier = Vec (ℚ^ d) d ; _≈_ = _≡_ ; _∙_ = zipWith V._∙_ ; ε = replicate d V.ε
  ; isCommutativeMonoid = record
    { isMonoid = record
      { isSemigroup = record
        { isMagma = record { isEquivalence = isEquivalence ; ∙-cong = cong₂ _ }
        ; assoc = VecP.zipWith-assoc V.assoc }
      ; identity = VecP.zipWith-identityˡ V.identityˡ , VecP.zipWith-identityʳ V.identityʳ }
    ; comm = VecP.zipWith-comm V.comm } }
  where module V = CommutativeMonoid (vectors d)

scale : ℚ → ℚ^ d → ℚ^ d
scale w = Vec.map (w *_)

outer : ℚ^ d → ℚ^ d → Vec (ℚ^ d) d
outer x y = Vec.map (λ a → scale a y) x

-- A coordinate is a homomorphism.
coordinate : Fin d → Category._⇒_ CMon (vectors d) ℚ-sum
coordinate {d} i = hom {vectors d} {ℚ-sum} (λ v → lookup v i) (cong (λ v → lookup v i))
  (VecP.lookup-replicate i 0ℚ) (VecP.lookup-zipWith _+_ i)

Integrand : Set → ℕ → Set
Integrand Y d = Y → ℚ^ d

-- The integral of `f` against the values that the event keeps.
against : Integrand Y d → List (ℚ × Y) → ℚ^ d
against {d = d} f b = foldr V._∙_ V.ε (map (λ (w , y) → scale w (f y)) b)
  where module V = CommutativeMonoid (vectors d)

against-↭ : ∀ (f : Integrand Y d) {b b′} → b ↭ b′ → against f b ≡ against f b′
against-↭ {d = d} f p = foldr-↭ (vectors d) (map⁺ _ p)

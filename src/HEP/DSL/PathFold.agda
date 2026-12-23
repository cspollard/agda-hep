{-# OPTIONS --without-K --safe #-}

-- Lists and flags read off where the leaves are: an interpretation
-- (`HEP.Category.FreePresheaf.Extend`) in the presheaf of functions of the
-- channel path. A generator moves the path (`belowᵍ`) and does nothing else, so
-- it keeps sums, and the laws of analyses (`_≈ᵗ_`) keep the value.
open import Algebra.Bundles using (CommutativeMonoid)
open import Data.String.Base using (String)
open import Level using (0ℓ)

open import HEP.DSL.Analysis using (Analysis; module FreeAnalyses)
open import HEP.DSL.Generators using (Leaf)

module HEP.DSL.PathFold
  (M : CommutativeMonoid 0ℓ 0ℓ)
  (onLeaf : ∀ {Γ} → String → Leaf Γ → CommutativeMonoid.Carrier M)
  where

import Algebra.Construct.Pointwise as Pointwise
open import Data.Quiver.Paths using (module Paths)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_; _◅◅_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong)

open import Categories.Category.Core using (Category)
open import Categories.Functor.Core using (Functor)

open import HEP.Category.CMon
open import HEP.DSL.Generators using (belowᵍ)
open import HEP.DSL.Types using (Schema)

open FreeAnalyses using (_⇒ˢ_; _≈ᵗ_; 𝕊; Presheaves; module Extend)

private
  module M = CommutativeMonoid M
  variable
    Γ Δ Θ : Schema

  pointwise : CommutativeMonoid 0ℓ 0ℓ
  pointwise = record
    { Carrier = String → M.Carrier
    ; _≈_     = λ f g → ∀ p → f p M.≈ g p
    ; _∙_     = λ f g p → f p M.∙ g p
    ; ε       = λ _ → M.ε
    ; isCommutativeMonoid = Pointwise.isCommutativeMonoid String M.isCommutativeMonoid
    }

  below : Γ ⇒ˢ Δ → String → String
  below ε       p = p
  below (g ◅ k) p = below k (belowᵍ p g)

  below-◅◅ : (k : Γ ⇒ˢ Δ) (l : Δ ⇒ˢ Θ) → ∀ p → below (k ◅◅ l) p ≡ below l (below k p)
  below-◅◅ ε       l p = refl
  below-◅◅ (g ◅ k) l p = below-◅◅ k l (belowᵍ p g)

  below-≈ : {k l : Γ ⇒ˢ Δ} → Category._≈_ 𝕊 k l → ∀ p → below k p ≡ below l p
  below-≈ Paths.ε           p = refl
  below-≈ (refl Paths.◅ qs) p = below-≈ qs _

  presheaf : Category.Obj Presheaves
  presheaf = record
    { F₀ = λ _ → pointwise
    ; F₁ = λ k → hom {pointwise} {pointwise} (λ f p → f (below k p))
                   (λ q p → q (below k p)) (λ _ → M.refl) (λ _ _ _ → M.refl)
    ; identity = λ _ _ → M.refl
    ; homomorphism = λ {_} {_} {_} {k} {l} f p → M.reflexive (cong f (below-◅◅ l k p))
    ; F-resp-≈ = λ q f p → M.reflexive (cong f (below-≈ q p))
    }

  module E = Extend presheaf (λ l p → onLeaf p l)

fold : ∀ {Γ} → Analysis Γ → String → M.Carrier
fold = E.interpret

fold-≈ᵗ : ∀ {Γ} {a b : Analysis Γ} → a ≈ᵗ b → ∀ p → fold a p M.≈ fold b p
fold-≈ᵗ = E.interpret-cong

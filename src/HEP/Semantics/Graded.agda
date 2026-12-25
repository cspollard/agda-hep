{-# OPTIONS --without-K --safe #-}

-- Bags of bounded size: the monad of lists graded by the ordered monoid
-- (ℕ , ≤ , · , 1). A map `A → Atmost n B` gives at most `n` values, one after
-- another they multiply (`ext`), and their sums add (`_⊕_`).
--
-- The bound of an analysis (`HEP.Backend.Accumulation.valuesAtMost`) is this grade: 1
-- at a leaf, `m` for a loop over a collection of at most `m` objects.
-- `HEP.Semantics.Bounded.kept-atMost` proves that it holds of the meaning.
module HEP.Semantics.Graded where

open import Data.List.Base using (List; []; _∷_; [_]; _++_; concatMap; length)
import Data.List.Properties as LP
open import Data.Nat.Base using (ℕ; _+_; _*_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Function.Base using () renaming (_∘_ to _∘ᶠ_)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import Categories.Category.Construction.Thin using (module EqIsIso; Thin)
open import Categories.Category.Instance.Sets using (Sets)
open import Categories.Category.Monoidal.Bundle using (MonoidalCategory)
open import Categories.Monad.Graded using (GradedKleisliTriple)

private variable
  A B : Set
  m n : ℕ

Atmost : ℕ → Set → Set
Atmost n A = Σ (List A) (λ xs → length xs ≤ n)

-- The bound is a proposition, so the values decide.
≡-values : {x y : Atmost n A} → proj₁ x ≡ proj₁ y → x ≡ y
≡-values {x = xs , p} {y = .xs , q} refl = cong (xs ,_) (ℕP.≤-irrelevant p q)

_⊕_ : Atmost m A → Atmost n A → Atmost (m + n) A
(xs , p) ⊕ (ys , q) = xs ++ ys , subst (_≤ _) (sym (LP.length-++ xs)) (ℕP.+-mono-≤ p q)

-- The grades. An arrow is an inequality.
grades : MonoidalCategory 0ℓ 0ℓ 0ℓ
grades = record
  { U        = Thin 0ℓ ℕP.≤-poset
  ; monoidal = record
    { ⊗ = record
      { F₀ = λ (m , n) → m * n ; F₁ = λ (p , q) → ℕP.*-mono-≤ p q
      ; identity = _ ; homomorphism = _ ; F-resp-≈ = _ }
    ; unit       = 1
    ; unitorˡ    = ≈⇒≅ (ℕP.*-identityˡ _)
    ; unitorʳ    = ≈⇒≅ (ℕP.*-identityʳ _)
    ; associator = λ {l} {m} {n} → ≈⇒≅ (ℕP.*-assoc l m n)
    ; unitorˡ-commute-from = _ ; unitorˡ-commute-to = _
    ; unitorʳ-commute-from = _ ; unitorʳ-commute-to = _
    ; assoc-commute-from = _ ; assoc-commute-to = _
    ; triangle = _ ; pentagon = _ } }
  where open EqIsIso 0ℓ ℕP.≤-poset using (≈⇒≅)

module _ (f : A → Atmost n B) where

  values : List A → List B
  values = concatMap (proj₁ ∘ᶠ f)

  -- `m` values, each giving at most `n`, give at most `m · n`.
  values-bound : ∀ xs → length xs ≤ m → length (values xs) ≤ m * n
  values-bound {m} xs p = ℕP.≤-trans (all xs) (ℕP.*-monoˡ-≤ n p)
    where
      all : ∀ xs → length (values xs) ≤ length xs * n
      all []       = z≤n
      all (x ∷ xs) =
        subst (_≤ n + length xs * n) (sym (LP.length-++ (proj₁ (f x))))
              (ℕP.+-mono-≤ (proj₂ (f x)) (all xs))

bags : GradedKleisliTriple grades (Sets 0ℓ)
bags = record
  { T₀     = Atmost
  ; ext    = λ u f (xs , p) → values f xs , values-bound f xs p
  ; return = λ x → [ x ] , s≤s z≤n
  ; sub    = λ q (xs , p) → xs , ℕP.≤-trans p q
  ; ext-identityˡ    = λ (xs , _) → ≡-values (LP.concatMap-pure xs)
  ; ext-identityʳ    = λ _ → ≡-values (LP.++-identityʳ _)
  ; ext-assoc        = λ {_} {_} {_} {_} {_} {_} {f} {g} (xs , _) → ≡-values (sym (nested f g xs))
  ; ext-resp-≈       = λ f≈g (xs , _) → ≡-values (LP.concatMap-cong (λ x → cong proj₁ (f≈g x)) xs)
  ; sub-commute      = λ _ → ≡-values refl
  ; sub-identity     = λ _ → ≡-values refl
  ; sub-homomorphism = λ _ → ≡-values refl
  ; sub-resp-≈       = λ _ _ → ≡-values refl
  }
  where
    nested : ∀ {v w} {A B C : Set} (f : B → Atmost w C) (g : A → Atmost v B) xs
           → values f (values g xs) ≡ concatMap (λ x → values f (proj₁ (g x))) xs
    nested f g []       = refl
    nested f g (x ∷ xs) =
      trans (LP.concatMap-++ (proj₁ ∘ᶠ f) (proj₁ (g x)) (values g xs))
            (cong (values f (proj₁ (g x)) ++_) (nested f g xs))

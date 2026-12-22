{-# OPTIONS --without-K --safe #-}

-- Covariances between bins, `Σ yᵢyⱼ` over events, transform correctly under any
-- two linear maps of the bins (`docs/Categories.md` §2.5).
module CovarianceTests where

open import Data.List.Base using (List; []; _∷_; foldr)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _*_)
import Data.Rational.Properties as ℚP
open import Data.Rational.Solver using (module +-*-Solver)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; cong; cong₂)

Σ[_] : {A : Set} → List A → (A → ℚ) → ℚ
Σ[ xs ] f = foldr (λ x s → f x + s) 0ℚ xs

module _ {A : Set} where
  Σ-cong : (xs : List A) {f g : A → ℚ} → (∀ x → f x ≡ g x) → Σ[ xs ] f ≡ Σ[ xs ] g
  Σ-cong []       p = ≡.refl
  Σ-cong (x ∷ xs) p = cong₂ _+_ (p x) (Σ-cong xs p)

  Σ-0 : (xs : List A) → Σ[ xs ] (λ _ → 0ℚ) ≡ 0ℚ
  Σ-0 []       = ≡.refl
  Σ-0 (x ∷ xs) = ≡.trans (ℚP.+-identityˡ _) (Σ-0 xs)

  Σ-+ : (xs : List A) (f g : A → ℚ) → Σ[ xs ] (λ x → f x + g x) ≡ Σ[ xs ] f + Σ[ xs ] g
  Σ-+ []       f g = ≡.refl
  Σ-+ (x ∷ xs) f g = ≡.trans (cong (f x + g x +_) (Σ-+ xs f g))
    (solve 4 (λ a b c d → (a :+ b) :+ (c :+ d) := (a :+ c) :+ (b :+ d)) ≡.refl
      (f x) (g x) (Σ[ xs ] f) (Σ[ xs ] g))
    where open +-*-Solver

  Σ-* : (xs : List A) (c : ℚ) (f : A → ℚ) → c * Σ[ xs ] f ≡ Σ[ xs ] (λ x → c * f x)
  Σ-* []       c f = ℚP.*-zeroʳ c
  Σ-* (x ∷ xs) c f = ≡.trans (ℚP.*-distribˡ-+ c _ _) (cong (c * f x +_) (Σ-* xs c f))

Σ-swap : {A B : Set} (xs : List A) (ys : List B) (f : A → B → ℚ)
       → Σ[ xs ] (λ x → Σ[ ys ] (f x)) ≡ Σ[ ys ] (λ y → Σ[ xs ] (λ x → f x y))
Σ-swap []       ys f = ≡.sym (Σ-0 ys)
Σ-swap (x ∷ xs) ys f = ≡.trans (cong (Σ[ ys ] (f x) +_) (Σ-swap xs ys f))
  (≡.sym (Σ-+ ys (f x) _))

module Cov {Ev Bin : Set} (y : Ev → Bin → ℚ) where
  cov : List Ev → Bin → Bin → ℚ
  cov es i j = Σ[ es ] (λ e → y e i * y e j)

  lin : List Bin → (Bin → ℚ) → Ev → ℚ
  lin bs a e = Σ[ bs ] (λ i → a i * y e i)

  -- Rebinning, sums, differences and projections are all of this form.
  cov-lin : ∀ es bs (a b : Bin → ℚ)
          → Σ[ es ] (λ e → lin bs a e * lin bs b e)
            ≡ Σ[ bs ] (λ i → Σ[ bs ] (λ j → (a i * b j) * cov es i j))
  cov-lin es bs a b = ≡.trans (Σ-cong es expand)
    (≡.trans (Σ-swap es bs (λ e i → Σ[ bs ] (λ j → t e i j))) (Σ-cong bs λ i →
      ≡.trans (Σ-swap es bs (λ e j → t e i j)) (Σ-cong bs λ j →
        ≡.trans (Σ-cong es λ e → rearr (a i) (y e i) (b j) (y e j))
                (≡.sym (Σ-* es (a i * b j) (λ e → y e i * y e j))))))
    where
      open +-*-Solver
      t : Ev → Bin → Bin → ℚ
      t e i j = (a i * y e i) * (b j * y e j)
      rearr : ∀ p q r s → (p * q) * (r * s) ≡ (p * r) * (q * s)
      rearr = solve 4 (λ p q r s → (p :* q) :* (r :* s) := (p :* r) :* (q :* s)) ≡.refl
      expand : ∀ e → lin bs a e * lin bs b e ≡ Σ[ bs ] (λ i → Σ[ bs ] (λ j → t e i j))
      expand e = ≡.trans (ℚP.*-comm (lin bs a e) (lin bs b e))
        (≡.trans (Σ-* bs (lin bs b e) (λ i → a i * y e i)) (Σ-cong bs λ i →
          ≡.trans (ℚP.*-comm (lin bs b e) (a i * y e i)) (Σ-* bs (a i * y e i) (λ j → b j * y e j))))

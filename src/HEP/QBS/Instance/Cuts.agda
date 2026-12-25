{-# OPTIONS --without-K --safe --lossy-unification #-}

-- The rationals as values: `cut q` is the lower cut of `max q 0`, with what `Expect` needs of it. It is opaque:
-- nothing outside should unfold a cut.
open import QBS.Classical using (LEM₁; lemOf)

module HEP.QBS.Instance.Cuts (lem₁ : LEM₁) where

open import Data.Rational.Base as ℚ using (ℚ; NonNegative; toℚᵘ)
import Data.Rational.Properties as ℚP
open import Data.Rational.Unnormalised.Base as ℚᵘ using (0ℚᵘ)
import Data.Rational.Unnormalised.Properties as ℚᵘP
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; subst)

open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.LogRat using (rc)
open import QBS.Continuous.RationalSigned using (module RationalSigned)
open import QBS.Continuous.InfAlg using (module InfAlg)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A
  using (_≈_; _≤_; _+_; _*_; 0#; 1#; sym; trans; +-cong; +-comm; ≤-trans; ≤-reflexive)
  renaming (Carrier to W; refl to ≈-refl)
open Bounded A using (Bnd; Sg; _≃_; _+S_; mk≃)
open RationalSigned (lemOf lem₁) using (rc-cong; rc-nonpos; rc-1; rc-⊕-sub; rc-⊗ˡ; rc-fin; ratℚ; ratℚ-+)
open InfAlg lem₁ using (cancel-bnd)

private
  -- an equation of signed values, with the witness cancelled
  cross : ∀ (x y : Sg) → x ≃ y → Sg.pos x + Sg.neg y ≈ Sg.pos y + Sg.neg x
  cross x y (mk≃ k k-fin eq) = cancel-bnd {k} {l} {r} k-fin
    (trans {k + l} {l + k} {k + r} (+-comm k l) (trans {l + k} {r + k} {k + r} eq (+-comm r k)))
    where
      l = Sg.pos x + Sg.neg y
      r = Sg.pos y + Sg.neg x

  nonNeg : ∀ q → .{{NonNegative q}} → 0ℚᵘ ℚᵘ.≤ toℚᵘ q
  nonNeg q = ℚP.toℚᵘ-mono-≤ (ℚP.nonNegative⁻¹ q)

opaque
  cut : ℚ → W
  cut q = rc (toℚᵘ q)

  cut-0 : cut ℚ.0ℚ ≈ 0#
  cut-0 = rc-nonpos ℚᵘP.≤-refl

  cut-1 : cut ℚ.1ℚ ≈ 1#
  cut-1 = rc-1

  cut-fin : ∀ q → Bnd (cut q)
  cut-fin q = rc-fin (toℚᵘ q)

  cut-cong : ∀ {p q} → p ≡ q → cut p ≈ cut q
  cut-cong {p} refl = ≈-refl {rc (toℚᵘ p)}

  cut-+ : ∀ p q → cut (p ℚ.+ q) ≤ cut p + cut q
  cut-+ p q = ≤-trans {rc (toℚᵘ (p ℚ.+ q))} {rc (toℚᵘ p ℚᵘ.+ toℚᵘ q)} {rc (toℚᵘ p) + rc (toℚᵘ q)}
    (≤-reflexive {rc (toℚᵘ (p ℚ.+ q))} {rc (toℚᵘ p ℚᵘ.+ toℚᵘ q)}
      (rc-cong {toℚᵘ (p ℚ.+ q)} {toℚᵘ p ℚᵘ.+ toℚᵘ q} (ℚP.toℚᵘ-homo-+ p q)))
    (rc-⊕-sub (toℚᵘ p) (toℚᵘ q))

  cut-* : ∀ q p → .{{NonNegative q}} → cut (q ℚ.* p) ≈ cut q * cut p
  cut-* q p = trans {rc (toℚᵘ (q ℚ.* p))} {rc (toℚᵘ q ℚᵘ.* toℚᵘ p)} {rc (toℚᵘ q) * rc (toℚᵘ p)}
    (rc-cong {toℚᵘ (q ℚ.* p)} {toℚᵘ q ℚᵘ.* toℚᵘ p} (ℚP.toℚᵘ-homo-* q p))
    (sym {rc (toℚᵘ q) * rc (toℚᵘ p)} {rc (toℚᵘ q ℚᵘ.* toℚᵘ p)} (rc-⊗ˡ {toℚᵘ q} (toℚᵘ p) (nonNeg q)))

  cut-nonpos : ∀ q → .{{NonNegative q}} → cut (ℚ.- q) ≈ 0#
  cut-nonpos q = rc-nonpos {toℚᵘ (ℚ.- q)}
    (ℚᵘP.≤-trans (ℚᵘP.≤-reflexive (ℚP.toℚᵘ-homo‿- q)) (ℚᵘP.neg-mono-≤ (nonNeg q)))

  private
    cut-neg : ∀ q → cut (ℚ.- q) ≈ rc (ℚᵘ.- toℚᵘ q)
    cut-neg q = rc-cong {toℚᵘ (ℚ.- q)} {ℚᵘ.- toℚᵘ q} (ℚP.toℚᵘ-homo‿- q)

  -- the parts of a sum, without subtraction
  cut-sum : ∀ p q → cut (p ℚ.+ q) + (cut (ℚ.- p) + cut (ℚ.- q))
                    ≈ (cut p + cut q) + cut (ℚ.- (p ℚ.+ q))
  cut-sum p q = trans {l} {l′} {r}
    (+-cong {cut s} {cut s} {cut (ℚ.- p) + cut (ℚ.- q)} {n p + n q} (≈-refl {cut s})
      (+-cong {cut (ℚ.- p)} {n p} {cut (ℚ.- q)} {n q} (cut-neg p) (cut-neg q)))
    (trans {l′} {r′} {r} (cross (ratℚ s) (ratℚ p +S ratℚ q) (ratℚ-+ p q))
      (+-cong {cut p + cut q} {cut p + cut q} {n s} {cut (ℚ.- s)} (≈-refl {cut p + cut q})
        (sym {cut (ℚ.- s)} {n s} (cut-neg s))))
    where
      s : ℚ
      s = p ℚ.+ q
      n : ℚ → W
      n x = rc (ℚᵘ.- toℚᵘ x)
      l l′ r r′ : W
      l = cut s + (cut (ℚ.- p) + cut (ℚ.- q))
      l′ = cut s + (n p + n q)
      r = (cut p + cut q) + cut (ℚ.- s)
      r′ = (cut p + cut q) + n s

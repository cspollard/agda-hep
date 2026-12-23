{-# OPTIONS --without-K --safe --lossy-unification #-}

-- The rationals as values: `cut q` is the lower cut of `max q 0`, with what `Expect` needs of it. It is opaque:
-- nothing outside should unfold a cut.
open import QBS.Classical using (LEM₁; lemOf)

module HEP.QBS.Instance.Cuts (lem₁ : LEM₁) where

open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Rational.Base as ℚ using (ℚ; NonNegative; toℚᵘ)
import Data.Rational.Properties as ℚP
open import Data.Rational.Unnormalised.Base as ℚᵘ using (ℚᵘ; 0ℚᵘ)
import Data.Rational.Unnormalised.Properties as ℚᵘP
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; subst)

open import QBS.Analysis.LowerReals using (zeroC; _≋_)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.LogRat using (rc; rc-mono)
open import QBS.Continuous.RationalSigned using (module RationalSigned)
open import QBS.Continuous.InfAlg using (module InfAlg)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A
  using (_≈_; _≤_; _+_; _*_; 0#; 1#; sym; trans; +-cong; *-cong; +-comm; zeroʳ; ≤-trans; ≤-reflexive)
  renaming (Carrier to W; refl to ≈-refl)
open Bounded A using (Bnd; Sg; _≃_; _+S_; mk≃)
open RationalSigned (lemOf lem₁) using (rc-cong; rc-nonpos; rc-1; rc-⊕; rc-⊗; rc-fin; ratℚ; ratℚ-+)
open InfAlg lem₁ using (cancel-bnd)

private
  -- an equation of signed values, with the witness cancelled
  cross : ∀ (x y : Sg) → x ≃ y → Sg.pos x + Sg.neg y ≈ Sg.pos y + Sg.neg x
  cross x y (mk≃ k k-fin eq) = cancel-bnd {k} {l} {r} k-fin
    (trans {k + l} {l + k} {k + r} (+-comm k l) (trans {l + k} {r + k} {k + r} eq (+-comm r k)))
    where
      l = Sg.pos x + Sg.neg y
      r = Sg.pos y + Sg.neg x

  -- a non-negative number with the same cut, above the given one
  Clip : ℚᵘ → Set₁
  Clip p = Σ ℚᵘ (λ a → 0ℚᵘ ℚᵘ.≤ a × p ℚᵘ.≤ a × rc a ≈ rc p)

  clip-by : ∀ p → 0ℚᵘ ℚᵘ.≤ p ⊎ p ℚᵘ.≤ 0ℚᵘ → Clip p
  clip-by p (inj₁ 0≤p) = p , 0≤p , ℚᵘP.≤-refl , ≈-refl {rc p}
  clip-by p (inj₂ p≤0) = 0ℚᵘ , ℚᵘP.≤-refl , p≤0 ,
    trans {rc 0ℚᵘ} {zeroC} {rc p} (rc-nonpos ℚᵘP.≤-refl) (sym {rc p} {zeroC} (rc-nonpos p≤0))

  clip : ∀ p → Clip p
  clip p = clip-by p (ℚᵘP.≤-total 0ℚᵘ p)

  rc-sub-clips : ∀ p q → Clip p → Clip q → rc (p ℚᵘ.+ q) ≤ rc p + rc q
  rc-sub-clips p q (a , 0≤a , p≤a , ea) (b , 0≤b , q≤b , eb) =
    ≤-trans {rc (p ℚᵘ.+ q)} {rc (a ℚᵘ.+ b)} {rc p + rc q}
      (rc-mono {p ℚᵘ.+ q} {a ℚᵘ.+ b} (ℚᵘP.+-mono-≤ p≤a q≤b))
      (≤-reflexive {rc (a ℚᵘ.+ b)} {rc p + rc q}
        (trans {rc (a ℚᵘ.+ b)} {rc a + rc b} {rc p + rc q}
          (sym {rc a + rc b} {rc (a ℚᵘ.+ b)} (rc-⊕ {a} {b} 0≤a 0≤b))
          (+-cong {rc a} {rc p} {rc b} {rc q} ea eb)))

  nonNeg : ∀ q → .{{NonNegative q}} → 0ℚᵘ ℚᵘ.≤ toℚᵘ q
  nonNeg q = ℚP.toℚᵘ-mono-≤ (ℚP.nonNegative⁻¹ q)

  rc-*-by : ∀ a b → 0ℚᵘ ℚᵘ.≤ a → 0ℚᵘ ℚᵘ.≤ b ⊎ b ℚᵘ.≤ 0ℚᵘ → rc (a ℚᵘ.* b) ≈ rc a * rc b
  rc-*-by a b 0≤a (inj₁ 0≤b) = sym {rc a * rc b} {rc (a ℚᵘ.* b)} (rc-⊗ {a} {b} 0≤a 0≤b)
  rc-*-by a b 0≤a (inj₂ b≤0) =
    trans {rc (a ℚᵘ.* b)} {0#} {rc a * rc b}
      (rc-nonpos {a ℚᵘ.* b} (ℚᵘP.≤-trans (ℚᵘP.*-monoʳ-≤-nonNeg a {{ℚᵘ.nonNegative 0≤a}} b≤0)
                                          (ℚᵘP.≤-reflexive (ℚᵘP.*-zeroʳ a))))
      (sym {rc a * rc b} {0#} (trans {rc a * rc b} {rc a * 0#} {0#}
        (*-cong {rc a} {rc a} {rc b} {0#} (≈-refl {rc a}) (rc-nonpos {b} b≤0)) (zeroʳ (rc a))))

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
    (rc-sub-clips (toℚᵘ p) (toℚᵘ q) (clip (toℚᵘ p)) (clip (toℚᵘ q)))

  cut-* : ∀ q p → .{{NonNegative q}} → cut (q ℚ.* p) ≈ cut q * cut p
  cut-* q p = trans {rc (toℚᵘ (q ℚ.* p))} {rc (toℚᵘ q ℚᵘ.* toℚᵘ p)} {rc (toℚᵘ q) * rc (toℚᵘ p)}
    (rc-cong {toℚᵘ (q ℚ.* p)} {toℚᵘ q ℚᵘ.* toℚᵘ p} (ℚP.toℚᵘ-homo-* q p))
    (rc-*-by (toℚᵘ q) (toℚᵘ p) (nonNeg q) (ℚᵘP.≤-total 0ℚᵘ (toℚᵘ p)))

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

{-# OPTIONS --without-K --safe #-}

-- Simulation estimates integrals (`docs/Model.md`, L1b): a run of any analysis,
-- on enough draws that stand for a measure, is unbiased for the integral of its
-- integrand.
open import HEP.Stats.Measures using (Measures)

module HEP.Stats.Estimate {ℓ} (𝕄 : Measures ℓ) where

open import Algebra.Bundles using (CommutativeSemiring)
import Data.Integer.Base as ℤ
import Data.Integer.Properties as ℤP
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (ℕ; zero; suc)
import Data.Nat.Coprimality as Coprime
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Rational.Base
  using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _/_; 1/_; NonNegative; NonZero; Positive)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

open import HEP.Category.Fold using (sumw)
open import HEP.DSL.Types
open import HEP.DSL.Analysis using (Analysis)
open import HEP.DSL.Variations using (Universe)
open import HEP.Semantics.Output using (Record)
open import HEP.Semantics.Specification using (meaningEvent; binContent)
open import HEP.Semantics.Meaning.Integrand
  using (total; integrand; Linear; run-sum; binΣw; binContent-sum)

open Measures 𝕄
private module N = CommutativeSemiring numbers

private variable
  X : Set
  Γ : Schema

-- `P` is the law of one generated event. `n` of them represent `μ` if the
-- weighted mean of every `f` is its integral. This is importance sampling, with
-- the normalisation (cross section, luminosity) inside the weight.
Represents : ℕ → M (Event Γ) → M (Row Γ) → Set ℓ
Represents n P μ =
  ∀ f v → Expect μ f v → Expect P (λ e → fromℕℚ n * (weight e * f (row e))) v

------------------------------------------------------------------------
-- Sums over independent draws
------------------------------------------------------------------------

times : ℕ → W → W
times zero    v = 0ᵂ
times (suc n) v = v +ᵂ times n v

private
  Expect-zero : ∀ {μ : M X} {f v} → Expect μ f v → Expect μ (λ _ → 0ℚ) 0ᵂ
  Expect-zero {f = f} {v} h =
    Expect-cong _ (λ x → ℚP.*-zeroˡ (f x)) (N.trans (N.*-congʳ ⌜0⌝) (N.zeroˡ v))
      (Expect-* 0ℚ h)

  -- No draws: the sum is zero. `g` is any function whose integral exists.
  Expect-none : ∀ {P : M X} {g w} (φ : X → ℚ) → mass P ≈ 1ᵂ → Expect P g w
              → Expect (draws 0 P) (total φ) 0ᵂ
  Expect-none {P = P} φ p h =
    Expect-≈ᴹ (λ f → N.trans (∫-map (λ _ → []) P f)
                (N.trans (∫-prob P p (f [])) (N.sym (∫-ret [] f))))
      (Expect-map P (λ _ → []) (total φ) (Expect-zero h))

-- A sum over `n` draws has `n` times the value of one.
Expect-total : ∀ n {P : M X} {φ u} → mass P ≈ 1ᵂ → Expect P φ u
             → Expect (draws n P) (total φ) (times n u)
Expect-total zero    {φ = φ} p h = Expect-none φ p h
Expect-total (suc n) {P} {φ} p h =
  Expect-≈ᴹ (draws-suc n P)
    (Expect-map (P ⊗ draws n P) (λ (x , xs) → x ∷ xs) (total φ)
      (Expect-+
        (Expect-map⁻ (P ⊗ draws n P) proj₁ φ
          (Expect-≈ᴹ (λ f → N.sym (marginal₁ P (draws n P) (mass-draws n P p) f)) h))
        (Expect-map⁻ (P ⊗ draws n P) proj₂ (total φ)
          (Expect-≈ᴹ (λ f → N.sym (marginal₂ P (draws n P) p f)) (Expect-total n p h)))))

private
  fromℕℚ-suc : ∀ n → fromℕℚ (suc n) ≡ 1ℚ + fromℕℚ n
  fromℕℚ-suc n = trans
    (cong (λ z → (ℤ.+ 1 ℤ.+ z) / 1) (sym (ℤP.*-identityʳ (ℤ.+ n))))
    (cong (1ℚ +_) (sym (ℚP.normalize-coprime (Coprime.sym (Coprime.1-coprimeTo n)))))

  repeat : ℕ → ℚ → ℚ
  repeat zero    a = 0ℚ
  repeat (suc n) a = a + repeat n a

  repeat-* : ∀ n a → repeat n a ≡ fromℕℚ n * a
  repeat-* zero    a = sym (ℚP.*-zeroˡ a)
  repeat-* (suc n) a =
    trans (cong₂ _+_ (sym (ℚP.*-identityˡ a)) (repeat-* n a))
      (trans (sym (ℚP.*-distribʳ-+ a 1ℚ (fromℕℚ n)))
             (cong (_* a) (sym (fromℕℚ-suc n))))

  Expect-repeat : ∀ n {μ : M X} {f v} → Expect μ f v
                → Expect μ (λ x → repeat n (f x)) (times n v)
  Expect-repeat zero    h = Expect-zero h
  Expect-repeat (suc n) h = Expect-+ h (Expect-repeat n h)

-- `n` draws, each weighted by `n`, stand for the sum over the sample.
sample : ∀ n {P : M X} {φ v} → mass P ≈ 1ᵂ → Expect P (λ x → fromℕℚ n * φ x) v
       → Expect (draws n P) (total φ) v
sample zero    {P} {φ} p h =
  Expect-cong _ (λ _ → refl)
    (Expect-unique (Expect-cong _ (λ x → sym (ℚP.*-zeroˡ (φ x))) N.refl (Expect-zero h)) h)
    (Expect-none φ p h)
sample (suc m) {P} {φ} {v} p h =
  Expect-cong _ (λ _ → refl) (N.sym v-sum) (Expect-total n p one-draw)
  where
    n = suc m
    instance
      n-pos : Positive (fromℕℚ n)
      n-pos = ℚP.normalize-pos n 1
      n-nonZero : NonZero (fromℕℚ n)
      n-nonZero = ℚP.pos⇒nonZero (fromℕℚ n)
    q = 1/ fromℕℚ n
    instance
      q-nonNeg : NonNegative q
      q-nonNeg = ℚP.pos⇒nonNeg q {{ℚP.1/pos⇒pos (fromℕℚ n)}}

    cancel : ∀ x → q * (fromℕℚ n * φ x) ≡ φ x
    cancel x = trans (sym (ℚP.*-assoc q (fromℕℚ n) (φ x)))
      (trans (cong (_* φ x) (ℚP.*-inverseˡ (fromℕℚ n))) (ℚP.*-identityˡ (φ x)))

    one-draw : Expect P φ (⌜ q ⌝ *ᵂ v)
    one-draw = Expect-cong _ cancel N.refl (Expect-* q h)

    v-sum : v ≈ times n (⌜ q ⌝ *ᵂ v)
    v-sum = Expect-unique h
      (Expect-cong _ (λ x → repeat-* n (φ x)) N.refl (Expect-repeat n one-draw))

------------------------------------------------------------------------
-- A run of an analysis is unbiased
------------------------------------------------------------------------

-- The integrand may have either sign, so its integral is taken to exist.
unbiased
  : ∀ {φ : Record → ℚ} → Linear φ → ∀ u (a : Analysis Γ) n {P μ v}
  → mass P ≈ 1ᵂ → Represents n P μ → Expect μ (integrand φ u a) v
  → Expect (draws n P) (λ es → total (λ e → total φ (meaningEvent u a e)) es) v
unbiased {φ = φ} linear u a n p rep h =
  Expect-cong _ (λ es → sym (run-sum {φ = φ} linear u a es)) N.refl
    (sample n p (rep _ _ h))

unbiased-bin
  : ∀ u (a : Analysis Γ) h b n {P μ v}
  → mass P ≈ 1ᵂ → Represents n P μ → Expect μ (integrand (binΣw h b) u a) v
  → Expect (draws n P) (λ es → sumw (binContent u a h b es)) v
unbiased-bin u a h b n p rep h′ =
  Expect-cong _ (λ es → sym (binContent-sum u a h b es)) N.refl
    (sample n p (rep _ _ h′))

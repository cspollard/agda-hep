{-# OPTIONS --without-K --safe --lossy-unification #-}

-- The instance of `HEP.Stats.Measures`: the measures of `Integral`, the values of `Cuts`, and `Expect`.
-- `Finite v` is that `v` is at most some natural number.
open import QBS.Classical using (LEM₁; lemOf)

module HEP.QBS.Instance.Measures (lem₁ : LEM₁) where

open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base as ℚ using (ℚ)
open import Level using (lift) renaming (suc to lsuc; zero to lzero)

open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.InfAlg using (module InfAlg)

open import HEP.Stats.Measures using (Measures)
open import HEP.QBS.Instance.Discrete
open import HEP.QBS.Instance.Integral lem₁
open import HEP.QBS.Instance.Cuts lem₁
import HEP.QBS.Instance.Expect as Expectations

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (_≤_; ≤-refl; ≤-trans; ≤-reflexive; ≤-+ʳ; +-identityˡ; +-comm)
open Bounded A using (Bnd; finite)
open SubSemiring finite using (Is-+; Is-*; Is-0; Is-resp)
open SFinite (lemOf lem₁) using (∫ᴹ-cong)
open FatouAux lem₁ using (addX; ∫ᴹ-addX)
open SupTest (lemOf lem₁) using (∫ᴹ-monoX)
open InfAlg lem₁ using (cancel-bnd)

private variable
  X : Set

∫-+ : ∀ (μ : M X) f g → ∫ μ (λ x → f x + g x) ≈ ∫ μ f + ∫ μ g
∫-+ {X} μ f g =
  trans (∫ᴹ-cong {Ω X} μ {T (λ x → f x + g x)} {addX {Ω X} (T f) (T g)} λ where
      (lift nothing)  → sym (+-identityˡ 0#)
      (lift (just x)) → refl)
    (∫ᴹ-addX {Ω X} μ (T f) (T g))

∫-mono : ∀ (μ : M X) {f g} → (∀ x → f x ≤ g x) → ∫ μ f ≤ ∫ μ g
∫-mono {X} μ {f} {g} le = ∫ᴹ-monoX {Ω X} μ {T f} {T g} λ where
  (lift nothing)  → ≤-refl
  (lift (just x)) → le x

private
  fin-below : ∀ (μ : M X) (f g h : X → W) → (∀ x → f x ≤ g x + h x)
            → Bnd (∫ μ g) → Bnd (∫ μ h) → Bnd (∫ μ f)
  fin-below μ f g h le bg bh =
    let n , b = Is-+ bg bh
    in n , ≤-trans (∫-mono μ le) (≤-trans (≤-reflexive (∫-+ μ g h)) b)

  fin-summandʳ : ∀ {a b} → Bnd (a + b) → Bnd b
  fin-summandʳ {a} {b} (n , h) = n , ≤-trans ≤-+ʳ (≤-trans (≤-reflexive (+-comm b a)) h)

  fin-sum : ∀ (μ : M X) (f g : X → ℚ) → Bnd (∫ μ (λ x → cut (f x))) → Bnd (∫ μ (λ x → cut (g x)))
          → Bnd (∫ μ (λ x → cut (f x ℚ.+ g x)))
  fin-sum μ f g = fin-below μ _ _ _ (λ x → cut-+ (f x) (g x))

  fin-sum⁻ : ∀ (μ : M X) (f g : X → ℚ)
           → Bnd (∫ μ (λ x → cut (ℚ.- f x))) → Bnd (∫ μ (λ x → cut (ℚ.- g x)))
           → Bnd (∫ μ (λ x → cut (ℚ.- (f x ℚ.+ g x))))
  fin-sum⁻ μ f g = fin-below μ _ _ _ (λ x →
    ≤-trans (≤-reflexive (cut-cong (Data.Rational.Properties.neg-distrib-+ (f x) (g x)))) (cut-+ (ℚ.- f x) (ℚ.- g x)))
    where import Data.Rational.Properties

open Expectations.Laws commutativeSemiring Bnd Is-resp Is-0 Is-+ Is-* cancel-bnd fin-summandʳ
  M ∫ ret _>>=_ ∫-cong ∫-ret ∫->>= ∫-+ ∫-* ∫-zero
  cut cut-cong cut-fin cut-* cut-nonpos cut-sum fin-sum fin-sum⁻

measures : Measures (lsuc lzero)
measures = record
  { numbers = commutativeSemiring
  ; M       = M
  ; ∫       = ∫
  ; Expect  = Expect
  ; Finite  = Bnd
  ; ⌜_⌝     = λ q → cut q
  ; ret     = ret
  ; _>>=_   = _>>=_
  ; _⊙_     = _⊙_
  ; _⊕_     = _⊕_
  ; none    = none
  ; ∫-cong  = ∫-cong
  ; ∫-ret   = ∫-ret
  ; ∫->>=   = ∫->>=
  ; ∫-⊙     = ∫-⊙
  ; ∫-⊕     = ∫-⊕ᴹ
  ; ∫-none  = ∫-none
  ; ∫-*     = ∫-*
  ; ∫-swap  = ∫-swap
  ; ⌜0⌝     = cut-0
  ; ⌜1⌝     = cut-1
  ; Finite-resp   = Is-resp
  ; Expect-cong   = Expect-cong
  ; Expect-unique = Expect-unique
  ; Expect-+      = Expect-+
  ; Expect-*      = Expect-*
  ; Expect-minus  = Expect-minus
  ; Expect-∫      = Expect-∫
  ; Expect-≈ᴹ     = Expect-≈ᴹ
  ; Expect-map    = Expect-map
  ; Expect-map⁻   = Expect-map⁻
  }

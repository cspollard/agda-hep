{-# OPTIONS --without-K --safe #-}

-- The likelihood of a model fitted to runs (`docs/Model.md`, L1d): a Poisson
-- term for each bin, with the interpolated yields of `HEP.Stats.Interpolation`.
--
--   * For any interpolation `I`, it is the likelihood of the fitted model (`fit`).
--   * It is that of nature wherever `I` gives the true yields (`exact`).
--   * For a histogram of the DSL that each event fills at most once, this is so
--     at the points that were run, and everywhere if `Interpolates` holds.
--
-- ASSUMED: `Measures` and `Processes`; `describes`, the physics, that each run
-- describes the data at its point; and, away from the points, `Interpolates`.
-- Unbiased yields do not make the likelihood unbiased.
open import HEP.Stats.Measures using (Measures)
open import HEP.Stats.Poisson using (Processes; module Poisson)

module HEP.Stats.Fit {ℓ} (𝕄 : Measures ℓ) (ℙ : Processes 𝕄) where

open import Algebra.Bundles using (CommutativeSemiring)
open import Data.Bool.Base using (true)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.List.Base using (List; mapMaybe)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Rational.Base using (ℚ; _*_; NonNegative)
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality using (_≡_)
import Relation.Binary.Reasoning.Setoid as SetoidR

open import HEP.Backend.FillsOnce using (fillsOnceAt)
open import HEP.Category.Fold using (sumw)
open import HEP.DSL.Analysis using (Analysis)
open import HEP.DSL.Types
open import HEP.DSL.Variations using (Universe)
open import HEP.Semantics.Meaning.Lands using (landing; fillWeight)
open import HEP.Semantics.Specification using (binContent)
import HEP.Stats.Estimate as Estimate
import HEP.Stats.Histogram as Histogram
open import HEP.Stats.Interpolation using (module Runs)
import HEP.Stats.Likelihood as Likelihoods

open Measures 𝕄
open Processes ℙ
open Likelihoods 𝕄
open Poisson 𝕄 ℙ using (extended; bins; poisson; poisson-cong; count; ∏ᵂ-cong)
open Runs 𝕄
open Histogram 𝕄 ℙ
open Estimate 𝕄 using (Represents)
open Interpolation
private module N = CommutativeSemiring numbers

private variable
  X Θ : Set
  Γ Δ : Schema
  m n : ℕ

-- What is computed in practice: a Poisson term for each bin.
L̂ : (Fin m → M (Fin n)) → Interpolation Θ m n → Θ → List (Fin n) → W
L̂ κ I θ js = ∏ᵂ (λ i → poisson (apply I (results κ) θ i) (count i js))

-- For any `I`, it is the likelihood of the fitted model.
fit : ∀ (κ : Fin m → M (Fin n)) (I : Interpolation Θ m n)
    → Likelihood (λ θ → PPP (fitted κ I θ))
fit {n = n} κ I = record
  { reference = Exp (counting n) ; L = L̂ κ I
  ; is-density = λ θ f → let ν = fitted κ I ; ρ = Exp (counting n) in begin
      ∫ (PPP (ν θ)) f
        ≈⟨ is-density (extended (binned ν)) θ f ⟩
      ∫ (L (extended (binned ν)) θ ⊙ ρ) f
        ≈⟨ ∫-⊙ (L (extended (binned ν)) θ) ρ f ⟩
      ∫ ρ (λ js → L (extended (binned ν)) θ js *ᵂ f js)
        ≈⟨ ∫-cong ρ (λ js → N.*-congʳ (N.trans (bins ν θ js)
             (∏ᵂ-cong (λ i → poisson-cong (bin-template (apply I (results κ) θ) i) (count i js))))) ⟩
      ∫ ρ (λ js → L̂ κ I θ js *ᵂ f js)
        ≈⟨ ∫-⊙ (L̂ κ I θ) ρ f ⟨
      ∫ (L̂ κ I θ ⊙ ρ) f ∎ }
  where open SetoidR N.setoid

PPP-cong : ∀ {μ ν : M X} → μ ≈ᴹ ν → PPP μ ≈ᴹ PPP ν
PPP-cong {μ = μ} {ν} p f = begin
  ∫ (PPP μ) f
    ≈⟨ ∫-⊙ _ (Exp μ) f ⟩
  ∫ (Exp μ) (λ xs → exp⁻ (mass μ) *ᵂ f xs)
    ≈⟨ Exp-cong p _ ⟩
  ∫ (Exp ν) (λ xs → exp⁻ (mass μ) *ᵂ f xs)
    ≈⟨ ∫-cong (Exp ν) (λ xs → N.*-congʳ (exp⁻-cong (p (λ _ → 1ᵂ)))) ⟩
  ∫ (Exp ν) (λ xs → exp⁻ (mass ν) *ᵂ f xs)
    ≈⟨ ∫-⊙ _ (Exp ν) f ⟨
  ∫ (PPP ν) f ∎
  where open SetoidR N.setoid

-- It is that of the true model wherever the yields agree. The reference has
-- neither `θ` nor `I` in it, so values at different `θ` can be compared.
exact : ∀ {κ : Fin m → M (Fin n)} {I : Interpolation Θ m n} {ν} θ
      → Agrees κ I ν θ → PPP (ν θ) ≈ᴹ L̂ κ I θ ⊙ Exp (counting n)
exact {κ = κ} {I} {ν} θ p f =
  N.trans (N.sym (PPP-cong (agrees {κ = κ} {I = I} {ν = ν} {θ = θ} p) f)) (is-density (fit κ I) θ f)

----------------------------------------------------------------------
-- A histogram of the DSL
----------------------------------------------------------------------

module _
  -- Simulation: the analysis `a` fills `h`, and runs in the universe `u s` on
  -- events that stand for `μ s`. A run may differ in either or both.
  (a : Analysis Γ) (h : String) (u : Fin m → Universe) (μ : Fin m → M (Row Γ))
  (nn : ∀ s r → NonNegative (fillWeight (u s) a h r))
  -- Data: the analysis `d` fills `h′`, and nature is `ν`.
  (d : Analysis Δ) (h′ : String) (v : Universe) (ν : Θ → M (Row Δ))
  (fin : ∀ θ → Finite (mass (ν θ)))
  (n : ℕ)
  where

  runs : Fin m → M (Fin n)
  runs s = yields (u s) a h n (corrected (u s) a h (nn s) (μ s))

  truth : Θ → M (Fin n)
  truth θ = yields v d h′ n (ν θ)

  observed : Θ → M (List (Fin n))
  observed θ = map (mapMaybe (landing v d h′ n)) (PPP (ν θ))

  density-at : ∀ (I : Interpolation Θ m n) θ → Agrees runs I truth θ
             → observed θ ≈ᴹ L̂ runs I θ ⊙ Exp (counting n)
  density-at I θ p f =
    N.trans (PPP-select (landing v d h′ n) (ν θ) (fin θ) f) (exact {κ = runs} {I = I} {ν = truth} θ p f)

  module _
    (I : Interpolation Θ m n) (point : Fin m → Θ)
    -- The physics: run `s` describes the data, if nature is at `point s`.
    (describes : ∀ s → Describes (u s) a h (nn s) (μ s) v d h′ (ν (point s)) n)
    where

    -- At the points nothing else is assumed.
    likelihood-at-points
      : AtPoints I point → ∀ s
      → observed (point s) ≈ᴹ L̂ runs I (point s) ⊙ Exp (counting n)
    likelihood-at-points p s =
      density-at I (point s) (at-points {I = I} {point} {truth} p describes s)

    -- Everywhere, given the one assumption about `I`.
    likelihood : Interpolates I point truth → Likelihood observed
    likelihood p = record
      { reference = Exp (counting n) ; L = L̂ runs I
      ; is-density = λ θ →
          density-at I θ (interpolates {I = I} {point} {truth} p describes θ) }

-- One sample, run at all points: interpolating its histograms linearly is
-- unbiased for the yields that `L̂` uses. The likelihood itself is not linear in
-- them, so this does not make `L̂` unbiased (finite simulation, after L1).
interpolated-unbiased
  : ∀ (a : Analysis Γ) h → fillsOnceAt h a ≡ true
  → ∀ (u : Fin (suc m) → Universe) (nn : ∀ s r → NonNegative (fillWeight (u s) a h r))
  → ∀ (c : Fin (suc m) → ℚ) (nnᶜ : ∀ s → NonNegative (c s))
  → ∀ k {P μ} → mass P ≈ 1ᵂ → Represents k P μ → (b : Fin n)
  → let κ = λ s → yields (u s) a h n (corrected (u s) a h (nn s) μ) in
    (∀ s → Finite (bin (κ s) b))
  → Expect (draws k P)
      (λ es → Σℚ (λ s → c s * sumw (binContent (u s) a h (toℕ b) es)))
      (Σᵂ (λ s → ⌜ c s ⌝ {{nnᶜ s}} *ᵂ bin (κ s) b))
interpolated-unbiased {n = n} a h once u nn c nnᶜ k p rep b fin =
  linear-unbiased c nnᶜ (λ s → estimates a h once (u s) (nn s) n b k p rep (fin s))

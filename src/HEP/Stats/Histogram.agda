{-# OPTIONS --without-K --safe #-}

-- From a histogram of the DSL to a likelihood (`docs/Model.md`, L1c). If each
-- event fills it at most once, then
--
--   * on data, its contents are the counts that the likelihood is about;
--   * for Poisson data, that likelihood is a Poisson term for each bin;
--   * on simulation, its contents are unbiased for the yields in those terms.
open import HEP.Stats.Measures using (Measures)
open import HEP.Stats.Poisson using (Processes; module Poisson)

module HEP.Stats.Histogram {ℓ} (𝕄 : Measures ℓ) (ℙ : Processes 𝕄) where

open import Algebra.Bundles using (CommutativeSemiring)
open import Data.Bool.Base using (true; false; if_then_else_)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base as List using (List; []; _∷_; mapMaybe)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
open import Function.Base using (id)
open import Data.Nat.Base using (ℕ; zero; suc) renaming (_+_ to _+ᴺ_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; NonNegative)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary.Decidable.Core using (does; yes; no)

open import HEP.Backend.FillsOnce using (fillsOnceAt)
open import HEP.Category.Fold using (sumw)
open import HEP.DSL.Analysis using (Analysis)
open import HEP.DSL.Types
open import HEP.DSL.Variations using (Universe)
open import HEP.Semantics.Meaning.Integrand using (total; integrand; binΣw; binContent-sum)
open import HEP.Semantics.Meaning.Lands
open import HEP.Semantics.Specification using (binContent)
import HEP.Stats.Estimate as Estimate
import HEP.Stats.Likelihood as Likelihoods

open Measures 𝕄
open Processes ℙ
open Likelihoods 𝕄
open Estimate 𝕄 using (Represents; unbiased-bin; fromℕℚ-suc)
open Poisson 𝕄 ℙ
private module N = CommutativeSemiring numbers

private variable
  Θ : Set
  Γ Δ : Schema

------------------------------------------------------------------------
-- On data
------------------------------------------------------------------------

private
  fromℕℚ-+ : ∀ m n → fromℕℚ (m +ᴺ n) ≡ fromℕℚ m + fromℕℚ n
  fromℕℚ-+ zero    n = sym (ℚP.+-identityˡ _)
  fromℕℚ-+ (suc m) n =
    trans (fromℕℚ-suc (m +ᴺ n))
      (trans (cong (1ℚ +_) (fromℕℚ-+ m n))
        (trans (sym (ℚP.+-assoc 1ℚ (fromℕℚ m) (fromℕℚ n)))
               (cong (_+ fromℕℚ n) (sym (fromℕℚ-suc m)))))

  isAt-same : ∀ {n} (b i : Fin n) → isAt b (just i) ≡ fromℕℚ (same b i)
  isAt-same zero    zero    = refl
  isAt-same zero    (suc _) = refl
  isAt-same (suc _) zero    = refl
  isAt-same (suc b) (suc i) = isAt-same b i

  -- One more event, which may land nowhere.
  count-maybe : ∀ {n} (b : Fin n) m ms
              → isAt b m + fromℕℚ (count b ms)
                ≡ fromℕℚ (count b (maybe′ _∷_ id m ms))
  count-maybe b nothing  ms = ℚP.+-identityˡ _
  count-maybe b (just i) ms =
    trans (cong (_+ fromℕℚ (count b ms)) (isAt-same b i))
          (sym (fromℕℚ-+ (same b i) (count b ms)))

-- Data has weight 1 and no scale factors. Its histogram is the counts.
data-counts
  : ∀ (a : Analysis Γ) h → fillsOnceAt h a ≡ true
  → ∀ u → (∀ r → fillWeight u a h r ≡ 1ℚ)
  → ∀ {n} (b : Fin n) rs
  → sumw (binContent u a h (toℕ b) (List.map (mkEvent 1ℚ) rs))
    ≡ fromℕℚ (count b (mapMaybe (landing u a h n) rs))
data-counts {Γ = Γ} a h once u unweighted {n} b rs =
  trans (binContent-sum u a h (toℕ b) (List.map (mkEvent 1ℚ) rs)) (go rs)
  where
    φ : Event Γ → ℚ
    φ e = weight e * integrand (binΣw h (toℕ b)) u a (row e)

    one : ∀ r → φ (mkEvent 1ℚ r) ≡ isAt b (landing u a h n r)
    one r = trans (ℚP.*-identityˡ _)
      (trans (integrand-lands a h once u b r)
        (trans (cong (_* isAt b (landing u a h n r)) (unweighted r))
               (ℚP.*-identityˡ _)))

    go : ∀ rs → total φ (List.map (mkEvent 1ℚ) rs)
                ≡ fromℕℚ (count b (mapMaybe (landing u a h n) rs))
    go []       = refl
    go (r ∷ rs) =
      trans (cong₂ _+_ (one r) (go rs))
            (count-maybe b (landing u a h n r) (mapMaybe (landing u a h n) rs))

-- The yields that a model of data predicts for the histogram.
yields : Universe → Analysis Γ → String → ∀ n → M (Row Γ) → M (Fin n)
yields u a h n μ = selected (landing u a h n) μ

-- The likelihood of those counts, when what is recorded is Poisson.
histogram
  : ∀ u (a : Analysis Γ) h n {μ : Θ → M (Row Γ)} → (∀ θ → Finite (mass (μ θ)))
  → Likelihood (λ θ → map (mapMaybe (landing u a h n)) (PPP (μ θ)))
histogram u a h n fin = observed (landing u a h n) fin (binned _)

histogram-bins
  : ∀ u (a : Analysis Γ) h n {μ : Θ → M (Row Γ)} (fin : ∀ θ → Finite (mass (μ θ))) θ js
  → L (histogram u a h n fin) θ js
    ≈ ∏ᵂ (λ b → poisson (bin (yields u a h n (μ θ)) b) (count b js))
histogram-bins u a h n {μ} fin θ js = bins (λ θ′ → yields u a h n (μ θ′)) θ js

------------------------------------------------------------------------
-- On simulation
------------------------------------------------------------------------

-- Scale factors are a density: simulation, corrected by the analysis.
corrected : ∀ u (a : Analysis Γ) h → (∀ r → NonNegative (fillWeight u a h r))
          → M (Row Γ) → M (Row Γ)
corrected u a h nn μ = (λ r → ⌜ fillWeight u a h r ⌝ {{nn r}}) ⊙ μ

private
  ⌜⌝-cong : ∀ {p q} .{{_ : NonNegative p}} .{{_ : NonNegative q}} → p ≡ q → ⌜ p ⌝ ≈ ⌜ q ⌝
  ⌜⌝-cong refl = N.refl

  isAt-nn : ∀ {n} (b : Fin n) m → NonNegative (isAt b m)
  isAt-nn b nothing  = _
  isAt-nn b (just i) with does (b ≟ i)
  ... | true  = _
  ... | false = _

  at-does : ∀ {n} (b i : Fin n) → at b i ≈ (if does (b ≟ i) then 1ᵂ else 0ᵂ)
  at-does zero    zero    = N.refl
  at-does zero    (suc _) = N.refl
  at-does (suc _) zero    = N.refl
  at-does (suc b) (suc i) = at-does b i

  chosen : ∀ c w .{{_ : NonNegative w}}
             .{{_ : NonNegative (w * (if c then 1ℚ else 0ℚ))}}
         → ⌜ w * (if c then 1ℚ else 0ℚ) ⌝ ≈ ⌜ w ⌝ *ᵂ (if c then 1ᵂ else 0ᵂ)
  chosen true  w = N.trans (⌜⌝-cong (ℚP.*-identityʳ w)) (N.sym (N.*-identityʳ _))
  chosen false w =
    N.trans (N.trans (⌜⌝-cong (ℚP.*-zeroʳ w)) ⌜0⌝) (N.sym (N.zeroʳ _))

  -- One fill of weight `w`, as a density and then a bin.
  weighed : ∀ {n} (b : Fin n) m w .{{_ : NonNegative w}}
              .{{_ : NonNegative (w * isAt b m)}}
          → ⌜ w * isAt b m ⌝ ≈ ⌜ w ⌝ *ᵂ ∫ (maybe-ret m) (at b)
  weighed b nothing  w =
    N.trans (N.trans (⌜⌝-cong (ℚP.*-zeroʳ w)) ⌜0⌝)
      (N.sym (N.trans (N.*-congˡ (∫-none _)) (N.zeroʳ _)))
  weighed b (just i) w =
    N.trans (chosen (does (b ≟ i)) w)
      (N.*-congˡ (N.sym (N.trans (∫-ret i (at b)) (at-does b i))))

-- A sample that stands for `μ` estimates the yields of the corrected `μ`.
estimates
  : ∀ (a : Analysis Γ) h → fillsOnceAt h a ≡ true
  → ∀ u (nn : ∀ r → NonNegative (fillWeight u a h r)) n (b : Fin n)
  → ∀ k {P μ} → mass P ≈ 1ᵂ → Represents k P μ
  → Finite (bin (yields u a h n (corrected u a h nn μ)) b)
  → Expect (draws k P) (λ es → sumw (binContent u a h (toℕ b) es))
           (bin (yields u a h n (corrected u a h nn μ)) b)
estimates {Γ = Γ} a h once u nn n b k {μ = μ} p rep fin =
  unbiased-bin u a h (toℕ b) k p rep
    (Expect-cong μ (λ r → sym (integrand-lands a h once u b r)) (N.sym integral)
      (Expect-∫ μ f f-nn (Finite-resp integral fin)))
  where
    f : Row Γ → ℚ
    f r = fillWeight u a h r * isAt b (landing u a h n r)

    f-nn : ∀ r → NonNegative (f r)
    f-nn r = ℚP.nonNeg*nonNeg⇒nonNeg (fillWeight u a h r) {{nn r}}
               (isAt b (landing u a h n r)) {{isAt-nn b (landing u a h n r)}}

    integral : bin (yields u a h n (corrected u a h nn μ)) b
               ≈ ∫ μ (λ r → ⌜ f r ⌝ {{f-nn r}})
    integral = N.trans (∫->>= (corrected u a h nn μ) _ _)
      (N.trans (∫-⊙ _ μ _)
        (∫-cong μ (λ r → N.sym
          (weighed b (landing u a h n r) (fillWeight u a h r) {{nn r}} {{f-nn r}}))))

-- The analysis of simulation `a`, in universe `u`, describes what the analysis
-- of data `d` sees of `ν`. This is the physics: that the simulation, its scale
-- factors and its variations are right for this histogram.
Describes : ∀ u (a : Analysis Γ) h → (∀ r → NonNegative (fillWeight u a h r)) → M (Row Γ)
          → Universe → Analysis Δ → String → M (Row Δ) → ℕ → Set ℓ
Describes u a h nn μ v d h′ ν n =
  yields u a h n (corrected u a h nn μ) ≈ᴹ yields v d h′ n ν

-- One way to prove it. If the analysis has no scale factors, and in universe `u`
-- an event lands where the changed event `c r` lands on data, then simulation
-- describes nature with that change made to every event.
describes-changed
  : ∀ u (a : Analysis Γ) h (nn : ∀ r → NonNegative (fillWeight u a h r))
  → ∀ v (d : Analysis Δ) h′ n (c : Row Γ → Row Δ)
  → (∀ r → fillWeight u a h r ≡ 1ℚ) → (∀ r → landing u a h n r ≡ landing v d h′ n (c r))
  → ∀ μ → Describes u a h nn μ v d h′ (map c μ) n
describes-changed u a h nn v d h′ n c unweighted lands μ f =
  N.trans (∫->>= (corrected u a h nn μ) _ f)
    (N.trans (∫-⊙ _ μ _)
      (N.trans (∫-cong μ (λ r → N.trans
          (N.*-congʳ (N.trans (⌜⌝-cong {{nn r}} (unweighted r)) ⌜1⌝))
          (N.trans (N.*-identityˡ _)
                   (N.reflexive (cong (λ m → ∫ (maybe-ret m) f) (lands r))))))
        (N.sym (N.trans (∫->>= (map c μ) _ f) (∫-map c μ _)))))

-- Then simulation is unbiased for the yields in the likelihood of the data.
estimates-data
  : ∀ (a : Analysis Γ) h → fillsOnceAt h a ≡ true
  → ∀ u (nn : ∀ r → NonNegative (fillWeight u a h r)) n (b : Fin n)
  → ∀ k {P μ} → mass P ≈ 1ᵂ → Represents k P μ
  → ∀ v (d : Analysis Δ) h′ {ν} → Describes u a h nn μ v d h′ ν n
  → Finite (bin (yields v d h′ n ν) b)
  → Expect (draws k P) (λ es → sumw (binContent u a h (toℕ b) es)) (bin (yields v d h′ n ν) b)
estimates-data a h once u nn n b k p rep v d h′ same fin =
  Expect-cong _ (λ _ → refl) (same (at b))
    (estimates a h once u nn n b k p rep (Finite-resp (N.sym (same (at b))) fin))

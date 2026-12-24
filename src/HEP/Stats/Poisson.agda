{-# OPTIONS --without-K --safe #-}

-- Poisson data (`docs/Model.md`, §4, L1c): its likelihood is one case of
-- `HEP.Stats.Likelihood`, unbinned or binned, and is a count times a shape.
module HEP.Stats.Poisson where

open import Algebra.Bundles using (CommutativeSemiring)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_; length; mapMaybe)
open import Data.Maybe.Base using (Maybe)
open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Unit.Base using (tt)
open import Level using () renaming (suc to lsuc)
import Relation.Binary.Reasoning.Setoid as SetoidR

open import HEP.Stats.Measures using (Measures)
import HEP.Stats.Likelihood as Likelihoods

private variable
  Θ X Y : Set

-- What is assumed. It needs `exp`, which the finite instance does not have.
record Processes {ℓ} (𝕄 : Measures ℓ) : Set (lsuc ℓ) where
  open Measures 𝕄
  field
    exp⁻ : W → W                                 -- `e^(−v)`
    Exp  : M X → M (List X)                      -- `Σₙ μⁿ / n!`

  PPP : M X → M (List X)
  PPP μ = constantly (exp⁻ (mass μ)) (Exp μ)

  -- What an analysis with at most one `y` for each event makes of a measure.
  selected : (X → Maybe Y) → M X → M Y
  selected k μ = μ >>= λ x → maybe-ret (k x)

  field
    exp⁻-cong   : ∀ {a b} → a ≈ b → exp⁻ a ≈ exp⁻ b
    exp⁻-0      : exp⁻ 0ᵂ ≈ 1ᵂ
    exp⁻-+      : ∀ a b → exp⁻ (a +ᵂ b) ≈ exp⁻ a *ᵂ exp⁻ b
    Exp-cong    : ∀ {μ ν : M X} → μ ≈ᴹ ν → Exp μ ≈ᴹ Exp ν
    Exp-density : ∀ g (ρ : M X) → Exp (g ⊙ ρ) ≈ᴹ ∏ g ⊙ Exp ρ
    PPP-prob    : ∀ (μ : M X) → Finite (mass μ) → mass (PPP μ) ≈ 1ᵂ
    -- An analysis of Poisson data gives Poisson data (from `PPP-split` of `qbs`).
    PPP-select  : ∀ (k : X → Maybe Y) (μ : M X) → Finite (mass μ)
                → map (mapMaybe k) (PPP μ) ≈ᴹ PPP (selected k μ)

module Poisson {ℓ} (𝕄 : Measures ℓ) (ℙ : Processes 𝕄) where
  open Measures 𝕄
  open Processes ℙ
  open Likelihoods 𝕄
  private
    module N = CommutativeSemiring numbers
    open SetoidR N.setoid
    open import Algebra.Properties.CommutativeSemigroup N.*-commutativeSemigroup
      using (x∙yz≈y∙xz; interchange)

  -- The extended likelihood: `e^(−ν) ∏ᵢ g(xᵢ)`.
  extended : {ν : Θ → M Y} → Likelihood ν → Likelihood (λ θ → PPP (ν θ))
  extended {ν = ν} l = record
    { reference  = Exp (reference l)
    ; L          = λ θ ys → exp⁻ (mass (ν θ)) *ᵂ ∏ (L l θ) ys
    ; is-density = λ θ f → let ρ = reference l ; g = L l θ ; e = exp⁻ (mass (ν θ)) in begin
        ∫ (PPP (ν θ)) f
          ≈⟨ ∫-⊙ _ (Exp (ν θ)) f ⟩
        ∫ (Exp (ν θ)) (λ ys → e *ᵂ f ys)
          ≈⟨ Exp-cong (is-density l θ) _ ⟩
        ∫ (Exp (g ⊙ ρ)) (λ ys → e *ᵂ f ys)
          ≈⟨ Exp-density g ρ _ ⟩
        ∫ (∏ g ⊙ Exp ρ) (λ ys → e *ᵂ f ys)
          ≈⟨ ∫-⊙ _ (Exp ρ) _ ⟩
        ∫ (Exp ρ) (λ ys → ∏ g ys *ᵂ (e *ᵂ f ys))
          ≈⟨ ∫-cong (Exp ρ) (λ ys → N.trans (x∙yz≈y∙xz _ _ _) (N.sym (N.*-assoc _ _ _))) ⟩
        ∫ (Exp ρ) (λ ys → (e *ᵂ ∏ g ys) *ᵂ f ys)
          ≈⟨ ∫-⊙ (λ ys → e *ᵂ ∏ g ys) (Exp ρ) f ⟨
        ∫ ((λ ys → e *ᵂ ∏ g ys) ⊙ Exp ρ) f ∎ }

  -- Nature is Poisson, and an analysis selects from it.
  observed : (k : X → Maybe Y) {μ : Θ → M X} → (∀ θ → Finite (mass (μ θ)))
           → Likelihood (λ θ → selected k (μ θ))
           → Likelihood (λ θ → map (mapMaybe k) (PPP (μ θ)))
  observed k {μ} fin l = transfer (λ θ → PPP-select k (μ θ) (fin θ)) (extended l)

  pow : W → ℕ → W
  pow v zero    = 1ᵂ
  pow v (suc n) = v *ᵂ pow v n

  -- `e^(−v) vⁿ`: a Poisson term, up to `n!`, which has no parameter in it.
  poisson : W → ℕ → W
  poisson v n = exp⁻ v *ᵂ pow v n

  pow-cong : ∀ {a b} → a ≈ b → ∀ n → pow a n ≈ pow b n
  pow-cong q zero    = N.refl
  pow-cong q (suc n) = N.*-cong q (pow-cong q n)

  poisson-cong : ∀ {a b} → a ≈ b → ∀ n → poisson a n ≈ poisson b n
  poisson-cong q n = N.*-cong (exp⁻-cong q) (pow-cong q n)

  ∏-pow : ∀ c (xs : List X) → ∏ (λ _ → c) xs ≈ pow c (length xs)
  ∏-pow c []       = N.refl
  ∏-pow c (_ ∷ xs) = N.*-congˡ (∏-pow c xs)

  -- A number of events at the rate `r θ`, and nothing else about them. A
  -- constraint on a parameter is often one.
  counted : (r : Θ → W) → Likelihood (λ θ → PPP (constantly (r θ) (ret tt)))
  counted r = restate (extended (on-point (λ θ → constantly (r θ) (ret tt))))
    (λ θ xs → poisson (r θ) (length xs))
    (λ θ xs → N.trans (N.*-congˡ (∏-pow _ xs)) (poisson-cong (rate (r θ)) (length xs)))
    where
      rate : ∀ c → mass (constantly c (ret tt)) ≈ c
      rate c = N.trans (∫-⊙ (λ _ → c) (ret tt) _) (N.trans (∫-ret tt _) (N.*-identityʳ c))

  -- A count and a shape: the two halves of the extended likelihood.
  count×shape
    : ∀ (c : Θ → W) {ν : Θ → M Y} (l : Likelihood ν) → Normalises c ν
    → ∀ θ ys → L (extended l) θ ys
               ≈ poisson (mass (ν θ)) (length ys) *ᵂ L (of-shape (length ys) c l) θ ys
  count×shape c {ν} l p θ ys =
    N.trans (N.*-congˡ (rescale ys)) (N.sym (N.*-assoc _ _ _))
    where
      m = mass (ν θ)
      g = L l θ

      rescale : ∀ ys → ∏ g ys ≈ pow m (length ys) *ᵂ ∏ (λ y → c θ *ᵂ g y) ys
      rescale []       = N.sym (N.*-identityˡ _)
      rescale (y ∷ ys) = begin
        g y *ᵂ ∏ g ys
          ≈⟨ N.*-cong (N.sym (N.trans (N.sym (N.*-assoc _ _ _))
               (N.trans (N.*-congʳ (N.trans (N.*-comm _ _) (p θ))) (N.*-identityˡ _))))
               (rescale ys) ⟩
        (m *ᵂ (c θ *ᵂ g y)) *ᵂ (pow m (length ys) *ᵂ ∏ (λ y → c θ *ᵂ g y) ys)
          ≈⟨ interchange _ _ _ _ ⟩
        (m *ᵂ pow m (length ys)) *ᵂ ((c θ *ᵂ g y) *ᵂ ∏ (λ y → c θ *ᵂ g y) ys) ∎

  same : ∀ {n} → Fin n → Fin n → ℕ
  same zero    zero    = 1
  same zero    (suc _) = 0
  same (suc _) zero    = 0
  same (suc i) (suc j) = same i j

  -- How many events are in bin `i`.
  count : ∀ {n} → Fin n → List (Fin n) → ℕ
  count i []       = 0
  count i (j ∷ js) = same i j + count i js

  ∏ᵂ-cong : ∀ {n} {f g : Fin n → W} → (∀ i → f i ≈ g i) → ∏ᵂ f ≈ ∏ᵂ g
  ∏ᵂ-cong {zero}  p = N.refl
  ∏ᵂ-cong {suc n} p = N.*-cong (p zero) (∏ᵂ-cong (λ i → p (suc i)))

  private
    pow-+ : ∀ v a b → pow v (a + b) ≈ pow v a *ᵂ pow v b
    pow-+ v zero    b = N.sym (N.*-identityˡ _)
    pow-+ v (suc a) b = N.trans (N.*-congˡ (pow-+ v a b)) (N.sym (N.*-assoc _ _ _))

    ∏ᵂ-1 : ∀ n → ∏ᵂ {n} (λ _ → 1ᵂ) ≈ 1ᵂ
    ∏ᵂ-1 zero    = N.refl
    ∏ᵂ-1 (suc n) = N.trans (N.*-identityˡ _) (∏ᵂ-1 n)

    ∏ᵂ-* : ∀ {n} (f g : Fin n → W) → ∏ᵂ (λ i → f i *ᵂ g i) ≈ ∏ᵂ f *ᵂ ∏ᵂ g
    ∏ᵂ-* {zero}  f g = N.sym (N.*-identityˡ _)
    ∏ᵂ-* {suc n} f g = N.trans (N.*-congˡ (∏ᵂ-* (λ i → f (suc i)) (λ i → g (suc i))))
                               (interchange _ _ _ _)

    -- One event is in one bin.
    ∏-one : ∀ {n} (g : Fin n → W) j → ∏ᵂ (λ i → pow (g i) (same i j)) ≈ g j
    ∏-one {suc n} g zero    = N.trans (N.*-cong (N.*-identityʳ _) (∏ᵂ-1 n)) (N.*-identityʳ _)
    ∏-one {suc n} g (suc j) = N.trans (N.*-identityˡ _) (∏-one (λ i → g (suc i)) j)

    exp⁻-Σ : ∀ {n} (f : Fin n → W) → exp⁻ (Σᵂ f) ≈ ∏ᵂ (λ i → exp⁻ (f i))
    exp⁻-Σ {zero}  f = exp⁻-0
    exp⁻-Σ {suc n} f = N.trans (exp⁻-+ _ _) (N.*-congˡ (exp⁻-Σ (λ i → f (suc i))))

  ∏-bins : ∀ {n} (g : Fin n → W) js → ∏ g js ≈ ∏ᵂ (λ i → pow (g i) (count i js))
  ∏-bins {n} g []       = N.sym (∏ᵂ-1 n)
  ∏-bins     g (j ∷ js) = begin
    g j *ᵂ ∏ g js
      ≈⟨ N.*-cong (N.sym (∏-one g j)) (∏-bins g js) ⟩
    ∏ᵂ (λ i → pow (g i) (same i j)) *ᵂ ∏ᵂ (λ i → pow (g i) (count i js))
      ≈⟨ ∏ᵂ-* (λ i → pow (g i) (same i j)) (λ i → pow (g i) (count i js)) ⟨
    ∏ᵂ (λ i → pow (g i) (same i j) *ᵂ pow (g i) (count i js))
      ≈⟨ ∏ᵂ-cong (λ i → pow-+ (g i) (same i j) (count i js)) ⟨
    ∏ᵂ (λ i → pow (g i) (count i (j ∷ js))) ∎

  -- Bins: a Poisson term for each. With one bin this is a counting experiment.
  bins
    : ∀ {n} (ν : Θ → M (Fin n)) θ js
    → L (extended (binned ν)) θ js ≈ ∏ᵂ (λ i → poisson (bin (ν θ) i) (count i js))
  bins ν θ js = begin
    exp⁻ (mass (ν θ)) *ᵂ ∏ (bin (ν θ)) js
      ≈⟨ N.*-cong (N.trans (exp⁻-cong (mass-bins (ν θ))) (exp⁻-Σ (bin (ν θ)))) (∏-bins _ js) ⟩
    ∏ᵂ (λ i → exp⁻ (bin (ν θ) i)) *ᵂ ∏ᵂ (λ i → pow (bin (ν θ) i) (count i js))
      ≈⟨ ∏ᵂ-* (λ i → exp⁻ (bin (ν θ) i)) (λ i → pow (bin (ν θ) i) (count i js)) ⟨
    ∏ᵂ (λ i → poisson (bin (ν θ) i) (count i js)) ∎

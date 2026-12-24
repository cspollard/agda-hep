{-# OPTIONS --without-K --safe #-}

-- A likelihood of a model is the density of its data, for each value of the
-- parameters, against one reference measure (`docs/Model.md`, §4). Nothing here
-- is about counts: Poisson data (`HEP.Stats.Poisson`), a fixed number of events
-- and normalised shapes are ways to build one.
open import HEP.Stats.Measures using (Measures)

module HEP.Stats.Likelihood {ℓ} (𝕄 : Measures ℓ) where

open import Algebra.Bundles using (CommutativeSemiring)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
import Relation.Binary.Reasoning.Setoid as SetoidR

open Measures 𝕄
private
  module N = CommutativeSemiring numbers
  open SetoidR N.setoid
  open import Algebra.Properties.CommutativeSemigroup N.*-commutativeSemigroup
    using (x∙yz≈y∙xz)

private variable
  Θ Θ′ D D′ X : Set

-- `L` is not unique: a factor that depends on the data alone may move between it
-- and the reference (`rebase`), and no inference sees it.
record Likelihood (k : Θ → M D) : Set ℓ where
  field
    reference  : M D
    L          : Θ → D → W
    is-density : ∀ θ → k θ ≈ᴹ L θ ⊙ reference
open Likelihood public

------------------------------------------------------------------------
-- What can be done with any likelihood
------------------------------------------------------------------------

-- An answer is any function of the likelihood of the data at hand.
infer : {k : Θ → M D} → Likelihood k → {Answer : Set} → ((Θ → W) → Answer) → D → Answer
infer l method d = method (λ θ → L l θ d)

-- A prior, weighed by the likelihood (not normalised).
posterior : {k : Θ → M D} → Likelihood k → M Θ → D → M Θ
posterior l π d = (λ θ → L l θ d) ⊙ π

-- Bayes: the joint measure, read from either side.
bayes : {k : Θ → M D} (l : Likelihood k) (π : M Θ) (F : Θ × D → W)
      → ∫ (π >>= λ θ → map (θ ,_) (k θ)) F
        ≈ ∫ (reference l >>= λ d → map (_, d) (posterior l π d)) F
bayes l π F = begin
  ∫ (π >>= λ θ → map (θ ,_) (_)) F
    ≈⟨ ∫->>= π _ F ⟩
  ∫ π (λ θ → ∫ (map (θ ,_) _) F)
    ≈⟨ ∫-cong π (λ θ → N.trans (∫-map (θ ,_) _ F)
         (N.trans (is-density l θ _) (∫-⊙ (L l θ) (reference l) _))) ⟩
  ∫ π (λ θ → ∫ (reference l) (λ d → L l θ d *ᵂ F (θ , d)))
    ≈⟨ ∫-swap π (reference l) _ ⟩
  ∫ (reference l) (λ d → ∫ π (λ θ → L l θ d *ᵂ F (θ , d)))
    ≈⟨ ∫-cong (reference l) (λ d → N.trans (∫-map (_, d) (posterior l π d) F)
         (∫-⊙ (λ θ → L l θ d) π _)) ⟨
  ∫ (reference l) (λ d → ∫ (map (_, d) (posterior l π d)) F)
    ≈⟨ ∫->>= (reference l) _ F ⟨
  ∫ (reference l >>= λ d → map (_, d) (posterior l π d)) F ∎

------------------------------------------------------------------------
-- Building likelihoods
------------------------------------------------------------------------

-- Models that are equal as measures have the same likelihoods.
transfer : {k k′ : Θ → M D} → (∀ θ → k′ θ ≈ᴹ k θ) → Likelihood k → Likelihood k′
transfer p l = record
  { reference = reference l ; L = L l
  ; is-density = λ θ f → N.trans (p θ f) (is-density l θ f) }

-- Another formula for the same likelihood.
restate : {k : Θ → M D} (l : Likelihood k) (L′ : Θ → D → W)
        → (∀ θ d → L l θ d ≈ L′ θ d) → Likelihood k
restate l L′ p = record
  { reference = reference l ; L = L′
  ; is-density = λ θ f → N.trans (is-density l θ f) (N.trans (∫-⊙ (L l θ) (reference l) f)
      (N.trans (∫-cong (reference l) (λ d → N.*-congʳ (p θ d)))
               (N.sym (∫-⊙ (L′ θ) (reference l) f)))) }

-- Other parameters.
reparametrise : (f : Θ′ → Θ) {k : Θ → M D} → Likelihood k → Likelihood (λ θ → k (f θ))
reparametrise f l = record
  { reference = reference l ; L = λ θ → L l (f θ) ; is-density = λ θ → is-density l (f θ) }

-- Another reference: the factor `h` has no parameter in it.
rebase : {k : Θ → M D} (l : Likelihood k) (h : D → W) (ρ : M D)
       → reference l ≈ᴹ h ⊙ ρ → Likelihood k
rebase l h ρ p = record
  { reference = ρ ; L = λ θ d → L l θ d *ᵂ h d
  ; is-density = λ θ f → begin
      ∫ _ f                                  ≈⟨ is-density l θ f ⟩
      ∫ (L l θ ⊙ reference l) f              ≈⟨ ∫-⊙ (L l θ) (reference l) f ⟩
      ∫ (reference l) (λ d → L l θ d *ᵂ f d) ≈⟨ p _ ⟩
      ∫ (h ⊙ ρ) (λ d → L l θ d *ᵂ f d)       ≈⟨ ∫-⊙ h ρ _ ⟩
      ∫ ρ (λ d → h d *ᵂ (L l θ d *ᵂ f d))    ≈⟨ ∫-cong ρ (λ d → N.trans
                                                 (x∙yz≈y∙xz _ _ _) (N.sym (N.*-assoc _ _ _))) ⟩
      ∫ ρ (λ d → (L l θ d *ᵂ h d) *ᵂ f d)    ≈⟨ ∫-⊙ (λ d → L l θ d *ᵂ h d) ρ f ⟨
      ∫ ((λ d → L l θ d *ᵂ h d) ⊙ ρ) f       ∎ }

-- Independent measurements that share the parameters. A constraint is one.
_⊠_ : {k : Θ → M D} {k′ : Θ → M D′} → Likelihood k → Likelihood k′
    → Likelihood (λ θ → k θ ⊗ k′ θ)
l ⊠ l′ = record
  { reference = reference l ⊗ reference l′
  ; L = λ θ (d , d′) → L l θ d *ᵂ L l′ θ d′
  ; is-density = λ θ f → let α = reference l ; β = reference l′ ; g = L l θ ; h = L l′ θ in begin
      ∫ (_ ⊗ _) f
        ≈⟨ ∫-⊗ _ _ f ⟩
      ∫ _ (λ x → ∫ _ (λ y → f (x , y)))
        ≈⟨ N.trans (is-density l θ _) (∫-⊙ g α _) ⟩
      ∫ α (λ x → g x *ᵂ ∫ _ (λ y → f (x , y)))
        ≈⟨ ∫-cong α (λ x → N.trans (N.*-congˡ (N.trans (is-density l′ θ _) (∫-⊙ h β _)))
             (N.trans (N.sym (∫-* β (g x) _)) (∫-cong β (λ y → N.sym (N.*-assoc _ _ _))))) ⟩
      ∫ α (λ x → ∫ β (λ y → (g x *ᵂ h y) *ᵂ f (x , y)))
        ≈⟨ N.trans (∫-⊙ _ (α ⊗ β) f) (∫-⊗ α β _) ⟨
      ∫ ((λ (x , y) → g x *ᵂ h y) ⊙ (α ⊗ β)) f ∎ }

-- `n` independent draws, with `n` fixed.
iid : ∀ n {k : Θ → M D} → Likelihood k → Likelihood (λ θ → draws n (k θ))
iid n l = record
  { reference = draws n (reference l) ; L = λ θ → ∏ (L l θ)
  ; is-density = λ θ → density θ n }
  where
    density : ∀ θ n → draws n (_) ≈ᴹ ∏ (L l θ) ⊙ draws n (reference l)
    density θ zero    f = N.sym (N.trans (∫-⊙ (∏ (L l θ)) (ret []) f)
      (N.trans (∫-ret [] _) (N.trans (N.*-identityˡ _) (N.sym (∫-ret [] f)))))
    density θ (suc n) f = let ρ = reference l ; g = L l θ in begin
      ∫ (draws (suc n) _) f
        ≈⟨ ∫-draws-suc n _ f ⟩
      ∫ _ (λ x → ∫ (draws n _) (λ xs → f (x ∷ xs)))
        ≈⟨ N.trans (is-density l θ _) (∫-⊙ g ρ _) ⟩
      ∫ ρ (λ x → g x *ᵂ ∫ (draws n _) (λ xs → f (x ∷ xs)))
        ≈⟨ ∫-cong ρ (λ x → N.trans
             (N.*-congˡ (N.trans (density θ n _) (∫-⊙ (∏ g) (draws n ρ) _)))
             (N.trans (N.sym (∫-* (draws n ρ) (g x) _))
               (∫-cong (draws n ρ) (λ xs → N.sym (N.*-assoc _ _ _))))) ⟩
      ∫ ρ (λ x → ∫ (draws n ρ) (λ xs → ∏ g (x ∷ xs) *ᵂ f (x ∷ xs)))
        ≈⟨ ∫-draws-suc n ρ (λ xs → ∏ g xs *ᵂ f xs) ⟨
      ∫ (draws (suc n) ρ) (λ xs → ∏ g xs *ᵂ f xs)
        ≈⟨ ∫-⊙ (∏ g) (draws (suc n) ρ) f ⟨
      ∫ (∏ g ⊙ draws (suc n) ρ) f ∎

-- A model multiplied by a function of the parameters, such as a signal strength
-- or a normalisation.
scaled : (c : Θ → W) {k : Θ → M D} → Likelihood k → Likelihood (λ θ → constantly (c θ) (k θ))
scaled c l = record
  { reference = reference l ; L = λ θ d → c θ *ᵂ L l θ d
  ; is-density = λ θ f → let ρ = reference l ; g = L l θ in begin
      ∫ (constantly (c θ) _) f
        ≈⟨ ∫-⊙ _ _ f ⟩
      ∫ _ (λ d → c θ *ᵂ f d)
        ≈⟨ N.trans (is-density l θ _) (∫-⊙ g ρ _) ⟩
      ∫ ρ (λ d → g d *ᵂ (c θ *ᵂ f d))
        ≈⟨ ∫-cong ρ (λ d → N.trans (x∙yz≈y∙xz _ _ _) (N.sym (N.*-assoc _ _ _))) ⟩
      ∫ ρ (λ d → (c θ *ᵂ g d) *ᵂ f d)
        ≈⟨ ∫-⊙ (λ d → c θ *ᵂ g d) ρ f ⟨
      ∫ ((λ d → c θ *ᵂ g d) ⊙ ρ) f ∎ }

-- Processes that add up, such as signal and background, against one reference.
added : {k k′ : Θ → M D} (l : Likelihood k) (l′ : Likelihood k′)
      → reference l′ ≈ᴹ reference l → Likelihood (λ θ → k θ ⊕ k′ θ)
added l l′ same = record
  { reference = reference l ; L = λ θ d → L l θ d +ᵂ L l′ θ d
  ; is-density = λ θ f → let ρ = reference l ; g = L l θ ; h = L l′ θ in begin
      ∫ (_ ⊕ _) f
        ≈⟨ ∫-⊕ _ _ f ⟩
      ∫ _ f +ᵂ ∫ _ f
        ≈⟨ N.+-cong (N.trans (is-density l θ f) (∫-⊙ g ρ f))
                    (N.trans (is-density l′ θ f) (N.trans (∫-⊙ h _ f) (same _))) ⟩
      ∫ ρ (λ d → g d *ᵂ f d) +ᵂ ∫ ρ (λ d → h d *ᵂ f d)
        ≈⟨ ∫-+ ρ _ _ ⟨
      ∫ ρ (λ d → g d *ᵂ f d +ᵂ h d *ᵂ f d)
        ≈⟨ ∫-cong ρ (λ d → N.distribʳ _ _ _) ⟨
      ∫ ρ (λ d → (g d +ᵂ h d) *ᵂ f d)
        ≈⟨ ∫-⊙ (λ d → g d +ᵂ h d) ρ f ⟨
      ∫ ((λ d → g d +ᵂ h d) ⊙ ρ) f ∎ }

------------------------------------------------------------------------
-- Bins: every model on finitely many values has a likelihood
------------------------------------------------------------------------

Σᵂ ∏ᵂ : ∀ {n} → (Fin n → W) → W
Σᵂ {zero}  f = 0ᵂ
Σᵂ {suc n} f = f zero +ᵂ Σᵂ (λ i → f (suc i))
∏ᵂ {zero}  f = 1ᵂ
∏ᵂ {suc n} f = f zero *ᵂ ∏ᵂ (λ i → f (suc i))

at : ∀ {n} → Fin n → Fin n → W
at zero    zero    = 1ᵂ
at zero    (suc _) = 0ᵂ
at (suc _) zero    = 0ᵂ
at (suc i) (suc j) = at i j

-- One of each.
counting : ∀ n → M (Fin n)
counting zero    = none
counting (suc n) = ret zero ⊕ map suc (counting n)

-- The content of a bin.
bin : ∀ {n} → M (Fin n) → Fin n → W
bin μ i = ∫ μ (at i)

at-sym : ∀ {n} (i j : Fin n) → at i j ≡ at j i
at-sym zero    zero    = refl
at-sym zero    (suc _) = refl
at-sym (suc _) zero    = refl
at-sym (suc i) (suc j) = at-sym i j

Σ-cong : ∀ {n} {f g : Fin n → W} → (∀ i → f i ≈ g i) → Σᵂ f ≈ Σᵂ g
Σ-cong {zero}  p = N.refl
Σ-cong {suc n} p = N.+-cong (p zero) (Σ-cong (λ i → p (suc i)))

Σ-0 : ∀ n → Σᵂ {n} (λ _ → 0ᵂ) ≈ 0ᵂ
Σ-0 zero    = N.refl
Σ-0 (suc n) = N.trans (N.+-identityˡ _) (Σ-0 n)

∫-Σ : ∀ {n} (μ : M X) (f : Fin n → X → W)
    → ∫ μ (λ x → Σᵂ (λ i → f i x)) ≈ Σᵂ (λ i → ∫ μ (f i))
∫-Σ {n = zero}  μ f = ∫-0 μ
∫-Σ {n = suc n} μ f = N.trans (∫-+ μ _ _) (N.+-congˡ (∫-Σ μ (λ i → f (suc i))))

∫-counting : ∀ n f → ∫ (counting n) f ≈ Σᵂ f
∫-counting zero    f = ∫-none f
∫-counting (suc n) f = N.trans (∫-⊕ _ _ f) (N.+-cong (∫-ret zero f)
  (N.trans (∫-map suc (counting n) f) (∫-counting n (λ i → f (suc i)))))

-- A function on the bins is the sum of its values times the indicators.
sum-at : ∀ {n} (f : Fin n → W) j → f j ≈ Σᵂ (λ i → at i j *ᵂ f i)
sum-at {suc n} f zero = N.sym (N.trans
  (N.+-cong (N.*-identityˡ _) (N.trans (Σ-cong {g = λ _ → 0ᵂ} (λ i → N.zeroˡ (f (suc i)))) (Σ-0 n)))
  (N.+-identityʳ _))
sum-at {suc n} f (suc j) = N.sym (N.trans
  (N.+-cong (N.zeroˡ _) (N.sym (sum-at (λ i → f (suc i)) j)))
  (N.+-identityˡ _))

∫-bins : ∀ {n} (μ : M (Fin n)) f → ∫ μ f ≈ Σᵂ (λ i → bin μ i *ᵂ f i)
∫-bins μ f = begin
  ∫ μ f
    ≈⟨ ∫-cong μ (sum-at f) ⟩
  ∫ μ (λ j → Σᵂ (λ i → at i j *ᵂ f i))
    ≈⟨ ∫-Σ μ (λ i j → at i j *ᵂ f i) ⟩
  Σᵂ (λ i → ∫ μ (λ j → at i j *ᵂ f i))
    ≈⟨ Σ-cong (λ i → N.trans (∫-cong μ (λ j → N.*-comm _ _))
         (N.trans (∫-* μ (f i) (at i)) (N.*-comm _ _))) ⟩
  Σᵂ (λ i → bin μ i *ᵂ f i) ∎

binned : ∀ {n} (k : Θ → M (Fin n)) → Likelihood k
binned {n = n} k = record
  { reference = counting n ; L = λ θ → bin (k θ)
  ; is-density = λ θ f → N.trans (∫-bins (k θ) f)
      (N.sym (N.trans (∫-⊙ (bin (k θ)) (counting n) f) (∫-counting n _))) }

-- A measure on one point is its mass: a count with no other variable.
on-point : (k : Θ → M ⊤) → Likelihood k
on-point k = record
  { reference = ret tt ; L = λ θ _ → mass (k θ)
  ; is-density = λ θ f → begin
      ∫ (k θ) f                             ≈⟨ ∫-cong (k θ) (λ _ → N.sym (N.*-identityʳ _)) ⟩
      ∫ (k θ) (λ _ → f tt *ᵂ 1ᵂ)             ≈⟨ ∫-* (k θ) (f tt) (λ _ → 1ᵂ) ⟩
      f tt *ᵂ mass (k θ)                    ≈⟨ N.*-comm _ _ ⟩
      mass (k θ) *ᵂ f tt                    ≈⟨ ∫-ret tt (λ x → mass (k θ) *ᵂ f x) ⟨
      ∫ (ret tt) (λ x → mass (k θ) *ᵂ f x)  ≈⟨ ∫-⊙ (λ _ → mass (k θ)) (ret tt) f ⟨
      ∫ (constantly (mass (k θ)) (ret tt)) f ∎ }

mass-bins : ∀ {n} (μ : M (Fin n)) → mass μ ≈ Σᵂ (bin μ)
mass-bins μ = N.trans (∫-bins μ (λ _ → 1ᵂ)) (Σ-cong {g = bin μ} (λ i → N.*-identityʳ (bin μ i)))

------------------------------------------------------------------------
-- Shapes: a normalised model, and a fixed number of events
------------------------------------------------------------------------

-- `c` normalises the yields `ν`. It is given, since `W` has no division.
Normalises : (Θ → W) → (Θ → M X) → Set ℓ
Normalises c ν = ∀ θ → c θ *ᵂ mass (ν θ) ≈ 1ᵂ

shape : (Θ → W) → (Θ → M X) → Θ → M X
shape c ν θ = constantly (c θ) (ν θ)

shape-prob : ∀ {c} {ν : Θ → M X} → Normalises c ν → ∀ θ → mass (shape c ν θ) ≈ 1ᵂ
shape-prob {c = c} {ν = ν} p θ =
  N.trans (∫-⊙ _ (ν θ) _) (N.trans (∫-* (ν θ) (c θ) _) (p θ))

-- The likelihood of `n` events when only their distribution is predicted.
of-shape : ∀ n (c : Θ → W) {ν : Θ → M X} → Likelihood ν → Likelihood (λ θ → draws n (shape c ν θ))
of-shape n c l = iid n (scaled c l)

-- It does not see the total yield: scaling `ν` by any `s` changes nothing.
shape-blind
  : ∀ n {c c′ s : Θ → W} {ν : Θ → M X} (l : Likelihood ν)
  → Normalises c ν → Normalises c′ (λ θ → constantly (s θ) (ν θ))
  → ∀ θ xs → L (of-shape n c′ (scaled s l)) θ xs ≈ L (of-shape n c l) θ xs
shape-blind n {c} {c′} {s} {ν} l p p′ θ xs =
  ∏-cong (λ x → N.trans (N.sym (N.*-assoc _ _ _)) (N.*-congʳ (N.sym same))) xs
  where
    m = mass (ν θ)

    one : (c′ θ *ᵂ s θ) *ᵂ m ≈ 1ᵂ
    one = N.trans (N.*-assoc _ _ _)
      (N.trans (N.*-congˡ (N.sym (N.trans (∫-⊙ _ (ν θ) _) (∫-* (ν θ) (s θ) _)))) (p′ θ))

    same : c θ ≈ c′ θ *ᵂ s θ
    same = begin
      c θ                        ≈⟨ N.*-identityʳ _ ⟨
      c θ *ᵂ 1ᵂ                   ≈⟨ N.*-congˡ one ⟨
      c θ *ᵂ ((c′ θ *ᵂ s θ) *ᵂ m)  ≈⟨ x∙yz≈y∙xz _ _ _ ⟩
      (c′ θ *ᵂ s θ) *ᵂ (c θ *ᵂ m)  ≈⟨ N.*-congˡ (p θ) ⟩
      (c′ θ *ᵂ s θ) *ᵂ 1ᵂ         ≈⟨ N.*-identityʳ _ ⟩
      c′ θ *ᵂ s θ                 ∎

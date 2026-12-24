{-# OPTIONS --without-K --safe #-}

-- Interpolating between runs (`docs/Model.md`, L1d). We can run at finitely
-- many points only, and need yields at every `θ`:
--
--   runs κ₁ … κₘ ──contents──▶ m histograms ──I──▶ a histogram for each θ
--
-- `I` is any function. Its yields are those of the model `ν` at `θ` if
--
--   Agrees κ I ν θ :  I, of the contents of the runs, gives the true yields at `θ`,
--
-- which holds in three ways:
--
--   * `θ` is a point that was run, and `I` returns what it is given there (`at-points`);
--   * the model is a finite combination of the runs (`finite-rank`);
--   * otherwise it is ASSUMED. That is the hypothesis `Interpolates`.
--
-- For a sum of processes it is enough for each process (`mixture-agrees`).
--
-- Nothing is assumed beyond `Measures`. The likelihood is in `HEP.Stats.Fit`.
module HEP.Stats.Interpolation where

open import Algebra.Bundles using (CommutativeSemiring; Monoid)
import Algebra.Construct.Pointwise as Pointwise
open import Algebra.Morphism.Structures using (module MonoidMorphisms)
open import Data.Fin.Base using (Fin; zero; suc; combine; remQuot)
open import Data.Fin.Properties using (remQuot-combine)
open import Data.List.Base using (List; []; _∷_; foldr)
open import Data.Nat.Base using (ℕ; zero; suc) renaming (_*_ to _*ᴺ_)
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _*_; _-_; NonNegative)
import Data.Rational.Properties as ℚP
open import Data.Rational.Solver using (module +-*-Solver)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
import Relation.Binary.Reasoning.Setoid as SetoidR

open import HEP.Stats.Measures using (Measures)
import HEP.Stats.Likelihood as Likelihoods
open +-*-Solver using (solve; _:=_; _:+_; _:*_; _:-_)

------------------------------------------------------------------------
-- Functions of results, and sums over events
------------------------------------------------------------------------

-- `J` may be applied to each event or to the sum, for every sample, exactly when
-- it is a homomorphism.
module Sums {a b ℓ₁ ℓ₂} (N : Monoid a ℓ₁) (P : Monoid b ℓ₂) where
  private
    module N = Monoid N
    module P = Monoid P

  Additive : (N.Carrier → P.Carrier) → Set _
  Additive = MonoidMorphisms.IsMonoidHomomorphism N.rawMonoid P.rawMonoid

  sumᴺ : {E : Set a} → (E → N.Carrier) → List E → N.Carrier
  sumᴺ φ = foldr (λ e s → φ e N.∙ s) N.ε

  sumᴾ : {E : Set a} → (E → P.Carrier) → List E → P.Carrier
  sumᴾ φ = foldr (λ e s → φ e P.∙ s) P.ε

  Passes : (N.Carrier → P.Carrier) → Set _
  Passes J = ∀ {E : Set a} (φ : E → N.Carrier) es → J (sumᴺ φ es) P.≈ sumᴾ (λ e → J (φ e)) es

  additive⇒passes : ∀ {J} → Additive J → Passes J
  additive⇒passes h φ []       = MonoidMorphisms.IsMonoidHomomorphism.ε-homo h
  additive⇒passes h φ (e ∷ es) =
    P.trans (MonoidMorphisms.IsMonoidHomomorphism.homo h (φ e) (sumᴺ φ es))
            (P.∙-congˡ (additive⇒passes h φ es))

  passes⇒additive : ∀ {J} → (∀ {x y} → x N.≈ y → J x P.≈ J y) → Passes J → Additive J
  passes⇒additive {J} c p = record
    { isMagmaHomomorphism = record
        { isRelHomomorphism = record { cong = c }
        ; homo = λ x y → P.trans (c (N.∙-congˡ (N.sym (N.identityʳ y))))
                   (P.trans (p (λ z → z) (x ∷ y ∷ [])) (P.∙-congˡ (P.identityʳ (J y))))
        }
    ; ε-homo = p (λ z → z) []
    }

------------------------------------------------------------------------
-- Interpolating the results of runs
------------------------------------------------------------------------

module Runs {ℓ} (𝕄 : Measures ℓ) where
  open Measures 𝕄
  open Likelihoods 𝕄
  private module N = CommutativeSemiring numbers

  private variable
    X Y Θ Θ′ : Set
    A : Set ℓ
    m n k : ℕ

  ----------------------------------------------------------------------
  -- Interpolation
  ----------------------------------------------------------------------

  -- From the contents of `m` histograms of `n` bins, contents for each `θ`. It
  -- may use all bins at once, as when a peak is moved.
  record Interpolation (Θ : Set) (m n : ℕ) : Set ℓ where
    field
      apply      : (Fin m → Fin n → W) → Θ → Fin n → W
      apply-cong : ∀ {v w} → (∀ s i → v s i ≈ w s i) → ∀ θ i → apply v θ i ≈ apply w θ i
  open Interpolation

  -- The usual kind: one rule, used in each bin.
  record Rule (Θ : Set) (m : ℕ) : Set ℓ where
    field
      rule      : Θ → (Fin m → W) → W
      rule-cong : ∀ θ {v w} → (∀ s → v s ≈ w s) → rule θ v ≈ rule θ w
  open Rule

  binwise : Rule Θ m → Interpolation Θ m n
  binwise J = record
    { apply      = λ v θ i → rule J θ (λ s → v s i)
    ; apply-cong = λ p θ i → rule-cong J θ (λ s → p s i) }

  -- The linear kind. The coefficients are in `W`, so none is negative: between
  -- two points this is `(1 - α) v₀ + α v₁` for `0 ≤ α ≤ 1`, and not beyond them.
  linear : (Θ → Fin m → W) → Rule Θ m
  linear c = record
    { rule      = λ θ v → Σᵂ (λ s → c θ s *ᵂ v s)
    ; rule-cong = λ θ p → Σ-cong (λ s → N.*-congˡ (p s)) }

  private
    at-0∨1 : ∀ (i j : Fin n) → at i j ≡ 1ᵂ ⊎ at i j ≡ 0ᵂ
    at-0∨1 zero    zero    = inj₁ refl
    at-0∨1 zero    (suc _) = inj₂ refl
    at-0∨1 (suc _) zero    = inj₂ refl
    at-0∨1 (suc i) (suc j) = at-0∨1 i j

  -- Merging bins by `f`.
  merge : (Fin n → Fin k) → (Fin n → W) → Fin k → W
  merge f g j = Σᵂ (λ i → at j (f i) *ᵂ g i)

  bin-map : ∀ (f : Fin n → Fin k) (μ : M (Fin n)) j → bin (map f μ) j ≈ merge f (bin μ) j
  bin-map f μ j = N.trans (∫-map f μ (at j))
    (N.trans (∫-bins μ (λ i → at j (f i))) (Σ-cong (λ i → N.*-comm (bin μ i) (at j (f i)))))

  -- In each bin, a homomorphism from the results of the runs, added run by run.
  Additive : ((Fin m → W) → W) → Set ℓ
  Additive {m} = Sums.Additive (Pointwise.monoid (Fin m) N.+-monoid) N.+-monoid

  -- Merging bins before or after gives the same.
  Merges : ((Fin m → W) → W) → Set ℓ
  Merges {m} J = ∀ {n k} (f : Fin n → Fin k) (v : Fin m → Fin n → W) j
               → J (λ s → merge f (v s) j) ≈ merge f (λ i → J (λ s → v s i)) j

  -- The test for a rule: it does not depend on the binning exactly when it is
  -- additive, and so exactly when it passes through sums over events (`Sums`).
  additive⇒merges : ∀ {J : (Fin m → W) → W} → Additive J → Merges J
  additive⇒merges {m} {J} h f v j =
    N.trans (through (λ i s → at j (f i) *ᵂ v s i))
            (Σ-cong (λ i → scale (at-0∨1 j (f i)) (λ s → v s i)))
    where
      open MonoidMorphisms.IsMonoidHomomorphism h using (⟦⟧-cong; homo; ε-homo)

      -- `J` passes through the sum over the old bins.
      through : ∀ {n} (u : Fin n → Fin m → W) → J (λ s → Σᵂ (λ i → u i s)) ≈ Σᵂ (λ i → J (u i))
      through {zero}  u = ε-homo
      through {suc n} u = N.trans (homo (u zero) _) (N.+-congˡ (through (λ i → u (suc i))))

      -- An indicator is zero or one, so it comes out of `J`.
      scale : ∀ {c} → c ≡ 1ᵂ ⊎ c ≡ 0ᵂ → ∀ u → J (λ s → c *ᵂ u s) ≈ c *ᵂ J u
      scale (inj₁ refl) u = N.trans (⟦⟧-cong (λ s → N.*-identityˡ (u s))) (N.sym (N.*-identityˡ _))
      scale (inj₂ refl) u =
        N.trans (⟦⟧-cong (λ s → N.zeroˡ (u s))) (N.trans ε-homo (N.sym (N.zeroˡ _)))

  merges⇒additive : ∀ {J : (Fin m → W) → W}
                  → (∀ {v w} → (∀ s → v s ≈ w s) → J v ≈ J w) → Merges J → Additive J
  merges⇒additive {m} {J} c p = record
    { isMagmaHomomorphism = record
        { isRelHomomorphism = record { cong = c }
        ; homo = homo }
    -- No bins, merged into one.
    ; ε-homo = p {0} {1} (λ ()) (λ _ ()) zero }
    where
      -- Two bins, merged into one.
      sum₂ : ∀ a b → 1ᵂ *ᵂ a +ᵂ (1ᵂ *ᵂ b +ᵂ 0ᵂ) ≈ a +ᵂ b
      sum₂ a b = N.+-cong (N.*-identityˡ a) (N.trans (N.+-identityʳ _) (N.*-identityˡ b))

      homo : ∀ x y → J (λ s → x s +ᵂ y s) ≈ J x +ᵂ J y
      homo x y =
        N.trans (c (λ s → N.sym (sum₂ (x s) (y s))))
          (N.trans (p {2} {1} (λ _ → zero) v zero) (sum₂ (J x) (J y)))
        where
          v : Fin m → Fin 2 → W
          v s zero    = x s
          v s (suc _) = y s

  -- Linear rules pass it. They also commute with integrals, not just finite sums.
  linear-additive : ∀ (c : Θ → Fin m → W) θ → Additive (rule (linear c) θ)
  linear-additive {m = m} c θ = record
    { isMagmaHomomorphism = record
        { isRelHomomorphism = record { cong = rule-cong (linear c) θ }
        ; homo = λ x y →
            N.trans (Σ-cong (λ s → N.distribˡ (c θ s) (x s) (y s)))
                    (Σ-+ (λ s → c θ s *ᵂ x s) (λ s → c θ s *ᵂ y s)) }
    ; ε-homo = N.trans (Σ-cong {g = λ _ → 0ᵂ} (λ s → N.zeroʳ (c θ s))) (Σ-0 m) }
    where
      -- A sum is an integral against `counting`.
      Σ-+ : ∀ (f g : Fin m → W) → Σᵂ (λ s → f s +ᵂ g s) ≈ Σᵂ f +ᵂ Σᵂ g
      Σ-+ f g = N.trans (N.sym (∫-counting m _))
        (N.trans (∫-+ (counting m) f g) (N.+-cong (∫-counting m f) (∫-counting m g)))

  linear-∫ : ∀ (c : Θ → Fin m → W) θ (μ : M X) (f : Fin m → X → W)
           → ∫ μ (λ x → rule (linear c) θ (λ s → f s x)) ≈ rule (linear c) θ (λ s → ∫ μ (f s))
  linear-∫ c θ μ f = N.trans (∫-Σ μ (λ s x → c θ s *ᵂ f s x))
    (Σ-cong (λ s → ∫-* μ (c θ s) (f s)))

  ----------------------------------------------------------------------
  -- When the yields at `θ` are right
  ----------------------------------------------------------------------

  -- `κ` is what the runs estimate: the same analysis at several points, or
  -- several processes, or both.
  results : (Fin m → M (Fin n)) → Fin m → Fin n → W
  results κ s = bin (κ s)

  -- The measure with given contents, and the model that the runs define.
  template : (Fin n → W) → M (Fin n)
  template {n} g = g ⊙ counting n

  fitted : (Fin m → M (Fin n)) → Interpolation Θ m n → Θ → M (Fin n)
  fitted κ I θ = template (apply I (results κ) θ)

  bin-template : ∀ (g : Fin n → W) i → bin (template g) i ≈ g i
  bin-template {n} g i = begin
    ∫ (g ⊙ counting n) (at i)          ≈⟨ ∫-⊙ g (counting n) (at i) ⟩
    ∫ (counting n) (λ j → g j *ᵂ at i j) ≈⟨ ∫-counting n _ ⟩
    Σᵂ (λ j → g j *ᵂ at i j)           ≈⟨ Σ-cong (λ j → N.trans (N.*-comm _ _)
                                            (N.*-congʳ (N.reflexive (at-sym i j)))) ⟩
    Σᵂ (λ j → at j i *ᵂ g j)           ≈⟨ sum-at g i ⟨
    g i                                ∎
    where open SetoidR N.setoid

  -- On finitely many values, the contents of the bins are the whole measure.
  bins-≈ᴹ : ∀ {μ ν : M (Fin n)} → (∀ i → bin μ i ≈ bin ν i) → μ ≈ᴹ ν
  bins-≈ᴹ {μ = μ} {ν} p f =
    N.trans (∫-bins μ f) (N.trans (Σ-cong (λ i → N.*-congʳ (p i))) (N.sym (∫-bins ν f)))

  -- The one condition: the interpolated yields are those of `ν`, at `θ`.
  Agrees : (Fin m → M (Fin n)) → Interpolation Θ m n → (Θ → M (Fin n)) → Θ → Set ℓ
  Agrees κ I ν θ = ∀ i → apply I (results κ) θ i ≈ bin (ν θ) i

  agrees : ∀ {κ : Fin m → M (Fin n)} {I : Interpolation Θ m n} {ν θ}
         → Agrees κ I ν θ → fitted κ I θ ≈ᴹ ν θ
  agrees {κ = κ} {I} {θ = θ} p =
    bins-≈ᴹ (λ i → N.trans (bin-template (apply I (results κ) θ) i) (p i))

  -- (a) `θ` was run. This is a property of `I` alone.
  AtPoints : Interpolation Θ m n → (Fin m → Θ) → Set ℓ
  AtPoints I point = ∀ v s i → apply I v (point s) i ≈ v s i

  at-points : ∀ {κ} {I : Interpolation Θ m n} {point} {ν}
            → AtPoints I point → (∀ s → κ s ≈ᴹ ν (point s))
            → ∀ s → Agrees κ I ν (point s)
  at-points {κ = κ} p e s i = N.trans (p (results κ) s i) (e s (at i))

  -- Linear interpolation has it if each point selects its own run.
  linear-at-points : ∀ (c : Θ → Fin m → W) point → (∀ s t → c (point s) t ≈ at s t)
                   → AtPoints {n = n} (binwise (linear c)) point
  linear-at-points c point p v s i = N.sym (N.trans (sum-at (λ t → v t i) s)
    (Σ-cong (λ t → N.*-congʳ (N.trans (N.reflexive (at-sym t s)) (N.sym (p s t))))))

  -- (b) The model is a combination of the runs: exact at every `θ`. The runs need
  -- not be points, and any later step or analysis keeps the property.
  FiniteRank : (Θ → Fin m → W) → (Fin m → M X) → (Θ → M X) → Set ℓ
  FiniteRank c κ ν = ∀ θ f → ∫ (ν θ) f ≈ Σᵂ (λ s → c θ s *ᵂ ∫ (κ s) f)

  finite-rank : ∀ {c : Θ → Fin m → W} {κ : Fin m → M (Fin n)} {ν}
              → FiniteRank c κ ν → ∀ θ → Agrees κ (binwise (linear c)) ν θ
  finite-rank p θ i = N.sym (p θ (at i))

  finite-rank-step : ∀ {c : Θ → Fin m → W} {κ : Fin m → M X} {ν} (step : X → M Y)
                   → FiniteRank c κ ν
                   → FiniteRank c (λ s → κ s >>= step) (λ θ → ν θ >>= step)
  finite-rank-step {c = c} {κ} {ν} step p θ f = N.trans (∫->>= (ν θ) step f)
    (N.trans (p θ (λ x → ∫ (step x) f))
             (Σ-cong (λ s → N.*-congˡ (N.sym (∫->>= (κ s) step f)))))

  -- (a) or (c) for each of several processes, and (b) for their sum. Process `p`
  -- has its own runs and its own `I p`, in the parameters `g θ`; `c θ p` is its
  -- strength. All the runs together are one family, process by process.
  together : (Fin k → Fin m → A) → Fin (k *ᴺ m) → A
  together {k} {m} κ s = κ (proj₁ (remQuot {k} m s)) (proj₂ (remQuot {k} m s))

  mixture : (Θ → Fin k → W) → (Θ → Θ′) → (Fin k → Interpolation Θ′ m n)
          → Interpolation Θ (k *ᴺ m) n
  mixture c g I = record
    { apply      = λ v θ i → Σᵂ (λ p → c θ p *ᵂ apply (I p) (λ s → v (combine p s)) (g θ) i)
    ; apply-cong = λ e θ i → Σ-cong (λ p →
        N.*-congˡ (apply-cong (I p) (λ s → e (combine p s)) (g θ) i)) }

  Mixture : (Θ → Fin k → W) → (Θ → Θ′) → (Fin k → Θ′ → M X) → (Θ → M X) → Set ℓ
  Mixture c g μ ν = ∀ θ f → ∫ (ν θ) f ≈ Σᵂ (λ p → c θ p *ᵂ ∫ (μ p (g θ)) f)

  -- At each `θ` it is a finite combination, so it too passes through a step.
  mixture-step : ∀ {c : Θ → Fin k → W} {g : Θ → Θ′} {μ ν} (step : X → M Y)
               → Mixture c g μ ν
               → Mixture c g (λ p α → μ p α >>= step) (λ θ → ν θ >>= step)
  mixture-step {c = c} {g} {μ} {ν} step e θ =
    finite-rank-step {c = λ (_ : ⊤) → c θ} {κ = λ p → μ p (g θ)} {ν = λ _ → ν θ}
      step (λ _ → e θ) tt

  mixture-agrees
    : ∀ {c : Θ → Fin k → W} {g : Θ → Θ′} {I : Fin k → Interpolation Θ′ m n} {κ μ ν}
    → Mixture c g μ ν → ∀ θ → (∀ p → Agrees (κ p) (I p) (μ p) (g θ))
    → Agrees (together κ) (mixture c g I) ν θ
  mixture-agrees {c = c} {g} {I} {κ} e θ a i = N.trans
    (Σ-cong (λ p → N.*-congˡ (N.trans
      (apply-cong (I p) (λ s j → N.reflexive
        (cong (λ q → bin (κ (proj₁ q) (proj₂ q)) j) (remQuot-combine p s))) (g θ) i)
      (a p i))))
    (N.sym (e θ (at i)))

  -- (c) THE ASSUMPTION, for everything else: `I`, given the true yields at the
  -- points, gives them at every `θ`. It is about nature and `I`, not simulation.
  Interpolates : Interpolation Θ m n → (Fin m → Θ) → (Θ → M (Fin n)) → Set ℓ
  Interpolates I point ν = ∀ θ → Agrees (λ s → ν (point s)) I ν θ

  interpolates : ∀ {κ} {I : Interpolation Θ m n} {point} {ν}
               → Interpolates I point ν → (∀ s → κ s ≈ᴹ ν (point s))
               → ∀ θ → Agrees κ I ν θ
  interpolates {I = I} p e θ i = N.trans (apply-cong I (λ s j → e s (at j)) θ i) (p θ i)

  -- Merging the bins of the fitted model is fitting the merged runs, if the rule
  -- is additive. Exponential interpolation is not: there, the binning is a choice.
  fitted-merge : ∀ (J : Rule Θ m) θ → Additive (rule J θ)
               → ∀ (f : Fin n → Fin k) (κ : Fin m → M (Fin n))
               → map f (fitted κ (binwise J) θ) ≈ᴹ fitted (λ s → map f (κ s)) (binwise J) θ
  fitted-merge J θ h f κ = bins-≈ᴹ λ j → begin
    bin (map f (fitted κ (binwise J) θ)) j
      ≈⟨ bin-map f (fitted κ (binwise J) θ) j ⟩
    merge f (bin (fitted κ (binwise J) θ)) j
      ≈⟨ Σ-cong (λ i → N.*-congˡ (bin-template (apply (binwise J) (results κ) θ) i)) ⟩
    merge f (λ i → rule J θ (λ s → bin (κ s) i)) j
      ≈⟨ additive⇒merges h f (results κ) j ⟨
    rule J θ (λ s → merge f (bin (κ s)) j)
      ≈⟨ rule-cong J θ (λ s → bin-map f (κ s) j) ⟨
    rule J θ (λ s → bin (map f (κ s)) j)
      ≈⟨ bin-template (apply (binwise J) (results (λ s → map f (κ s))) θ) j ⟨
    bin (fitted (λ s → map f (κ s)) (binwise J) θ) j ∎
    where open SetoidR N.setoid

  ----------------------------------------------------------------------
  -- Simulation: interpolating estimates
  ----------------------------------------------------------------------

  Σℚ : (Fin m → ℚ) → ℚ
  Σℚ {zero}  f = 0ℚ
  Σℚ {suc m} f = f zero + Σℚ (λ s → f (suc s))

  -- `x s` estimates `v s`. All are functions of one outcome `ω`, so they may be
  -- correlated: nothing here asks for independence. With no run at all there is
  -- nothing to say, hence `suc m`.
  linear-unbiased
    : ∀ (c : Fin (suc m) → ℚ) (nn : ∀ s → NonNegative (c s))
    → ∀ {Q : M X} {x : Fin (suc m) → X → ℚ} {v : Fin (suc m) → W} → (∀ s → Expect Q (x s) (v s))
    → Expect Q (λ ω → Σℚ (λ s → c s * x s ω)) (Σᵂ (λ s → ⌜ c s ⌝ {{nn s}} *ᵂ v s))
  linear-unbiased {m = zero}  c nn h =
    Expect-cong _ (λ _ → sym (ℚP.+-identityʳ _)) (N.sym (N.+-identityʳ _))
      (Expect-* (c zero) {{nn zero}} (h zero))
  linear-unbiased {m = suc m} c nn h =
    Expect-+ (Expect-* (c zero) {{nn zero}} (h zero))
             (linear-unbiased (λ s → c (suc s)) (λ s → nn (suc s)) (λ s → h (suc s)))

  -- Estimates from independent samples are functions of one outcome too.
  first : ∀ {P : M X} {Q : M Y} {f v} → mass Q ≈ 1ᵂ → Expect P f v
        → Expect (P ⊗ Q) (λ ω → f (proj₁ ω)) v
  first {P = P} {Q} {f} q h =
    Expect-map⁻ (P ⊗ Q) proj₁ f (Expect-≈ᴹ (λ g → N.sym (marginal₁ P Q q g)) h)

  second : ∀ {P : M X} {Q : M Y} {f v} → mass P ≈ 1ᵂ → Expect Q f v
         → Expect (P ⊗ Q) (λ ω → f (proj₂ ω)) v
  second {P = P} {Q} {f} p h =
    Expect-map⁻ (P ⊗ Q) proj₂ f (Expect-≈ᴹ (λ g → N.sym (marginal₂ P Q p g)) h)

  private
    Σℚ-minus : ∀ (a b y : Fin m → ℚ)
             → Σℚ (λ s → a s * y s) - Σℚ (λ s → b s * y s) ≡ Σℚ (λ s → (a s - b s) * y s)
    Σℚ-minus {zero}  a b y = refl
    Σℚ-minus {suc m} a b y = trans
      (solve 5 (λ a b y s t → (a :* y :+ s) :- (b :* y :+ t) := (a :- b) :* y :+ (s :- t)) refl
             (a zero) (b zero) (y zero) (Σℚ (λ s → a (suc s) * y (suc s)))
             (Σℚ (λ s → b (suc s) * y (suc s))))
      (cong ((a zero - b zero) * y zero +_)
            (Σℚ-minus (λ s → a (suc s)) (λ s → b (suc s)) (λ s → y (suc s))))

  -- Beyond the points, and for polynomials in couplings, coefficients have both
  -- signs: `c⁺ - c⁻`. As `W` has no subtraction, `w` is the value at `θ` if it
  -- balances the two sums.
  signed-unbiased
    : ∀ (c⁺ c⁻ : Fin (suc m) → ℚ)
        (nn⁺ : ∀ s → NonNegative (c⁺ s)) (nn⁻ : ∀ s → NonNegative (c⁻ s))
    → ∀ {Q : M X} {x : Fin (suc m) → X → ℚ} {v : Fin (suc m) → W} {w} → (∀ s → Expect Q (x s) (v s))
    → Σᵂ (λ s → ⌜ c⁺ s ⌝ {{nn⁺ s}} *ᵂ v s) ≈ Σᵂ (λ s → ⌜ c⁻ s ⌝ {{nn⁻ s}} *ᵂ v s) +ᵂ w
    → Expect Q (λ ω → Σℚ (λ s → (c⁺ s - c⁻ s) * x s ω)) w
  signed-unbiased c⁺ c⁻ nn⁺ nn⁻ {x = x} h balance =
    Expect-cong _ (λ ω → Σℚ-minus c⁺ c⁻ (λ s → x s ω)) N.refl
      (Expect-minus (Expect-cong _ (λ _ → refl) balance (linear-unbiased c⁺ nn⁺ h))
                    (linear-unbiased c⁻ nn⁻ h))

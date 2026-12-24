{-# OPTIONS --without-K --safe #-}

-- What is assumed of measures (`docs/Model.md`, L1a), and what follows about
-- products and independent draws. `HEP.Stats.Finite` is an instance; the other
-- is `qbs` (`HEP.QBS.Instance`). Poisson processes are in `HEP.Stats.Poisson`.
module HEP.Stats.Measures where

open import Algebra.Bundles using (CommutativeSemiring)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _-_; NonNegative)
open import Level using () renaming (suc to lsuc)
open import Relation.Binary.PropositionalEquality using (_≡_)

private variable
  X Y Z : Set

-- Measures. Spaces are plain sets: rows, lists and bins are discrete, and in
-- `qbs` every function out of a discrete space is a morphism.
--
-- There are two integrals. `∫` takes a density, with values in `W` (`[0,∞]` in
-- `qbs`), and always exists. `Expect μ f v` takes a rational function of any sign,
-- as weighted samples need, and says that its integral exists and is `v`.
record Measures ℓ : Set (lsuc ℓ) where
  infixr 7 _⊙_
  infixl 6 _⊕_
  infixl 5 _>>=_
  infixr 6 _⊗_
  infix 4 _≈ᴹ_
  field
    numbers : CommutativeSemiring ℓ ℓ

  open CommutativeSemiring numbers public
    using (_≈_) renaming (Carrier to W; _+_ to _+ᵂ_; _*_ to _*ᵂ_; 0# to 0ᵂ; 1# to 1ᵂ)

  field
    M      : Set → Set ℓ
    ∫      : M X → (X → W) → W
    Expect : M X → (X → ℚ) → W → Set ℓ
    Finite : W → Set ℓ
    ⌜_⌝    : (q : ℚ) → .{{NonNegative q}} → W

    ret    : X → M X
    _>>=_  : M X → (X → M Y) → M Y
    _⊙_    : (X → W) → M X → M X                 -- change of density
    _⊕_    : M X → M X → M X                     -- both processes happen
    none   : M X                                 -- nothing happens

  _≈ᴹ_ : M X → M X → Set ℓ
  μ ≈ᴹ ν = ∀ f → ∫ μ f ≈ ∫ ν f

  field
    ∫-cong : ∀ (μ : M X) {f g} → (∀ x → f x ≈ g x) → ∫ μ f ≈ ∫ μ g
    ∫-ret  : ∀ (x : X) f → ∫ (ret x) f ≈ f x
    ∫->>=  : ∀ (μ : M X) (k : X → M Y) f → ∫ (μ >>= k) f ≈ ∫ μ (λ x → ∫ (k x) f)
    ∫-⊙    : ∀ d (μ : M X) f → ∫ (d ⊙ μ) f ≈ ∫ μ (λ x → d x *ᵂ f x)
    ∫-⊕    : ∀ (μ ν : M X) f → ∫ (μ ⊕ ν) f ≈ ∫ μ f +ᵂ ∫ ν f
    ∫-none : ∀ (f : X → W) → ∫ none f ≈ 0ᵂ
    ∫-*    : ∀ (μ : M X) c f → ∫ μ (λ x → c *ᵂ f x) ≈ c *ᵂ ∫ μ f
    ∫-swap : ∀ (μ : M X) (ν : M Y) (f : X → Y → W)
           → ∫ μ (λ x → ∫ ν (f x)) ≈ ∫ ν (λ y → ∫ μ (λ x → f x y))

    -- Laws of the two integrals: those that are used below.
    ⌜0⌝    : ⌜ 0ℚ ⌝ ≈ 0ᵂ
    ⌜1⌝    : ⌜ 1ℚ ⌝ ≈ 1ᵂ
    Finite-resp : ∀ {v w} → v ≈ w → Finite v → Finite w
    Expect-cong : ∀ (μ : M X) {f g v w} → (∀ x → f x ≡ g x) → v ≈ w
                → Expect μ f v → Expect μ g w
    Expect-unique : ∀ {μ : M X} {f v w} → Expect μ f v → Expect μ f w → v ≈ w
    Expect-+  : ∀ {μ : M X} {f g v w} → Expect μ f v → Expect μ g w
              → Expect μ (λ x → f x + g x) (v +ᵂ w)
    Expect-*  : ∀ {μ : M X} {f v} q .{{_ : NonNegative q}} → Expect μ f v
              → Expect μ (λ x → q * f x) (⌜ q ⌝ *ᵂ v)
    -- Expectations subtract, when the result is not negative.
    Expect-minus : ∀ {μ : M X} {f g u w} → Expect μ f (u +ᵂ w) → Expect μ g u
                 → Expect μ (λ x → f x - g x) w
    -- For a function that is nowhere negative, the two integrals agree.
    Expect-∫  : ∀ (μ : M X) (f : X → ℚ) (nn : ∀ x → NonNegative (f x))
              → Finite (∫ μ (λ x → ⌜ f x ⌝ {{nn x}}))
              → Expect μ f (∫ μ (λ x → ⌜ f x ⌝ {{nn x}}))

  mass : M X → W
  mass μ = ∫ μ (λ _ → 1ᵂ)

  map : (X → Y) → M X → M Y
  map h μ = μ >>= λ x → ret (h x)

  field
    Expect-≈ᴹ   : ∀ {μ ν : M X} {f v} → μ ≈ᴹ ν → Expect μ f v → Expect ν f v
    Expect-map  : ∀ (μ : M X) (h : X → Y) f {v}
                → Expect μ (λ x → f (h x)) v → Expect (map h μ) f v
    Expect-map⁻ : ∀ (μ : M X) (h : X → Y) f {v}
                → Expect (map h μ) f v → Expect μ (λ x → f (h x)) v

  _⊗_ : M X → M Y → M (X × Y)
  μ ⊗ ν = μ >>= λ x → ν >>= λ y → ret (x , y)

  constantly : W → M X → M X
  constantly c μ = (λ _ → c) ⊙ μ

  -- An event gives at most one `y`.
  maybe-ret : Maybe Y → M Y
  maybe-ret (just y) = ret y
  maybe-ret nothing  = none

  -- `n` independent draws.
  draws : ℕ → M X → M (List X)
  draws zero    P = ret []
  draws (suc n) P = P >>= λ x → draws n P >>= λ xs → ret (x ∷ xs)

  ∏ : (X → W) → List X → W
  ∏ g []       = 1ᵂ
  ∏ g (x ∷ xs) = g x *ᵂ ∏ g xs

  ------------------------------------------------------------------------
  -- Images, products and draws
  ------------------------------------------------------------------------

  private module N = CommutativeSemiring numbers

  ∫-map : ∀ (h : X → Y) (μ : M X) f → ∫ (map h μ) f ≈ ∫ μ (λ x → f (h x))
  ∫-map h μ f = N.trans (∫->>= μ _ f) (∫-cong μ (λ x → ∫-ret (h x) f))

  ∫-⊗ : ∀ (μ : M X) (ρ : M Y) f → ∫ (μ ⊗ ρ) f ≈ ∫ μ (λ x → ∫ ρ (λ y → f (x , y)))
  ∫-⊗ μ ρ f = N.trans (∫->>= μ _ f) (∫-cong μ (λ x →
    N.trans (∫->>= ρ _ f) (∫-cong ρ (λ y → ∫-ret (x , y) f))))

  -- A constant, under a probability measure.
  ∫-prob : ∀ (μ : M X) → mass μ ≈ 1ᵂ → ∀ c → ∫ μ (λ _ → c) ≈ c
  ∫-prob μ p c = N.trans (∫-cong μ (λ _ → N.sym (N.*-identityʳ c)))
    (N.trans (∫-* μ c _) (N.trans (N.*-congˡ p) (N.*-identityʳ c)))

  -- Each factor of a product with a probability measure is a marginal.
  marginal₁ : ∀ (μ : M X) (ρ : M Y) → mass ρ ≈ 1ᵂ → map proj₁ (μ ⊗ ρ) ≈ᴹ μ
  marginal₁ μ ρ p f = N.trans (∫-map proj₁ (μ ⊗ ρ) f)
    (N.trans (∫-⊗ μ ρ _) (∫-cong μ (λ x → ∫-prob ρ p (f x))))

  marginal₂ : ∀ (μ : M X) (ρ : M Y) → mass μ ≈ 1ᵂ → map proj₂ (μ ⊗ ρ) ≈ᴹ ρ
  marginal₂ μ ρ p f = N.trans (∫-map proj₂ (μ ⊗ ρ) f)
    (N.trans (∫-⊗ μ ρ _) (∫-prob μ p (∫ ρ f)))

  -- The integral is additive in its integrand: swap with a measure on two points.
  ∫-+ : ∀ (μ : M X) f g → ∫ μ (λ x → f x +ᵂ g x) ≈ ∫ μ f +ᵂ ∫ μ g
  ∫-+ μ f g = N.trans (∫-cong μ (λ x → N.sym (both (λ b → if b then f x else g x))))
    (N.trans (∫-swap μ two (λ x b → if b then f x else g x)) (both _))
    where
      two : M Bool
      two = ret true ⊕ ret false

      both : ∀ h → ∫ two h ≈ h true +ᵂ h false
      both h = N.trans (∫-⊕ _ _ h) (N.+-cong (∫-ret true h) (∫-ret false h))

  ∫-0 : ∀ (μ : M X) → ∫ μ (λ _ → 0ᵂ) ≈ 0ᵂ
  ∫-0 μ = N.trans (∫-cong μ (λ _ → N.sym (N.zeroˡ 0ᵂ))) (N.trans (∫-* μ 0ᵂ _) (N.zeroˡ _))

  ∏-cong : ∀ {f g : X → W} → (∀ x → f x ≈ g x) → ∀ xs → ∏ f xs ≈ ∏ g xs
  ∏-cong p []       = N.refl
  ∏-cong p (x ∷ xs) = N.*-cong (p x) (∏-cong p xs)

  -- The first of the draws, then the others.
  ∫-draws-suc : ∀ n (P : M X) f
              → ∫ (draws (suc n) P) f ≈ ∫ P (λ x → ∫ (draws n P) (λ xs → f (x ∷ xs)))
  ∫-draws-suc n P f = N.trans (∫->>= P _ f) (∫-cong P (λ x →
    N.trans (∫->>= (draws n P) _ f) (∫-cong (draws n P) (λ xs → ∫-ret (x ∷ xs) f))))

  -- One more draw is an independent pair.
  draws-suc : ∀ n (P : M X)
            → map (λ (x , xs) → x ∷ xs) (P ⊗ draws n P) ≈ᴹ draws (suc n) P
  draws-suc n P f = N.trans (∫-map _ (P ⊗ draws n P) f)
    (N.trans (∫-⊗ P (draws n P) _) (N.sym (∫-draws-suc n P f)))

  mass-draws : ∀ n (P : M X) → mass P ≈ 1ᵂ → mass (draws n P) ≈ 1ᵂ
  mass-draws zero    P p = ∫-ret [] _
  mass-draws (suc n) P p =
    N.trans (N.sym (draws-suc n P _))
      (N.trans (∫-map _ (P ⊗ draws n P) _)
        (N.trans (∫-⊗ P (draws n P) _)
          (N.trans (∫-cong P (λ _ → mass-draws n P p)) p)))

{-# OPTIONS --without-K --safe #-}

-- `Expect` of `HEP.Stats.Measures` and its laws, from an integral of densities, finite values and the cuts of
-- rationals. It is stated for abstract ones, so that nothing of `qbs` is unfolded here.
--
-- `Expect μ f v` says that the positive and negative parts of `f` have finite integrals, that `v` is finite,
-- and that `∫ f⁺ ≈ ∫ f⁻ + v`. This is the Jordan decomposition written without subtraction, and needs nothing
-- of `μ`.
module HEP.QBS.Instance.Expect where

open import Algebra.Bundles using (CommutativeSemiring)
import Algebra.Properties.Group as GroupProperties
open import Data.Rational.Base as ℚ using (ℚ; NonNegative)
import Data.Rational.Properties as ℚP
open import Level using () renaming (suc to lsuc)
open import Relation.Binary.PropositionalEquality.Core using (_≡_) renaming (cong to ≡-cong; sym to ≡-sym)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

open GroupProperties ℚP.+-0-group using () renaming (⁻¹-involutive to neg-involutive)

private variable
  X Y : Set

module Laws
  {ℓ} (R : CommutativeSemiring ℓ ℓ)
  (open CommutativeSemiring R renaming (Carrier to W))
  -- finite values
  (Finite : W → Set ℓ)
  (Finite-resp : ∀ {a b} → a ≈ b → Finite a → Finite b)
  (Finite-0 : Finite 0#)
  (Finite-+ : ∀ {a b} → Finite a → Finite b → Finite (a + b))
  (Finite-* : ∀ {a b} → Finite a → Finite b → Finite (a * b))
  (cancel : ∀ {a x y} → Finite a → a + x ≈ a + y → x ≈ y)
  (Finite-summandʳ : ∀ {a b} → Finite (a + b) → Finite b)
  -- measures
  (M : Set → Set ℓ)
  (∫ : ∀ {X : Set} → M X → (X → W) → W)
  (ret : ∀ {X : Set} → X → M X)
  (_>>=_ : ∀ {X Y : Set} → M X → (X → M Y) → M Y)
  (∫-cong : ∀ {X : Set} (μ : M X) {f g} → (∀ x → f x ≈ g x) → ∫ μ f ≈ ∫ μ g)
  (∫-ret : ∀ {X : Set} (x : X) f → ∫ (ret x) f ≈ f x)
  (∫->>= : ∀ {X Y : Set} (μ : M X) (k : X → M Y) f → ∫ (μ >>= k) f ≈ ∫ μ (λ x → ∫ (k x) f))
  (∫-+ : ∀ {X : Set} (μ : M X) f g → ∫ μ (λ x → f x + g x) ≈ ∫ μ f + ∫ μ g)
  (∫-* : ∀ {X : Set} (μ : M X) c f → ∫ μ (λ x → c * f x) ≈ c * ∫ μ f)
  (∫-zero : ∀ {X : Set} (μ : M X) → ∫ μ (λ _ → 0#) ≈ 0#)
  -- cuts of rationals
  (cut : ℚ → W)
  (cut-cong : ∀ {p q} → p ≡ q → cut p ≈ cut q)
  (cut-fin : ∀ q → Finite (cut q))
  (cut-* : ∀ q p → .{{NonNegative q}} → cut (q ℚ.* p) ≈ cut q * cut p)
  (cut-nonpos : ∀ q → .{{NonNegative q}} → cut (ℚ.- q) ≈ 0#)
  (cut-sum : ∀ p q → cut (p ℚ.+ q) + (cut (ℚ.- p) + cut (ℚ.- q)) ≈ (cut p + cut q) + cut (ℚ.- (p ℚ.+ q)))
  -- finiteness of the integrals of the parts of a sum
  (fin-sum : ∀ {X : Set} (μ : M X) (f g : X → ℚ) → Finite (∫ μ (λ x → cut (f x))) → Finite (∫ μ (λ x → cut (g x)))
           → Finite (∫ μ (λ x → cut (f x ℚ.+ g x))))
  (fin-sum⁻ : ∀ {X : Set} (μ : M X) (f g : X → ℚ)
            → Finite (∫ μ (λ x → cut (ℚ.- f x))) → Finite (∫ μ (λ x → cut (ℚ.- g x)))
            → Finite (∫ μ (λ x → cut (ℚ.- (f x ℚ.+ g x)))))
  where
  open SetoidReasoning setoid
  open import Algebra.Solver.Ring.NaturalCoefficients.Default R using (solve; _:+_; _:=_)

  ∫⁺ ∫⁻ : M X → (X → ℚ) → W
  ∫⁺ μ f = ∫ μ (λ x → cut (f x))
  ∫⁻ μ f = ∫ μ (λ x → cut (ℚ.- f x))

  record Expect {X : Set} (μ : M X) (f : X → ℚ) (v : W) : Set ℓ where
    constructor expect
    field
      fin⁺  : Finite (∫⁺ μ f)
      fin⁻  : Finite (∫⁻ μ f)
      fin   : Finite v
      parts : ∫⁺ μ f ≈ ∫⁻ μ f + v

  open Expect

  Expect-cong : ∀ (μ : M X) {f g v w} → (∀ x → f x ≡ g x) → v ≈ w → Expect μ f v → Expect μ g w
  Expect-cong μ {f} {g} {v} {w} e v≈w h = expect
    (Finite-resp p (fin⁺ h)) (Finite-resp n (fin⁻ h)) (Finite-resp v≈w (fin h))
    (trans (sym p) (trans (parts h) (+-cong n v≈w)))
    where
      p : ∫⁺ μ f ≈ ∫⁺ μ g
      p = ∫-cong μ (λ x → cut-cong (e x))

      n : ∫⁻ μ f ≈ ∫⁻ μ g
      n = ∫-cong μ (λ x → cut-cong (≡-cong ℚ.-_ (e x)))

  Expect-unique : ∀ {μ : M X} {f v w} → Expect μ f v → Expect μ f w → v ≈ w
  Expect-unique h k = cancel (fin⁻ h) (trans (sym (parts h)) (parts k))

  private
    -- The parts of a sum, before anything is known to be finite.
    parts-sum : ∀ (μ : M X) (f g : X → ℚ) → let s = λ x → f x ℚ.+ g x in
                ∫⁺ μ s + (∫⁻ μ f + ∫⁻ μ g) ≈ (∫⁺ μ f + ∫⁺ μ g) + ∫⁻ μ s
    parts-sum {X} μ f g = begin
        ∫⁺ μ s + (∫⁻ μ f + ∫⁻ μ g)
          ≈⟨ +-cong refl (∫-+ μ _ _) ⟨
        ∫⁺ μ s + ∫ μ (λ x → cut (ℚ.- f x) + cut (ℚ.- g x))
          ≈⟨ ∫-+ μ _ _ ⟨
        ∫ μ (λ x → cut (s x) + (cut (ℚ.- f x) + cut (ℚ.- g x)))
          ≈⟨ ∫-cong μ (λ x → cut-sum (f x) (g x)) ⟩
        ∫ μ (λ x → (cut (f x) + cut (g x)) + cut (ℚ.- s x))
          ≈⟨ ∫-+ μ _ _ ⟩
        ∫ μ (λ x → cut (f x) + cut (g x)) + ∫⁻ μ s
          ≈⟨ +-cong (∫-+ μ _ _) refl ⟩
        (∫⁺ μ f + ∫⁺ μ g) + ∫⁻ μ s ∎
      where
        s : X → ℚ
        s x = f x ℚ.+ g x

  Expect-+ : ∀ {μ : M X} {f g v w} → Expect μ f v → Expect μ g w
           → Expect μ (λ x → f x ℚ.+ g x) (v + w)
  Expect-+ {X} {μ} {f} {g} {v} {w} h k =
    expect (fin-sum μ f g (fin⁺ h) (fin⁺ k)) (fin-sum⁻ μ f g (fin⁻ h) (fin⁻ k)) (Finite-+ (fin h) (fin k)) eq
    where
      s : X → ℚ
      s x = f x ℚ.+ g x

      eq : ∫⁺ μ s ≈ ∫⁻ μ s + (v + w)
      eq = cancel (Finite-+ (fin⁻ h) (fin⁻ k)) (begin
        (∫⁻ μ f + ∫⁻ μ g) + ∫⁺ μ s
          ≈⟨ +-comm _ _ ⟩
        ∫⁺ μ s + (∫⁻ μ f + ∫⁻ μ g)
          ≈⟨ parts-sum μ f g ⟩
        (∫⁺ μ f + ∫⁺ μ g) + ∫⁻ μ s
          ≈⟨ +-cong (+-cong (parts h) (parts k)) refl ⟩
        ((∫⁻ μ f + v) + (∫⁻ μ g + w)) + ∫⁻ μ s
          ≈⟨ solve 5 (λ a v b w c → ((a :+ v) :+ (b :+ w)) :+ c := (a :+ b) :+ (c :+ (v :+ w))) refl
                   (∫⁻ μ f) v (∫⁻ μ g) w (∫⁻ μ s) ⟩
        (∫⁻ μ f + ∫⁻ μ g) + (∫⁻ μ s + (v + w)) ∎)

  -- `f - g` is `f + (-g)`, and the parts of `-g` are those of `g`, swapped.
  Expect-minus : ∀ {μ : M X} {f g u w} → Expect μ f (u + w) → Expect μ g u
               → Expect μ (λ x → f x ℚ.- g x) w
  Expect-minus {X} {μ} {f} {g} {u} {w} h k =
    expect (fin-sum μ f g′ (fin⁺ h) (fin⁻ k)) (fin-sum⁻ μ f g′ (fin⁻ h) (Finite-resp (sym swapped) (fin⁺ k)))
           (Finite-summandʳ (fin h)) eq
    where
      g′ s : X → ℚ
      g′ x = ℚ.- g x
      s x  = f x ℚ.+ g′ x

      swapped : ∫⁻ μ g′ ≈ ∫⁺ μ g
      swapped = ∫-cong μ (λ x → cut-cong (neg-involutive (g x)))

      a = (∫⁻ μ f + ∫⁻ μ g) + u

      eq : ∫⁺ μ s ≈ ∫⁻ μ s + w
      eq = cancel (Finite-+ (Finite-+ (fin⁻ h) (fin⁻ k)) (fin k)) (begin
        a + ∫⁺ μ s
          ≈⟨ solve 4 (λ b c u p → ((b :+ c) :+ u) :+ p := p :+ (b :+ (c :+ u))) refl
                   (∫⁻ μ f) (∫⁻ μ g) u (∫⁺ μ s) ⟩
        ∫⁺ μ s + (∫⁻ μ f + (∫⁻ μ g + u))
          ≈⟨ +-cong refl (+-cong refl (trans (sym (parts k)) (sym swapped))) ⟩
        ∫⁺ μ s + (∫⁻ μ f + ∫⁻ μ g′)
          ≈⟨ parts-sum μ f g′ ⟩
        (∫⁺ μ f + ∫⁻ μ g) + ∫⁻ μ s
          ≈⟨ +-cong (+-cong (parts h) refl) refl ⟩
        ((∫⁻ μ f + (u + w)) + ∫⁻ μ g) + ∫⁻ μ s
          ≈⟨ solve 5 (λ b u w c n → ((b :+ (u :+ w)) :+ c) :+ n := ((b :+ c) :+ u) :+ (n :+ w)) refl
                   (∫⁻ μ f) u w (∫⁻ μ g) (∫⁻ μ s) ⟩
        a + (∫⁻ μ s + w) ∎)

  Expect-* : ∀ {μ : M X} {f v} q .{{_ : NonNegative q}} → Expect μ f v
           → Expect μ (λ x → q ℚ.* f x) (cut q * v)
  Expect-* {X} {μ} {f} {v} q h = expect
    (Finite-resp (sym p) (Finite-* (cut-fin q) (fin⁺ h))) (Finite-resp (sym n) (Finite-* (cut-fin q) (fin⁻ h)))
    (Finite-* (cut-fin q) (fin h))
    (begin
      ∫⁺ μ (λ x → q ℚ.* f x)                     ≈⟨ p ⟩
      cut q * ∫⁺ μ f                             ≈⟨ *-cong refl (parts h) ⟩
      cut q * (∫⁻ μ f + v)                       ≈⟨ distribˡ _ _ _ ⟩
      cut q * ∫⁻ μ f + cut q * v                 ≈⟨ +-cong n refl ⟨
      ∫⁻ μ (λ x → q ℚ.* f x) + cut q * v ∎)
    where
      p : ∫⁺ μ (λ x → q ℚ.* f x) ≈ cut q * ∫⁺ μ f
      p = trans (∫-cong μ (λ x → cut-* q (f x))) (∫-* μ (cut q) _)

      n : ∫⁻ μ (λ x → q ℚ.* f x) ≈ cut q * ∫⁻ μ f
      n = trans (∫-cong μ (λ x → trans (cut-cong (ℚP.neg-distribʳ-* q (f x))) (cut-* q (ℚ.- f x))))
                (∫-* μ (cut q) _)

  Expect-∫ : ∀ (μ : M X) (f : X → ℚ) (nn : ∀ x → NonNegative (f x))
           → Finite (∫ μ (λ x → cut (f x))) → Expect μ f (∫ μ (λ x → cut (f x)))
  Expect-∫ μ f nn h = expect h (Finite-resp (sym z) Finite-0) h
    (trans (sym (+-identityˡ _)) (+-cong (sym z) refl))
    where
      z : ∫⁻ μ f ≈ 0#
      z = trans (∫-cong μ (λ x → cut-nonpos (f x) {{nn x}})) (∫-zero μ)

  Expect-≈ᴹ : ∀ {μ ν : M X} {f v} → (∀ g → ∫ μ g ≈ ∫ ν g) → Expect μ f v → Expect ν f v
  Expect-≈ᴹ e h = expect (Finite-resp (e _) (fin⁺ h)) (Finite-resp (e _) (fin⁻ h)) (fin h)
    (trans (sym (e _)) (trans (parts h) (+-cong (e _) refl)))

  private
    ∫-image : ∀ (μ : M X) (h : X → Y) g → ∫ (μ >>= λ x → ret (h x)) g ≈ ∫ μ (λ x → g (h x))
    ∫-image μ h g = trans (∫->>= μ _ g) (∫-cong μ (λ x → ∫-ret (h x) g))

  Expect-map : ∀ (μ : M X) (h : X → Y) f {v}
             → Expect μ (λ x → f (h x)) v → Expect (μ >>= λ x → ret (h x)) f v
  Expect-map μ h f e = expect
    (Finite-resp (sym (∫-image μ h _)) (fin⁺ e)) (Finite-resp (sym (∫-image μ h _)) (fin⁻ e)) (fin e)
    (trans (∫-image μ h _) (trans (parts e) (+-cong (sym (∫-image μ h _)) refl)))

  Expect-map⁻ : ∀ (μ : M X) (h : X → Y) f {v}
              → Expect (μ >>= λ x → ret (h x)) f v → Expect μ (λ x → f (h x)) v
  Expect-map⁻ μ h f e = expect
    (Finite-resp (∫-image μ h _) (fin⁺ e)) (Finite-resp (∫-image μ h _) (fin⁻ e)) (fin e)
    (trans (sym (∫-image μ h _)) (trans (parts e) (+-cong (∫-image μ h _) refl)))

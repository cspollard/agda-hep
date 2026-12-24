{-# OPTIONS --without-K --safe #-}

-- Finite measures with rational weights, `M X` of `HEP.Category.Bag` read through
-- its integrals: an instance of `HEP.Stats.Measures`, so what is assumed there is
-- not empty. It has no `exp`, so no Poisson processes.
module HEP.Stats.Finite where

open import Algebra.Bundles using (CommutativeRing)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; -_)
import Data.Rational.Properties as ℚP
open import Data.Rational.Solver using (module +-*-Solver)
open import Data.Unit.Base using (⊤; tt)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

open import HEP.Category.Bag using (M; ret; scale; _>>=_)
open import HEP.Stats.Measures using (Measures)
open +-*-Solver using (solve; _:=_; _:+_; _:*_; :-_; con)

private variable
  X Y : Set

------------------------------------------------------------------------
-- Integrals
------------------------------------------------------------------------

∫ : M X → (X → ℚ) → ℚ
∫ []            f = 0ℚ
∫ ((w , x) ∷ m) f = w * f x + ∫ m f

mass : M X → ℚ
mass m = ∫ m (λ _ → 1ℚ)

∫-cong : ∀ (m : M X) {f g : X → ℚ} → (∀ x → f x ≡ g x) → ∫ m f ≡ ∫ m g
∫-cong []            p = refl
∫-cong ((w , x) ∷ m) p = cong₂ _+_ (cong (w *_) (p x)) (∫-cong m p)

∫-+ : ∀ (m : M X) (f g : X → ℚ) → ∫ m (λ x → f x + g x) ≡ ∫ m f + ∫ m g
∫-+ []            f g = refl
∫-+ ((w , x) ∷ m) f g =
  trans (cong (w * (f x + g x) +_) (∫-+ m f g))
        (solve 5 (λ w a b s t → w :* (a :+ b) :+ (s :+ t) := (w :* a :+ s) :+ (w :* b :+ t))
               refl w (f x) (g x) (∫ m f) (∫ m g))

∫-* : ∀ (m : M X) c (f : X → ℚ) → ∫ m (λ x → c * f x) ≡ c * ∫ m f
∫-* []            c f = sym (ℚP.*-zeroʳ c)
∫-* ((w , x) ∷ m) c f =
  trans (cong (w * (c * f x) +_) (∫-* m c f))
        (solve 4 (λ w c a s → w :* (c :* a) :+ c :* s := c :* (w :* a :+ s)) refl w c (f x) (∫ m f))

∫-const : ∀ (m : M X) c → ∫ m (λ _ → c) ≡ c * mass m
∫-const m c = trans (∫-cong m (λ _ → sym (ℚP.*-identityʳ c))) (∫-* m c (λ _ → 1ℚ))

∫-++ : ∀ (m n : M X) f → ∫ (m ++ n) f ≡ ∫ m f + ∫ n f
∫-++ []            n f = sym (ℚP.+-identityˡ _)
∫-++ ((w , x) ∷ m) n f = trans (cong (w * f x +_) (∫-++ m n f)) (sym (ℚP.+-assoc (w * f x) _ _))

∫-scale : ∀ w (m : M X) f → ∫ (scale w m) f ≡ w * ∫ m f
∫-scale w []            f = sym (ℚP.*-zeroʳ w)
∫-scale w ((v , x) ∷ m) f =
  trans (cong (w * v * f x +_) (∫-scale w m f))
        (solve 4 (λ w v a s → w :* v :* a :+ w :* s := w :* (v :* a :+ s)) refl w v (f x) (∫ m f))

∫-ret : ∀ (x : X) f → ∫ (ret x) f ≡ f x
∫-ret x f = solve 1 (λ a → con 1ℚ :* a :+ con 0ℚ := a) refl (f x)

------------------------------------------------------------------------
-- Steps and densities
------------------------------------------------------------------------

pull : (X → M Y) → (Y → ℚ) → X → ℚ
pull k f x = ∫ (k x) f

push-pull : ∀ (μ : M X) (k : X → M Y) f → ∫ (μ >>= k) f ≡ ∫ μ (pull k f)
push-pull []            k f = refl
push-pull ((w , x) ∷ μ) k f =
  trans (∫-++ (scale w (k x)) (μ >>= k) f)
        (cong₂ _+_ (∫-scale w (k x) f) (push-pull μ k f))

weigh : (X → ℚ) → X → M X
weigh d x = (d x , x) ∷ []

infixr 7 _⊙_
_⊙_ : (X → ℚ) → M X → M X
d ⊙ μ = μ >>= weigh d

∫-⊙ : ∀ d (μ : M X) f → ∫ (d ⊙ μ) f ≡ ∫ μ (λ x → d x * f x)
∫-⊙ d μ f = trans (push-pull μ (weigh d) f) (∫-cong μ (λ x → ℚP.+-identityʳ _))

------------------------------------------------------------------------
-- The instance
------------------------------------------------------------------------

finite : Measures 0ℓ
finite = record
  { numbers = CommutativeRing.commutativeSemiring ℚP.+-*-commutativeRing
  ; M       = M
  ; ∫       = ∫
  ; Expect  = λ μ f v → ∫ μ f ≡ v
  ; Finite  = λ _ → ⊤
  ; ⌜_⌝     = λ q → q
  ; ret     = ret
  ; _>>=_   = _>>=_
  ; _⊙_     = _⊙_
  ; _⊕_     = _++_
  ; none    = []
  ; ∫-cong  = ∫-cong
  ; ∫-ret   = ∫-ret
  ; ∫->>=   = push-pull
  ; ∫-⊙     = ∫-⊙
  ; ∫-⊕     = ∫-++
  ; ∫-none  = λ _ → refl
  ; ∫-*     = ∫-*
  ; ∫-swap  = swap
  ; ⌜0⌝     = refl
  ; ⌜1⌝     = refl
  ; Finite-resp   = λ _ _ → tt
  ; Expect-cong   = λ μ f≡g v≡w h → trans (sym (∫-cong μ f≡g)) (trans h v≡w)
  ; Expect-unique = λ h k → trans (sym h) k
  ; Expect-+      = λ {_} {μ} {f} {g} h k → trans (∫-+ μ f g) (cong₂ _+_ h k)
  ; Expect-*      = λ {_} {μ} {f} q h → trans (∫-* μ q f) (cong (q *_) h)
  ; Expect-minus  = λ {_} {μ} {f} {g} {u} {w} p q →
      trans (∫-+ μ f (λ x → - g x))
        (trans (cong₂ _+_ p (trans (∫-cong μ (λ x → solve 1 (λ a → :- a := (:- con 1ℚ) :* a) refl (g x)))
                              (trans (∫-* μ (- 1ℚ) g) (cong (- 1ℚ *_) q))))
               (solve 2 (λ u w → (u :+ w) :+ (:- con 1ℚ) :* u := w) refl u w))
  ; Expect-∫      = λ μ f _ _ → refl
  ; Expect-≈ᴹ     = λ {_} {_} {_} {f} μ≈ν h → trans (sym (μ≈ν f)) h
  ; Expect-map    = λ μ h f p → trans (∫-map h μ f) p
  ; Expect-map⁻   = λ μ h f p → trans (sym (∫-map h μ f)) p
  }
  where
    ∫-map : ∀ {X Y : Set} (h : X → Y) (μ : M X) f
          → ∫ (μ >>= λ x → ret (h x)) f ≡ ∫ μ (λ x → f (h x))
    ∫-map h μ f = trans (push-pull μ (λ x → ret (h x)) f)
      (∫-cong μ (λ x → ∫-ret (h x) f))

    swap : ∀ {X Y : Set} (μ : M X) (ν : M Y) (f : X → Y → ℚ)
         → ∫ μ (λ x → ∫ ν (f x)) ≡ ∫ ν (λ y → ∫ μ (λ x → f x y))
    swap []            ν f = sym (trans (∫-const ν 0ℚ) (ℚP.*-zeroˡ (mass ν)))
    swap ((w , x) ∷ μ) ν f =
      trans (cong₂ _+_ (sym (∫-* ν w (f x))) (swap μ ν f))
            (sym (∫-+ ν (λ y → w * f x y) (λ y → ∫ μ (λ x′ → f x′ y))))

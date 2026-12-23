{-# OPTIONS --without-K --safe #-}

-- The statistical model of `docs/Model.md`, on finite measures with rational
-- weights: `M X` of `HEP.Category.Bag`, read through its integrals. These are
-- proofs, except where a value is computed by `refl`. They are the finite case
-- of the plan and not yet part of the library.
module ModelTests where

open import Data.Bool.Base using (Bool; true; false; not; if_then_else_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_; _++_; filterᵇ)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; -_; _-_; ½)
import Data.Rational.Properties as ℚP
open import Data.Rational.Solver using (module +-*-Solver)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)

open import Algebra.Bundles using (Monoid)
open import Level using (0ℓ)

open import HEP.Category.Bag using (M; ret; scale; _>>=_)
open +-*-Solver using (solve; _:=_; _:+_; _:*_; :-_; con)

private variable
  X Y E : Set

------------------------------------------------------------------------
-- Integrals
------------------------------------------------------------------------

∫ : M X → (X → ℚ) → ℚ
∫ []            f = 0ℚ
∫ ((w , x) ∷ m) f = w * f x + ∫ m f

-- Equality of measures: the same integrals. Coarser than equality of bags.
infix 4 _≈_
_≈_ : M X → M X → Set
m ≈ n = ∀ f → ∫ m f ≡ ∫ n f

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

-- A constant comes out of an integral over a probability measure.
∫-shift : ∀ (m : M X) → mass m ≡ 1ℚ → ∀ c f → ∫ m (λ x → c + f x) ≡ c + ∫ m f
∫-shift m p c f =
  trans (∫-+ m (λ _ → c) f)
        (cong (_+ ∫ m f) (trans (∫-const m c) (trans (cong (c *_) p) (ℚP.*-identityʳ c))))

∫-scale : ∀ w (m : M X) f → ∫ (scale w m) f ≡ w * ∫ m f
∫-scale w []            f = sym (ℚP.*-zeroʳ w)
∫-scale w ((v , x) ∷ m) f =
  trans (cong (w * v * f x +_) (∫-scale w m f))
        (solve 4 (λ w v a s → w :* v :* a :+ w :* s := w :* (v :* a :+ s)) refl w v (f x) (∫ m f))

------------------------------------------------------------------------
-- 1. Steps: push the measure forward, or pull the integrand back
------------------------------------------------------------------------

pull : (X → M Y) → (Y → ℚ) → X → ℚ
pull k f x = ∫ (k x) f

push-pull : ∀ (μ : M X) (k : X → M Y) f → ∫ (μ >>= k) f ≡ ∫ μ (pull k f)
push-pull []            k f = refl
push-pull ((w , x) ∷ μ) k f =
  trans (∫-++ (scale w (k x)) (μ >>= k) f)
        (cong₂ _+_ (∫-scale w (k x) f) (push-pull μ k f))

------------------------------------------------------------------------
-- 2. Weights: a change of density
------------------------------------------------------------------------

weigh : (X → ℚ) → X → M X
weigh d x = (d x , x) ∷ []

along : (X → Y) → X → M Y
along h x = ret (h x)

infixr 7 _⊙_
_⊙_ : (X → ℚ) → M X → M X
d ⊙ μ = μ >>= weigh d

∫-⊙ : ∀ d (μ : M X) f → ∫ (d ⊙ μ) f ≡ ∫ μ (λ x → d x * f x)
∫-⊙ d μ f = trans (push-pull μ (weigh d) f) (∫-cong μ (λ x → ℚP.+-identityʳ _))

-- Ratios of densities chain, which is why weights multiply.
⊙-chain : ∀ c d (μ : M X) → c ⊙ (d ⊙ μ) ≈ (λ x → c x * d x) ⊙ μ
⊙-chain c d μ f =
  trans (∫-⊙ c (d ⊙ μ) f)
    (trans (∫-⊙ d μ (λ x → c x * f x))
      (trans (∫-cong μ (λ x → solve 3 (λ c d a → d :* (c :* a) := (c :* d) :* a) refl (c x) (d x) (f x)))
             (sym (∫-⊙ (λ x → c x * d x) μ f))))

-- The projection formula. A factor that reads only `h x` corrects the image of
-- the measure under `h`, whatever the measure does along the fibres.
projection : ∀ (h : X → Y) (r : Y → ℚ) μ
           → (((λ x → r (h x)) ⊙ μ) >>= along h) ≈ (r ⊙ (μ >>= along h))
projection h r μ f =
  trans (push-pull (_ ⊙ μ) (along h) f)
    (trans (∫-⊙ (λ x → r (h x)) μ (pull (along h) f))
      (trans (∫-cong μ (λ x → solve 2 (λ r a → r :* (con 1ℚ :* a :+ con 0ℚ)
                                             := con 1ℚ :* (r :* a) :+ con 0ℚ) refl (r (h x)) (f (h x))))
        (sym (trans (∫-⊙ r (μ >>= along h) f) (push-pull μ (along h) (λ y → r y * f y))))))

------------------------------------------------------------------------
-- 3. A sample is more than the measure it stands for
------------------------------------------------------------------------

-- One entry of weight 2, or two of weight 1: the same measure.
one two : M X → X → M X
one m x = (1ℚ + 1ℚ , x) ∷ m
two m x = (1ℚ , x) ∷ (1ℚ , x) ∷ m

same-measure : ∀ (m : M X) x → one m x ≈ two m x
same-measure m x f = solve 2 (λ a s → (con 1ℚ :+ con 1ℚ) :* a :+ s
                                    := con 1ℚ :* a :+ (con 1ℚ :* a :+ s)) refl (f x) (∫ m f)

-- The sums of squares differ, so `Σy²` is no integral against that measure.
squares : List (ℚ × X) → ℚ
squares []            = 0ℚ
squares ((w , _) ∷ s) = w * w + squares s

_ : squares (one [] 0) ≡ (1ℚ + 1ℚ) + (1ℚ + 1ℚ)
_ = refl
_ : squares (two [] 0) ≡ 1ℚ + 1ℚ
_ = refl

------------------------------------------------------------------------
-- 4. Folds over a sample estimate integrals
------------------------------------------------------------------------

-- `n` independent draws. `P` need not have mass one.
draws : ℕ → M E → M (List E)
draws zero    P = ret []
draws (suc n) P = P >>= λ e → draws n P >>= λ es → ret (e ∷ es)

total : (E → ℚ) → List E → ℚ
total φ []       = 0ℚ
total φ (e ∷ es) = φ e + total φ es

∏ : (E → ℚ) → List E → ℚ
∏ g []       = 1ℚ
∏ g (e ∷ es) = g e * ∏ g es

times : ℕ → ℚ → ℚ
times zero    q = 0ℚ
times (suc n) q = q + times n q

pow : ℕ → ℚ → ℚ
pow zero    q = 1ℚ
pow (suc n) q = q * pow n q

private
  ∫-ret : ∀ (x : X) f → ∫ (ret x) f ≡ f x
  ∫-ret x f = solve 1 (λ a → con 1ℚ :* a :+ con 0ℚ := a) refl (f x)

  first : ∀ n (P : M E) (F : List E → ℚ)
        → ∫ (draws (suc n) P) F ≡ ∫ P (λ e → ∫ (draws n P) (λ es → F (e ∷ es)))
  first n P F =
    trans (push-pull P (λ e → draws n P >>= λ es → ret (e ∷ es)) F)
      (∫-cong P (λ e → trans (push-pull (draws n P) (λ es → ret (e ∷ es)) F)
                             (∫-cong (draws n P) (λ es → ∫-ret (e ∷ es) F))))

mass-draws : ∀ n (P : M E) → mass P ≡ 1ℚ → mass (draws n P) ≡ 1ℚ
mass-draws zero    P p = refl
mass-draws (suc n) P p =
  trans (first n P (λ _ → 1ℚ))
    (trans (∫-cong P (λ _ → mass-draws n P p)) p)

-- Any quantity of one event, summed over events. No bias, for every `φ`: the
-- yield and `Σy²` alike.
unbiased : ∀ n (P : M E) → mass P ≡ 1ℚ → ∀ φ → ∫ (draws n P) (total φ) ≡ times n (∫ P φ)
unbiased zero    P p φ = refl
unbiased (suc n) P p φ = begin
  ∫ (draws (suc n) P) (total φ)
    ≡⟨ first n P (total φ) ⟩
  ∫ P (λ e → ∫ (draws n P) (λ es → φ e + total φ es))
    ≡⟨ ∫-cong P (λ e → trans (∫-shift (draws n P) (mass-draws n P p) (φ e) (total φ))
                             (trans (cong (φ e +_) (unbiased n P p φ)) (ℚP.+-comm (φ e) T))) ⟩
  ∫ P (λ e → T + φ e)
    ≡⟨ trans (∫-shift P p T φ) (ℚP.+-comm T (∫ P φ)) ⟩
  ∫ P φ + T ∎
  where
    open ≡-Reasoning
    T = times n (∫ P φ)

-- Weighted draws from `P` stand for `μ` if this holds: importance sampling.
Represents : M (ℚ × X) → M X → Set
Represents P μ = (P >>= λ e → e ∷ []) ≈ μ

estimates : ∀ n (P : M (ℚ × X)) (μ : M X) → mass P ≡ 1ℚ → Represents P μ
          → ∀ f → ∫ (draws n P) (total (λ (w , x) → w * f x)) ≡ times n (∫ μ f)
estimates n P μ p rep f =
  trans (unbiased n P p (λ (w , x) → w * f x))
    (cong (times n)
      (trans (sym (trans (push-pull P (λ e → e ∷ []) f)
                         (∫-cong P (λ (w , x) → ℚP.+-identityʳ (w * f x))))) (rep f)))

-- The second moment of a sum of `n` draws. So its variance is
-- `n (E φ² - (E φ)²)`, below the `n E φ²` that `Σφ²` estimates.
square-of-total : ∀ n (P : M E) → mass P ≡ 1ℚ → ∀ φ
  → ∫ (draws n P) (λ es → total φ es * total φ es)
    ≡ times n (∫ P (λ e → φ e * φ e) - ∫ P φ * ∫ P φ) + times n (∫ P φ) * times n (∫ P φ)
square-of-total zero    P p φ = refl
square-of-total (suc n) P p φ = begin
  ∫ (draws (suc n) P) (λ es → total φ es * total φ es)
    ≡⟨ first n P (λ es → total φ es * total φ es) ⟩
  ∫ P (λ e → ∫ (draws n P) (λ es → (φ e + total φ es) * (φ e + total φ es)))
    ≡⟨ ∫-cong P inner ⟩
  ∫ P (λ e → φ e * φ e + ((T + T) * φ e + S))
    ≡⟨ trans (∫-+ P (λ e → φ e * φ e) (λ e → (T + T) * φ e + S)) (cong (q +_)
         (trans (∫-cong P (λ e → ℚP.+-comm ((T + T) * φ e) S))
           (trans (∫-shift P p S (λ e → (T + T) * φ e))
             (trans (cong (S +_) (∫-* P (T + T) φ)) (ℚP.+-comm S ((T + T) * m)))))) ⟩
  q + ((T + T) * m + S)
    ≡⟨ cong (λ s → q + ((T + T) * m + s)) (square-of-total n P p φ) ⟩
  q + ((T + T) * m + (V + T * T))
    ≡⟨ solve 4 (λ q T m V → q :+ ((T :+ T) :* m :+ (V :+ T :* T))
                          := ((q :+ :- (m :* m)) :+ V) :+ (m :+ T) :* (m :+ T)) refl q T m V ⟩
  (q - m * m + V) + (m + T) * (m + T) ∎
  where
    open ≡-Reasoning
    m = ∫ P φ
    q = ∫ P (λ e → φ e * φ e)
    T = times n m
    V = times n (q - m * m)
    S = ∫ (draws n P) (λ es → total φ es * total φ es)

    inner : ∀ e → ∫ (draws n P) (λ es → (φ e + total φ es) * (φ e + total φ es))
                  ≡ φ e * φ e + ((T + T) * φ e + S)
    inner e = begin
      ∫ (draws n P) (λ es → (φ e + total φ es) * (φ e + total φ es))
        ≡⟨ ∫-cong (draws n P) (λ es → solve 2 (λ a t → (a :+ t) :* (a :+ t)
              := a :* a :+ ((a :+ a) :* t :+ t :* t)) refl (φ e) (total φ es)) ⟩
      ∫ (draws n P) (λ es → φ e * φ e + ((φ e + φ e) * total φ es + total φ es * total φ es))
        ≡⟨ trans (∫-shift (draws n P) (mass-draws n P p) (φ e * φ e)
                          (λ es → (φ e + φ e) * total φ es + total φ es * total φ es))
             (cong (φ e * φ e +_)
               (trans (∫-+ (draws n P) (λ es → (φ e + φ e) * total φ es) (λ es → total φ es * total φ es))
                 (cong (_+ S) (trans (∫-* (draws n P) (φ e + φ e) (total φ))
                                     (cong ((φ e + φ e) *_) (unbiased n P p φ)))))) ⟩
      φ e * φ e + ((φ e + φ e) * T + S)
        ≡⟨ solve 3 (λ a T S → a :* a :+ ((a :+ a) :* T :+ S) := a :* a :+ ((T :+ T) :* a :+ S))
                 refl (φ e) T S ⟩
      φ e * φ e + ((T + T) * φ e + S) ∎

-- Products are integrated term by term, for any measure `μ`. Divided by `n!` and
-- summed over `n`, this is `∫ ∏ g d(Exp μ) = exp (∫ g dμ)`: the Poisson process.
powers : ∀ n (μ : M E) g → ∫ (draws n μ) (∏ g) ≡ pow n (∫ μ g)
powers zero    μ g = refl
powers (suc n) μ g =
  trans (first n μ (∏ g))
    (trans (∫-cong μ (λ e → trans (∫-* (draws n μ) (g e) (∏ g))
                              (trans (cong (g e *_) (powers n μ g)) (ℚP.*-comm (g e) (pow n (∫ μ g))))))
      (trans (∫-* μ (pow n (∫ μ g)) g) (ℚP.*-comm (pow n (∫ μ g)) (∫ μ g))))

------------------------------------------------------------------------
-- 5. Negative weights
------------------------------------------------------------------------

-- Any split of a sample, such as by the sign of the event's weight, splits every
-- sum over events, `Σy` and `Σy²` alike.
split : ∀ (φ : E → ℚ) (p : E → Bool) es
      → total φ es ≡ total φ (filterᵇ p es) + total φ (filterᵇ (λ e → not (p e)) es)
split φ p []       = refl
split φ p (e ∷ es) with p e
... | true  = trans (cong (φ e +_) (split φ p es)) (sym (ℚP.+-assoc (φ e) _ _))
... | false = trans (cong (φ e +_) (split φ p es))
                    (solve 3 (λ a s t → a :+ (s :+ t) := s :+ (a :+ t)) refl
                           (φ e) (total φ (filterᵇ p es)) (total φ (filterᵇ (λ e → not (p e)) es)))

------------------------------------------------------------------------
-- 6. Interpolating between points of parameter space
------------------------------------------------------------------------

Σᶠ : ∀ {n} → (Fin n → ℚ) → ℚ
Σᶠ {zero}  f = 0ℚ
Σᶠ {suc n} f = f zero + Σᶠ (λ i → f (suc i))

private
  Σᶠ-cong : ∀ {n} {f g : Fin n → ℚ} → (∀ i → f i ≡ g i) → Σᶠ f ≡ Σᶠ g
  Σᶠ-cong {zero}  p = refl
  Σᶠ-cong {suc n} p = cong₂ _+_ (p zero) (Σᶠ-cong (λ i → p (suc i)))

  Σᶠ-0 : ∀ n (f : Fin n → ℚ) → Σᶠ (λ i → f i * 0ℚ) ≡ 0ℚ
  Σᶠ-0 zero    f = refl
  Σᶠ-0 (suc n) f = cong₂ _+_ (ℚP.*-zeroʳ (f zero)) (Σᶠ-0 n (λ i → f (suc i)))

  unit : ∀ {n} → Fin n → Fin n → ℚ
  unit zero    zero    = 1ℚ
  unit zero    (suc _) = 0ℚ
  unit (suc _) zero    = 0ℚ
  unit (suc i) (suc j) = unit i j

  Σᶠ-unit : ∀ {n} (f : Fin n → ℚ) s → Σᶠ (λ t → f t * unit s t) ≡ f s
  Σᶠ-unit {suc n} f zero    =
    trans (cong₂ _+_ (ℚP.*-identityʳ (f zero)) (Σᶠ-0 n (λ i → f (suc i)))) (ℚP.+-identityʳ (f zero))
  Σᶠ-unit {suc n} f (suc s) =
    trans (cong₂ _+_ (ℚP.*-zeroʳ (f zero)) (Σᶠ-unit (λ i → f (suc i)) s)) (ℚP.+-identityˡ _)

-- Fixed coefficients `c` commute with integration.
interpolate-∫ : ∀ {n} (c : Fin n → ℚ) (f : Fin n → X → ℚ) (μ : M X)
              → ∫ μ (λ x → Σᶠ (λ s → c s * f s x)) ≡ Σᶠ (λ s → c s * ∫ μ (f s))
interpolate-∫ {n = zero}  c f μ = trans (∫-const μ 0ℚ) (ℚP.*-zeroˡ (mass μ))
interpolate-∫ {n = suc n} c f μ =
  trans (∫-+ μ (λ x → c zero * f zero x) (λ x → Σᶠ (λ i → c (suc i) * f (suc i) x)))
    (cong₂ _+_ (∫-* μ (c zero) (f zero)) (interpolate-∫ (λ i → c (suc i)) (λ i → f (suc i)) μ))

-- And nothing else commutes with every linear map of results, such as merging
-- bins. `I` is a rule at one point `θ`, from the results at `n` points to a
-- result, for results with any number `k` of bins (Yoneda).
Matrix : ℕ → ℕ → Set
Matrix k l = Fin l → Fin k → ℚ

apply : ∀ {k l} → Matrix k l → (Fin k → ℚ) → Fin l → ℚ
apply A v j = Σᶠ (λ i → A j i * v i)

record Rule (n : ℕ) : Set where
  field
    I       : ∀ {k} → (Fin n → Fin k → ℚ) → Fin k → ℚ
    I-cong  : ∀ {k} {v w : Fin n → Fin k → ℚ} → (∀ s j → v s j ≡ w s j) → ∀ j → I v j ≡ I w j
    natural : ∀ {k l} (A : Matrix k l) v j → I (λ s → apply A (v s)) j ≡ apply A (I v) j

  coefficient : Fin n → ℚ
  coefficient = I unit

  only-linear : ∀ {k} (v : Fin n → Fin k → ℚ) j → I v j ≡ Σᶠ (λ s → coefficient s * v s j)
  only-linear v j =
    trans (I-cong (λ s j → sym (Σᶠ-unit (λ t → v t j) s)) j)
      (trans (natural (λ j t → v t j) unit j)
             (Σᶠ-cong (λ s → ℚP.*-comm (v s j) (coefficient s))))

-- Interpolating the ratio to nominal in each bin is not of this form. Two bins of
-- content 1, one of which doubles at θ = 1; taken to θ = 2 by squaring the ratio.
private
  2ℚ = 1ℚ + 1ℚ
  3ℚ = 2ℚ + 1ℚ

  -- The ratio is given, as division is not needed.
  power : (nominal ratio : ℚ) → ℚ
  power ν r = ν * (r * r)

_ : power 1ℚ 2ℚ + power 1ℚ 1ℚ ≡ 2ℚ + 3ℚ                    -- then merged: 5
_ = refl
_ : power 2ℚ (3ℚ * ½) ≡ (3ℚ * 3ℚ) * ½                       -- merged first: 4.5
_ = refl

------------------------------------------------------------------------
-- 7. Several parameters at once
------------------------------------------------------------------------

-- A bin with two events. Both variations double the first and leave the second.
bin : M Bool
bin = (1ℚ , true) ∷ (1ℚ , false) ∷ []

w₁ w₂ : Bool → ℚ
w₁ b = if b then 2ℚ else 1ℚ
w₂ b = if b then 2ℚ else 1ℚ

_ : ∫ bin (λ b → w₁ b * w₂ b) ≡ 2ℚ + 3ℚ                     -- shifted together: 5
_ = refl
_ : mass bin * ((∫ bin w₁ * ½) * (∫ bin w₂ * ½)) ≡ (3ℚ * 3ℚ) * ½   -- factors: 4.5
_ = refl
_ : mass bin + (∫ bin w₁ - mass bin) + (∫ bin w₂ - mass bin) ≡ 2ℚ + 2ℚ   -- shifts added: 4
_ = refl

------------------------------------------------------------------------
-- 8. Results in any monoid, and the parameters as one of them
------------------------------------------------------------------------

module Sum (N : Monoid 0ℓ 0ℓ) where
  open Monoid N

  sum : (E → Carrier) → List E → Carrier
  sum φ []       = ε
  sum φ (e ∷ es) = φ e ∙ sum φ es

-- A function `I` on results may be applied to each event or to the result, for
-- every sample and every integrand, exactly when it is a homomorphism. This is
-- the general form of §6: interpolating, merging bins and projecting onto one
-- histogram are all such functions, or are not.
module Commutes (N P : Monoid 0ℓ 0ℓ) where
  private
    module N = Monoid N
    module P = Monoid P
  open Sum

  record Hom (I : N.Carrier → P.Carrier) : Set where
    field
      I-cong : ∀ {a b} → a N.≈ b → I a P.≈ I b
      I-ε    : I N.ε P.≈ P.ε
      I-∙    : ∀ a b → I (a N.∙ b) P.≈ I a P.∙ I b

  Passes : (N.Carrier → P.Carrier) → Set₁
  Passes I = ∀ {E : Set} (φ : E → N.Carrier) es → I (sum N φ es) P.≈ sum P (λ e → I (φ e)) es

  hom⇒passes : ∀ {I} → Hom I → Passes I
  hom⇒passes h φ []       = Hom.I-ε h
  hom⇒passes h φ (e ∷ es) =
    P.trans (Hom.I-∙ h (φ e) (sum N φ es)) (P.∙-congˡ (hom⇒passes h φ es))

  passes⇒hom : ∀ {I} → (∀ {a b} → a N.≈ b → I a P.≈ I b) → Passes I → Hom I
  passes⇒hom {I} c p = record
    { I-cong = c
    ; I-ε    = p (λ a → a) []
    ; I-∙    = λ a b → P.trans (c (N.∙-congˡ (N.sym (N.identityʳ b))))
                 (P.trans (p (λ x → x) (a ∷ b ∷ [])) (P.∙-congˡ (P.identityʳ (I b))))
    }

-- Functions of the parameters are results too, added point by point, and so are
-- families of integrals: one pass computes every member.
Functions : (Θ : Set) → Monoid 0ℓ 0ℓ
Functions Θ = record
  { Carrier = Θ → ℚ
  ; _≈_ = λ f g → ∀ θ → f θ ≡ g θ
  ; _∙_ = λ f g θ → f θ + g θ
  ; ε = λ _ → 0ℚ
  ; isMonoid = record
      { isSemigroup = record
          { isMagma = record
              { isEquivalence = record
                  { refl = λ _ → refl ; sym = λ p θ → sym (p θ) ; trans = λ p q θ → trans (p θ) (q θ) }
              ; ∙-cong = λ p q θ → cong₂ _+_ (p θ) (q θ) }
          ; assoc = λ f g h θ → ℚP.+-assoc (f θ) (g θ) (h θ) }
      ; identity = (λ f θ → ℚP.+-identityˡ (f θ)) , (λ f θ → ℚP.+-identityʳ (f θ)) } }

one-pass : ∀ {Θ : Set} (f : E → Θ → ℚ) es θ
         → Sum.sum (Functions Θ) f es θ ≡ total (λ e → f e θ) es
one-pass f []       θ = refl
one-pass f (e ∷ es) θ = cong (f e θ +_) (one-pass f es θ)

-- When the integrand is a finite combination of functions that do not depend on
-- the parameters, finitely many integrals give the exact function of them.
finite-rank : ∀ {n} {Θ : Set} (c : Θ → Fin n → ℚ) (g : Fin n → X → ℚ) (f : Θ → X → ℚ)
            → (∀ θ x → f θ x ≡ Σᶠ (λ s → c θ s * g s x))
            → ∀ (μ : M X) θ → ∫ μ (f θ) ≡ Σᶠ (λ s → c θ s * ∫ μ (g s))
finite-rank c g f p μ θ = trans (∫-cong μ (p θ)) (interpolate-∫ (c θ) g μ)

------------------------------------------------------------------------
-- 9. Parameters and observed values
------------------------------------------------------------------------

-- A measure on the parameters, and a model, give a measure on both.
infixr 6 _⋉_
_⋉_ : ∀ {Θ : Set} → M Θ → (Θ → M X) → M (Θ × X)
π ⋉ k = π >>= λ θ → k θ >>= λ x → ret (θ , x)

joint : ∀ {Θ : Set} (π : M Θ) (k : Θ → M X) F
      → ∫ (π ⋉ k) F ≡ ∫ π (λ θ → ∫ (k θ) (λ x → F (θ , x)))
joint π k F =
  trans (push-pull π (λ θ → k θ >>= λ x → ret (θ , x)) F)
    (∫-cong π (λ θ → trans (push-pull (k θ) (λ x → ret (θ , x)) F)
                           (∫-cong (k θ) (λ x → ∫-ret (θ , x) F))))

-- With all of it at one point, the parameter is a value that is the same in
-- every event, and nothing else changes.
at-a-point : ∀ {Θ : Set} (θ : Θ) (k : Θ → M X) F
           → ∫ (ret θ ⋉ k) F ≡ ∫ (k θ) (λ x → F (θ , x))
at-a-point θ k F = trans (joint (ret θ) k F) (∫-ret θ (λ θ → ∫ (k θ) (λ x → F (θ , x))))

------------------------------------------------------------------------
-- 10. The likelihood, for a given number of events
------------------------------------------------------------------------

-- If `μ` has density `g`, then `n` draws have density `∏ g`. Divided by `n!` and
-- summed over `n`, this is the likelihood of a Poisson process.
likelihood : ∀ n g (ρ : M X) → draws n (g ⊙ ρ) ≈ ∏ g ⊙ draws n ρ
likelihood zero    g ρ F = sym (trans (∫-⊙ (∏ g) (ret []) F) (cong (_+ 0ℚ) (cong (1ℚ *_) (ℚP.*-identityˡ (F [])))))
likelihood (suc n) g ρ F = begin
  ∫ (draws (suc n) (g ⊙ ρ)) F
    ≡⟨ first n (g ⊙ ρ) F ⟩
  ∫ (g ⊙ ρ) (λ x → ∫ (draws n (g ⊙ ρ)) (λ xs → F (x ∷ xs)))
    ≡⟨ ∫-⊙ g ρ _ ⟩
  ∫ ρ (λ x → g x * ∫ (draws n (g ⊙ ρ)) (λ xs → F (x ∷ xs)))
    ≡⟨ ∫-cong ρ (λ x → trans (cong (g x *_) (trans (likelihood n g ρ (λ xs → F (x ∷ xs)))
                                                   (∫-⊙ (∏ g) (draws n ρ) (λ xs → F (x ∷ xs)))))
         (trans (sym (∫-* (draws n ρ) (g x) (λ xs → ∏ g xs * F (x ∷ xs))))
                (∫-cong (draws n ρ) (λ xs → sym (ℚP.*-assoc (g x) (∏ g xs) (F (x ∷ xs))))))) ⟩
  ∫ ρ (λ x → ∫ (draws n ρ) (λ xs → ∏ g (x ∷ xs) * F (x ∷ xs)))
    ≡⟨ sym (first n ρ (λ xs → ∏ g xs * F xs)) ⟩
  ∫ (draws (suc n) ρ) (λ xs → ∏ g xs * F xs)
    ≡⟨ sym (∫-⊙ (∏ g) (draws (suc n) ρ) F) ⟩
  ∫ (∏ g ⊙ draws (suc n) ρ) F ∎
  where open ≡-Reasoning

-- A histogram is a density. On finitely many bins, a measure is the family of
-- its integrals against the indicators, times counting.
counting : ∀ n → M (Fin n)
counting zero    = []
counting (suc n) = (1ℚ , zero) ∷ (counting n >>= along suc)

∫-counting : ∀ n f → ∫ (counting n) f ≡ Σᶠ f
∫-counting zero    f = refl
∫-counting (suc n) f = cong₂ _+_ (ℚP.*-identityˡ (f zero))
  (trans (push-pull (counting n) (along suc) f)
    (trans (∫-cong (counting n) (λ i → ∫-ret (suc i) f)) (∫-counting n (λ i → f (suc i)))))

private
  unit-sym : ∀ {n} (i j : Fin n) → unit i j ≡ unit j i
  unit-sym zero    zero    = refl
  unit-sym zero    (suc j) = refl
  unit-sym (suc i) zero    = refl
  unit-sym (suc i) (suc j) = unit-sym i j

histogram : ∀ {n} → M (Fin n) → Fin n → ℚ
histogram m i = ∫ m (unit i)

is-density : ∀ {n} (m : M (Fin n)) → m ≈ histogram m ⊙ counting n
is-density {n} m f = begin
  ∫ m f
    ≡⟨ ∫-cong m (λ j → sym (trans (Σᶠ-cong (λ i → cong (f i *_) (unit-sym i j))) (Σᶠ-unit f j))) ⟩
  ∫ m (λ j → Σᶠ (λ i → f i * unit i j))
    ≡⟨ interpolate-∫ f unit m ⟩
  Σᶠ (λ i → f i * histogram m i)
    ≡⟨ Σᶠ-cong (λ i → ℚP.*-comm (f i) (histogram m i)) ⟩
  Σᶠ (λ i → histogram m i * f i)
    ≡⟨ sym (∫-counting n (λ i → histogram m i * f i)) ⟩
  ∫ (counting n) (λ i → histogram m i * f i)
    ≡⟨ sym (∫-⊙ (histogram m) (counting n) f) ⟩
  ∫ (histogram m ⊙ counting n) f ∎
  where open ≡-Reasoning

------------------------------------------------------------------------
-- 11. A learned density ratio
------------------------------------------------------------------------

-- If `p` has density `r` with respect to `q`, the loss `∫ s² dq - 2 ∫ s dp` of a
-- guess `s` is its squared distance to `r`, up to a constant. The loss is two
-- integrals that simulation estimates, and neither of them mentions `r`.
loss : ∀ (q : M X) (r s : X → ℚ)
     → ∫ q (λ x → s x * s x) - (∫ (r ⊙ q) s + ∫ (r ⊙ q) s)
       ≡ ∫ q (λ x → (s x - r x) * (s x - r x)) - ∫ q (λ x → r x * r x)
loss q r s = begin
  A - (∫ (r ⊙ q) s + ∫ (r ⊙ q) s)
    ≡⟨ cong (λ b → A - (b + b)) (∫-⊙ r q s) ⟩
  A - (B + B)
    ≡⟨ solve 3 (λ a b c → a :+ :- (b :+ b) := (a :+ ((:- con 2ℚ) :* b :+ c)) :+ :- c) refl A B C ⟩
  (A + (- 2ℚ * B + C)) - C
    ≡⟨ cong (_- C) (sym (trans (∫-cong q (λ x → solve 2 (λ s r → (s :+ :- r) :* (s :+ :- r)
                                  := s :* s :+ ((:- con 2ℚ) :* (r :* s) :+ r :* r)) refl (s x) (r x)))
                        (trans (∫-+ q (λ x → s x * s x) (λ x → - 2ℚ * (r x * s x) + r x * r x))
                          (cong (A +_) (trans (∫-+ q (λ x → - 2ℚ * (r x * s x)) (λ x → r x * r x))
                                              (cong (_+ C) (∫-* q (- 2ℚ) (λ x → r x * s x)))))))) ⟩
  ∫ q (λ x → (s x - r x) * (s x - r x)) - C ∎
  where
    open ≡-Reasoning
    A = ∫ q (λ x → s x * s x)
    B = ∫ q (λ x → r x * s x)
    C = ∫ q (λ x → r x * r x)

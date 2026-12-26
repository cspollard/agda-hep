{-# OPTIONS --without-K --safe #-}

-- AN OUTPUT AS INTEGRALS, KNOWN BY A DISTRIBUTION (`docs/roadmap.md`).
--
-- An integrand `f : Y → ℚᵈ` gives each event `e` a vector, the integral of `f`
-- against the finite measure `m e` that the analysis makes of it:
-- `x e = Σ w · f y`. What is wanted is `I = n · E_P[x]`. A finite sample does not
-- give `I` but a distribution on `ℚᵈ`, and which one is chosen with the analysis.
--
-- An *approximation* is that choice: a kernel from finite bags of vectors to
-- distributions on `ℚᵈ`, together with a way to compute it, as a homomorphism to a
-- commutative monoid of statistics followed by `law`. Runs compute the
-- statistics; `law` is applied once, after chunks are merged.
--
--   approximation   statistics              law
--   `point`         Σx                      the Dirac measure at Σx
--   `moments G`     number, Σx, Σ x⊗x       `G` of them, such as a Gaussian
--   `anyLaw`        the bag of all the x    any kernel
--
-- Nothing here says that a law is a good one: an approximation is a definition,
-- and how far it is from the truth is a hypothesis of whoever uses it.
open import HEP.Stats.Measures using (Measures)

module HEP.Stats.Approximation {ℓ} (𝕄 : Measures ℓ) where

open import Algebra.Bundles using (CommutativeMonoid; CommutativeSemiring)
import Algebra.Construct.DirectProduct as Product
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; []; _∷_; [_]; _++_; foldr)
import Data.List.Base as List
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (map⁺)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _*_)
import Data.Rational.Properties as ℚP
open import Data.Vec.Base using (Vec; replicate; zipWith; lookup)
import Data.Vec.Base as Vec
import Data.Vec.Properties as VecP
open import Level using (0ℓ) renaming (_⊔_ to _⊔ˡ_; suc to lsuc)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; isEquivalence)

open import Categories.Category.Core using (Category)

open import HEP.Category.CMon
open import HEP.Semantics.Run
open import HEP.DSL.Types using (Schema; Event; fromℕℚ)
open import HEP.Stats.Estimate 𝕄 using (ℚ-sum; unbiased-run)

open Measures 𝕄
private module N = CommutativeSemiring numbers

private variable
  E X Y D : Set
  d       : ℕ
  Γ       : Schema

------------------------------------------------------------------------
-- Vectors
------------------------------------------------------------------------

ℚ^ : ℕ → Set
ℚ^ = Vec ℚ

-- Vectors of numbers, and square matrices, added.
vectors : ℕ → CommutativeMonoid 0ℓ 0ℓ
vectors d = record
  { Carrier = ℚ^ d ; _≈_ = _≡_ ; _∙_ = zipWith _+_ ; ε = replicate d 0ℚ
  ; isCommutativeMonoid = record
    { isMonoid = record
      { isSemigroup = record
        { isMagma = record { isEquivalence = isEquivalence ; ∙-cong = cong₂ _ }
        ; assoc = VecP.zipWith-assoc ℚP.+-assoc }
      ; identity = VecP.zipWith-identityˡ ℚP.+-identityˡ , VecP.zipWith-identityʳ ℚP.+-identityʳ }
    ; comm = VecP.zipWith-comm ℚP.+-comm } }

matrices : ℕ → CommutativeMonoid 0ℓ 0ℓ
matrices d = record
  { Carrier = Vec (ℚ^ d) d ; _≈_ = _≡_ ; _∙_ = zipWith V._∙_ ; ε = replicate d V.ε
  ; isCommutativeMonoid = record
    { isMonoid = record
      { isSemigroup = record
        { isMagma = record { isEquivalence = isEquivalence ; ∙-cong = cong₂ _ }
        ; assoc = VecP.zipWith-assoc V.assoc }
      ; identity = VecP.zipWith-identityˡ V.identityˡ , VecP.zipWith-identityʳ V.identityʳ }
    ; comm = VecP.zipWith-comm V.comm } }
  where module V = CommutativeMonoid (vectors d)

scale : ℚ → ℚ^ d → ℚ^ d
scale w = Vec.map (w *_)

outer : ℚ^ d → ℚ^ d → Vec (ℚ^ d) d
outer x y = Vec.map (λ a → scale a y) x

-- A coordinate is a homomorphism.
coordinate : Fin d → Category._⇒_ CMon (vectors d) ℚ-sum
coordinate {d} i = hom {vectors d} {ℚ-sum} (λ v → lookup v i) (cong (λ v → lookup v i))
  (VecP.lookup-replicate i 0ℚ) (VecP.lookup-zipWith _+_ i)

------------------------------------------------------------------------
-- What one event gives
------------------------------------------------------------------------

Integrand : Set → ℕ → Set
Integrand Y d = Y → ℚ^ d

-- `x e`, the integral of `f` against the values that the event keeps.
against : Integrand Y d → List (ℚ × Y) → ℚ^ d
against {d = d} f b = foldr V._∙_ V.ε (List.map (λ (w , y) → scale w (f y)) b)
  where module V = CommutativeMonoid (vectors d)

against-↭ : ∀ (f : Integrand Y d) {b b′} → b ↭ b′ → against f b ≡ against f b′
against-↭ {d = d} f p = foldr-↭ (vectors d) (map⁺ _ p)

------------------------------------------------------------------------
-- Approximations
------------------------------------------------------------------------

record Approximation (d : ℕ) : Set (lsuc 0ℓ ⊔ˡ ℓ) where
  field
    statistics : CommutativeMonoid 0ℓ 0ℓ

  open CommutativeMonoid statistics using () renaming (Carrier to S; _≈_ to _≈ˢ_)

  field
    statistic : ℚ^ d → S                             -- of one event's vector
    law       : S → M (ℚ^ d)
    law-cong  : ∀ {s t} → s ≈ˢ t → law s ≈ᴹ law t
    law-mass  : ∀ s → mass (law s) ≈ 1ᵂ

open Approximation public

-- An integrand and an approximation are an output, in the sense of
-- `HEP.Semantics.Run`, ...
output : Integrand Y d → Approximation d → Output Y
output f A = record
  { values = statistics A
  ; of     = λ b → statistic A (against f b)
  ; of-↭   = λ p → CommutativeMonoid.reflexive (statistics A)
                     (cong (statistic A) (against-↭ f p)) }

-- ... and its result on a sample is a distribution.
module _ (f : Integrand Y d) (A : Approximation d) (m : E → List (ℚ × Y)) where

  result : List E → M (ℚ^ d)
  result es = law A (run (output f A) m es)

  result-mass : ∀ es → mass (result es) ≈ 1ᵂ
  result-mass es = law-mass A _

  -- It is a function of the bag of events, ...
  result-↭ : ∀ {es es′} → es ↭ es′ → result es ≈ᴹ result es′
  result-↭ p = law-cong A (run-↭ (output f A) m p)

  -- ... which may be processed in chunks. The statistics are merged, not the
  -- distributions.
  result-++ : ∀ es es′ → result (es ++ es′)
            ≈ᴹ law A (CommutativeMonoid._∙_ (statistics A)
                        (run (output f A) m es) (run (output f A) m es′))
  result-++ es es′ = law-cong A (run-++ (output f A) m es es′)

------------------------------------------------------------------------
-- The Dirac measure at the estimate
------------------------------------------------------------------------

point : ∀ d → Approximation d
point d = record
  { statistics = vectors d
  ; statistic  = λ x → x
  ; law        = ret
  ; law-cong   = λ { refl f → N.refl }
  ; law-mass   = λ s → ∫-ret s _ }

-- Each coordinate of the estimate is unbiased.
point-unbiased
  : ∀ (f : Integrand Y d) (m : Event Γ → List (ℚ × Y)) n i {P v} → mass P ≈ 1ᵂ
  → Expect P (λ e → fromℕℚ n * lookup (against f (m e)) i) v
  → Expect (draws n P) (λ es → lookup (run (output f (point d)) m es) i) v
point-unbiased f m n i = unbiased-run (output f (point _)) (coordinate i) m n

------------------------------------------------------------------------
-- A family given by its first two moments
------------------------------------------------------------------------

-- The number of events, `Σ x` and `Σ x⊗x`. They determine the estimated
-- covariance both for a Poisson number of events, `Σ x⊗x`, and for a fixed one.
Moments : ℕ → CommutativeMonoid 0ℓ 0ℓ
Moments d = Product.commutativeMonoid ℕP.+-0-commutativeMonoid
              (Product.commutativeMonoid (vectors d) (matrices d))

-- `G` is the family, for instance the Gaussian with that mean and covariance. It
-- is a parameter because `Measures` has only discrete spaces, on which there is
-- no Gaussian yet.
moments : (G : ℕ → ℚ^ d → Vec (ℚ^ d) d → M (ℚ^ d))
        → (∀ n x C → mass (G n x C) ≈ 1ᵂ) → Approximation d
moments {d} G G-mass = record
  { statistics = Moments d
  ; statistic  = λ x → 1 , x , outer x x
  ; law        = λ (n , x , C) → G n x C
  ; law-cong   = λ { (refl , refl , refl) f → N.refl }
  ; law-mass   = λ (n , x , C) → G-mass n x C }

------------------------------------------------------------------------
-- The general case
------------------------------------------------------------------------

-- Any kernel from bags of vectors to distributions, keeping every event's
-- vector. Resampling (the bootstrap) is one.
anyLaw : (K : List (ℚ^ d) → M (ℚ^ d)) → (∀ {xs ys} → xs ↭ ys → K xs ≈ᴹ K ys)
       → (∀ xs → mass (K xs) ≈ 1ᵂ) → Approximation d
anyLaw {d} K K-↭ K-mass = record
  { statistics = Bags (ℚ^ d) ; statistic = [_]
  ; law = K ; law-cong = K-↭ ; law-mass = K-mass }

-- The kernel of an approximation. Every approximation is `anyLaw` of its kernel:
-- its statistics only say how to compute it without keeping everything.
module _ (A : Approximation d) where
  private module S = CommutativeMonoid (statistics A)

  kernel : List (ℚ^ d) → M (ℚ^ d)
  kernel xs = law A (foldr S._∙_ S.ε (List.map (statistic A) xs))

  kernel-↭ : ∀ {xs ys} → xs ↭ ys → kernel xs ≈ᴹ kernel ys
  kernel-↭ p = law-cong A (foldr-↭ (statistics A) (map⁺ (statistic A) p))

  general : Approximation d
  general = anyLaw kernel kernel-↭ (λ xs → law-mass A _)

  is-general : ∀ (f : Integrand Y d) (m : E → List (ℚ × Y)) es
             → result f A m es ≈ᴹ result f general m es
  is-general f m es = law-cong A (S.reflexive (go es))
    where
      go : ∀ es → run (output f A) m es
         ≡ foldr S._∙_ S.ε (List.map (statistic A) (run (output f general) m es))
      go []       = refl
      go (e ∷ es) = cong (statistic A (against f (m e)) S.∙_) (go es)

------------------------------------------------------------------------
-- Using a result
------------------------------------------------------------------------

-- A model of data `D`, for each value of the integrals, is averaged over what is
-- known of them. With `HEP.Stats.Poisson.PPP` and yields, this puts the finite
-- simulated sample into the likelihood.
averaged : (ℚ^ d → M D) → M (ℚ^ d) → M D
averaged model known = known >>= model

-- For a Dirac measure it is the model at the estimate: the finite sample is
-- ignored.
averaged-point : ∀ (model : ℚ^ d → M D) x → averaged model (ret x) ≈ᴹ model x
averaged-point model x f = N.trans (∫->>= (ret x) model f) (∫-ret x _)

-- A quantity derived from the integrals, such as merged bins, an efficiency or an
-- interpolation, has the image distribution, correlations included.
derived-point : ∀ (h : ℚ^ d → X) x → map h (ret x) ≈ᴹ ret (h x)
derived-point h x f = N.trans (∫-map h (ret x) f)
  (N.trans (∫-ret x _) (N.sym (∫-ret (h x) f)))

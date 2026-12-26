{-# OPTIONS --without-K --safe #-}

-- AN OUTPUT AS INTEGRALS, KNOWN BY A DISTRIBUTION (`docs/Language.md`).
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
--   `A ⊠ B`         those of both           the product: covariances between are zero
--
-- Nothing here says that a law is a good one: an approximation is a definition,
-- and how far it is from the truth is a hypothesis of whoever uses it.
open import HEP.Stats.Measures using (Measures)

module HEP.Stats.Approximation {ℓ} (𝕄 : Measures ℓ) where

open import Algebra.Bundles using (CommutativeMonoid; CommutativeSemiring)
import Algebra.Construct.DirectProduct as Product
open import Data.List.Base using (List; []; _∷_; [_]; foldr)
import Data.List.Base as List
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (map⁺)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; _*_)
open import Data.Vec.Base using (Vec; []; _∷_; _++_; take; drop; lookup)
open import Level using (0ℓ) renaming (_⊔_ to _⊔ˡ_; suc to lsuc)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; cong₂)

open import HEP.Semantics.Integrals public
  using (ℚ^; vectors; matrices; outer; coordinate; Integrand; against; against-↭)
open import HEP.Semantics.Run
open import HEP.DSL.Types using (Schema; Event; fromℕℚ)
open import HEP.Stats.Estimate 𝕄 using (unbiased-run)

open Measures 𝕄
private module N = CommutativeSemiring numbers

private variable
  E X Y D : Set
  d d′    : ℕ
  Γ       : Schema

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
  result-++ : ∀ es es′ → result (es List.++ es′)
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
-- is a parameter because `Measures` has only discrete spaces. On the `ℝᵈ` of
-- `qbs` the Gaussian of a run exists, with mean `Σ x` and covariance `Σ x⊗x`
-- (`HEP.QBS.Instance.Gaussian`), but it is not a `G`: it is made from every
-- `x e`, and not proved to depend on the statistics only.
moments : (G : ℕ → ℚ^ d → Vec (ℚ^ d) d → M (ℚ^ d))
        → (∀ n x C → mass (G n x C) ≈ 1ᵂ) → Approximation d
moments {d} G G-mass = record
  { statistics = Moments d
  ; statistic  = λ x → 1 , x , outer x x
  ; law        = λ (n , x , C) → G n x C
  ; law-cong   = λ { (refl , refl , refl) f → N.refl }
  ; law-mass   = λ (n , x , C) → G-mass n x C }

------------------------------------------------------------------------
-- Blocks: products
------------------------------------------------------------------------

private
  parts : ∀ (x : ℚ^ d) (y : ℚ^ d′) → take d (x ++ y) ≡ x × drop d (x ++ y) ≡ y
  parts []      y = refl , refl
  parts (a ∷ x) y = let p , q = parts x y in cong (a ∷_) p , q

  together : ℚ^ d × ℚ^ d′ → ℚ^ (d ℕ.+ d′)
  together (x , y) = x ++ y

  ∫-together : ∀ (μ : M (ℚ^ d)) (ν : M (ℚ^ d′)) f
             → ∫ (map together (μ ⊗ ν)) f ≈ ∫ μ (λ x → ∫ ν (λ y → f (x ++ y)))
  ∫-together μ ν f = N.trans (∫-map together (μ ⊗ ν) f) (∫-⊗ μ ν _)

-- `A` for the first integrals and `B` for the others, as if independent. Nothing
-- is kept to correlate them.
infixr 5 _⊠_

_⊠_ : Approximation d → Approximation d′ → Approximation (d ℕ.+ d′)
_⊠_ {d} {d′} A B = record
  { statistics = Product.commutativeMonoid (statistics A) (statistics B)
  ; statistic  = λ x → statistic A (take d x) , statistic B (drop d x)
  ; law        = λ (s , t) → map together (law A s ⊗ law B t)
  ; law-cong   = λ { {s , t} {s′ , t′} (p , q) f →
      N.trans (∫-together (law A s) (law B t) f)
        (N.trans (∫-cong (law A s) (λ x → law-cong B q _))
          (N.trans (law-cong A p _) (N.sym (∫-together (law A s′) (law B t′) f)))) }
  ; law-mass   = λ (s , t) →
      N.trans (∫-together (law A s) (law B t) _)
        (N.trans (∫-cong (law A s) (λ _ → law-mass B t)) (law-mass A s)) }

-- What is known of a block is what `A`, or `B`, says of it alone: the other
-- blocks do not matter.
module _ (A : Approximation d) (B : Approximation d′) where

  first-block : ∀ s t → map (take d) (law (A ⊠ B) (s , t)) ≈ᴹ law A s
  first-block s t f = N.trans (∫-map (take d) (law (A ⊠ B) (s , t)) f)
    (N.trans (∫-together (law A s) (law B t) _)
      (∫-cong (law A s) (λ x →
        N.trans (∫-cong (law B t) (λ y → N.reflexive (cong f (proj₁ (parts x y)))))
                (∫-prob (law B t) (law-mass B t) (f x)))))

  other-blocks : ∀ s t → map (drop d) (law (A ⊠ B) (s , t)) ≈ᴹ law B t
  other-blocks s t f = N.trans (∫-map (drop d) (law (A ⊠ B) (s , t)) f)
    (N.trans (∫-together (law A s) (law B t) _)
      (N.trans (∫-cong (law A s) (λ x →
          ∫-cong (law B t) (λ y → N.reflexive (cong f (proj₂ (parts x y))))))
        (∫-prob (law A s) (law-mass A s) _)))

-- Each integral in a block of its own, such as `d` Gaussians on the line.
separately : Approximation 1 → ∀ d → Approximation d
separately A zero    = point 0
separately A (suc d) = A ⊠ separately A d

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

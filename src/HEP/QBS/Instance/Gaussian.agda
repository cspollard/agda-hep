{-# OPTIONS --without-K --safe --lossy-unification #-}

-- THE GAUSSIAN OF A RUN, as a measure on `ℝᵈ` from `qbs`.
--
-- The events of a run give vectors `x e ∈ ℚᵈ` (`HEP.Semantics.Integrals.against`). Let `A` be the `d × n` matrix with
-- these vectors as its columns, one per event, and `b = Σ x`, both embedded in the signed values `Sg` by the ring
-- homomorphism `ratℚ` of `qbs` (`ratℚ-0`, `ratℚ-+`, `ratℚ-*`). The Gaussian of the run is the law of `A Z + b` for
-- `Z ∼ N(0, Iₙ)`, that is `N(b, A Aᵀ)` (`Nᴬ` of `QBS.Inference.GaussVectorLaw`). Since `A Aᵀ = Σ x⊗x`, no square
-- root of a matrix is needed.
--
-- Proved: it has mass 1, mean `Σ x` and covariance `Σ x⊗x`, which are what a run of `moments` keeps. With no events it
-- is `N(0, 0)`.
--
-- NOT PROVED: that this measure depends only on `Σ x` and `Σ x⊗x` (or even not on the order of the events). That needs
-- the invariance of `N(0, I)` under rotations, which `qbs` does not have. So it is not the `G` of
-- `HEP.Stats.Approximation.moments`, which would also need a `Measures` with spaces other than discrete ones.
open import QBS.Classical using (LEM₁; lemOf)

module HEP.QBS.Instance.Gaussian (lem₁ : LEM₁) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.List.Base as List using (List; []; _∷_; length)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; _+_; _*_)
open import Data.Vec.Base using (lookup; zipWith)
import Data.Vec.Base as V
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym)

open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Continuous.RationalSigned using (module RationalSigned)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteIncl using (module SFiniteIncl)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.RandomVector using (module RandomVector)
open import QBS.Inference.GaussVectorLaw using (module GaussVectorLaw)
open import QBS.Continuous.RealAffine using (module RealAffine)

open import HEP.Semantics.Integrals using (ℚ^; Integrand; against)
open import HEP.Semantics.Run using (run)
open import HEP.QBS.Instance.GaussianSums
open import HEP.QBS.Instance.Measures lem₁ using (measures)
open import HEP.Stats.Approximation measures using (output; moments)
open import HEP.Stats.Measures using (Measures)

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A using (1#) renaming (_≈_ to _≈ᵂ_)
open Bounded A using (signedRing; ≃-trans; ≃-sym)
open SgLinAlg signedRing using (Vec; Mat; _≈V_; _≈M_; _*M_; _ᵀ)
open RationalSigned (lemOf lem₁) using (ratℚ; ratℚ-0; ratℚ-+; ratℚ-*)
open SFinite (lemOf lem₁) using (∫ᴹ; module C)
open SFiniteIncl (lemOf lem₁) using (ιPre)
open Weights (lemOf lem₁) using (constW)
open RealAffine lem₁ using (RQⁿ)
open RandomVector lem₁ using (RV; meanV; covM)
open GaussVectorLaw lem₁ using (coordT; Nᴬ; Nᴬ-mass; Nᴬ-RV; Nᴬ-mean; Nᴬ-cov)
module SR = CommutativeRing signedRing
open Image signedRing ratℚ ratℚ-0 ratℚ-+

private variable
  E Y : Set
  d   : ℕ

------------------------------------------------------------------------
-- A list of vectors
------------------------------------------------------------------------

-- A vector and a matrix of rationals, in `Sg`.
embed : ℚ^ d → Vec d
embed v i = ratℚ (lookup v i)

embedᴹ : V.Vec (ℚ^ d) d → Mat d d
embedᴹ C i k = ratℚ (lookup (lookup C i) k)

-- The matrix `A` whose columns are the vectors.
columns : (xs : List (ℚ^ d)) → Mat d (length xs)
columns xs i j = embed (List.lookup xs j) i

-- `N(Σ x, A Aᵀ)`, a probability on `ℝᵈ`.
gaussian : (xs : List (ℚ^ d)) → C.Pre (RQⁿ d)
gaussian xs = Nᴬ (columns xs) (embed (total xs))

gaussian-mass : ∀ (xs : List (ℚ^ d)) → ∫ᴹ {RQⁿ d} (ιPre {RQⁿ d} (gaussian xs)) (constW {RQⁿ d} 1#) ≈ᵂ 1#
gaussian-mass xs = Nᴬ-mass (columns xs) (embed (total xs))

-- its coordinates have second moments
gaussian-RV : ∀ (xs : List (ℚ^ d)) → RV (gaussian xs) d (coordT d)
gaussian-RV xs = Nᴬ-RV (columns xs) (embed (total xs))

gaussian-mean : ∀ (xs : List (ℚ^ d)) → meanV (gaussian xs) d (coordT d) (gaussian-RV xs) ≈V embed (total xs)
gaussian-mean xs = Nᴬ-mean (columns xs) (embed (total xs))

-- `A Aᵀ = Σ x⊗x`
columns-squares : ∀ (xs : List (ℚ^ d)) → columns xs *M (columns xs ᵀ) ≈M embedᴹ (squares xs)
columns-squares xs i k = ≃-trans
  (Σ-image (λ x → lookup x i * lookup x k) xs _
    (λ l → ≃-sym (ratℚ-* (lookup (List.lookup xs l) i) (lookup (List.lookup xs l) k))))
  (SR.reflexive (cong ratℚ (sym (squares-lookup xs i k))))

gaussian-cov : ∀ (xs : List (ℚ^ d)) → covM (gaussian xs) d (coordT d) (gaussian-RV xs) ≈M embedᴹ (squares xs)
gaussian-cov xs i k = ≃-trans (Nᴬ-cov (columns xs) (embed (total xs)) i k) (columns-squares xs i k)

------------------------------------------------------------------------
-- A run
------------------------------------------------------------------------

module _ (f : Integrand Y d) (m : E → List (ℚ × Y)) where

  vectorsOf : List E → List (ℚ^ d)
  vectorsOf = List.map (λ e → against f (m e))

  run-gaussian : List E → C.Pre (RQⁿ d)
  run-gaussian es = gaussian (vectorsOf es)

  -- The mean and covariance are the `Σ x` and `Σ x⊗x` that the run of `moments G` keeps, for any family `G`: the
  -- statistics do not depend on it, and the measure here is not `G` of them.
  module _ (G : ℕ → ℚ^ d → V.Vec (ℚ^ d) d → Measures.M measures (ℚ^ d))
           (G-mass : ∀ n x C → Measures._≈_ measures (Measures.mass measures (G n x C)) (Measures.1ᵂ measures))
           where

    private
      kept : List E → ℕ × ℚ^ d × V.Vec (ℚ^ d) d
      kept = run (output f (moments G G-mass)) m

      kept-total : ∀ es → proj₁ (proj₂ (kept es)) ≡ total (vectorsOf es)
      kept-total []       = refl
      kept-total (e ∷ es) = cong (zipWith _+_ (against f (m e))) (kept-total es)

      kept-squares : ∀ es → proj₂ (proj₂ (kept es)) ≡ squares (vectorsOf es)
      kept-squares []       = refl
      kept-squares (e ∷ es) = cong (zipWith (zipWith _+_) _) (kept-squares es)

    run-gaussian-mean : ∀ es → meanV (run-gaussian es) d (coordT d) (gaussian-RV (vectorsOf es))
                        ≈V embed (proj₁ (proj₂ (run (output f (moments G G-mass)) m es)))
    run-gaussian-mean es i = ≃-trans (gaussian-mean (vectorsOf es) i)
      (SR.reflexive (cong (λ v → ratℚ (lookup v i)) (sym (kept-total es))))

    run-gaussian-cov : ∀ es → covM (run-gaussian es) d (coordT d) (gaussian-RV (vectorsOf es))
                       ≈M embedᴹ (proj₂ (proj₂ (run (output f (moments G G-mass)) m es)))
    run-gaussian-cov es i k = ≃-trans (gaussian-cov (vectorsOf es) i k)
      (SR.reflexive (cong (λ C → ratℚ (lookup (lookup C i) k)) (sym (kept-squares es))))

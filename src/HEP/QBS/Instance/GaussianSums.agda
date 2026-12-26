{-# OPTIONS --without-K --safe #-}

-- The sums `Σ x` and `Σ x⊗x` over a list of vectors of `ℚᵈ`, entry by entry, and the image of a sum of rationals
-- under an additive map to a commutative ring. For `HEP.QBS.Instance.Gaussian`, and free of measures.
module HEP.QBS.Instance.GaussianSums where

open import Algebra.Bundles using (CommutativeMonoid; CommutativeRing)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base as List using (List; []; _∷_; foldr; length)
open import Data.Nat.Base using (ℕ)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _*_)
open import Data.Vec.Base using (Vec; lookup)
import Data.Vec.Properties as VecP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans)

open import QBS.Analysis.SgLinAlg using (module SgLinAlg)

open import HEP.Semantics.Integrals using (ℚ^; vectors; matrices; outer)

private variable
  A : Set
  d : ℕ

-- `Σ x`
total : List (ℚ^ d) → ℚ^ d
total {d} = foldr V._∙_ V.ε
  where module V = CommutativeMonoid (vectors d)

-- `Σ x⊗x`
squares : List (ℚ^ d) → Vec (ℚ^ d) d
squares {d} = foldr (λ x s → outer x x W.∙ s) W.ε
  where module W = CommutativeMonoid (matrices d)

sum : (A → ℚ) → List A → ℚ
sum g = foldr (λ x s → g x + s) 0ℚ

total-lookup : ∀ (xs : List (ℚ^ d)) i → lookup (total xs) i ≡ sum (λ x → lookup x i) xs
total-lookup []       i = VecP.lookup-replicate i 0ℚ
total-lookup (x ∷ xs) i = trans (VecP.lookup-zipWith _+_ i x (total xs))
                                (cong (lookup x i +_) (total-lookup xs i))

private
  outer-lookup : ∀ (x y : ℚ^ d) i k → lookup (lookup (outer x y) i) k ≡ lookup x i * lookup y k
  outer-lookup x y i k = trans (cong (λ v → lookup v k) (VecP.lookup-map i _ x))
                               (VecP.lookup-map k (lookup x i *_) y)

squares-lookup : ∀ (xs : List (ℚ^ d)) i k
               → lookup (lookup (squares xs) i) k ≡ sum (λ x → lookup x i * lookup x k) xs
squares-lookup {d} []       i k =
  trans (cong (λ v → lookup v k) (VecP.lookup-replicate i (CommutativeMonoid.ε (vectors d))))
        (VecP.lookup-replicate k 0ℚ)
squares-lookup {d} (x ∷ xs) i k =
  trans (cong (λ v → lookup v k)
          (VecP.lookup-zipWith (CommutativeMonoid._∙_ (vectors d)) i (outer x x) (squares xs)))
    (trans (VecP.lookup-zipWith _+_ k (lookup (outer x x) i) (lookup (squares xs) i))
      (cong₂ _+_ (outer-lookup x x i k) (squares-lookup xs i k)))

-- A sum in the ring, over the positions of a list, of the images of rationals is the image of their sum.
module Image {c ℓ} (R : CommutativeRing c ℓ) (open CommutativeRing R using (Carrier; _≈_; 0#))
  (h : ℚ → Carrier) (h-0 : h 0ℚ ≈ 0#)
  (h-+ : ∀ p q → h (p + q) ≈ CommutativeRing._+_ R (h p) (h q))
  where
  private module R = CommutativeRing R
  open SgLinAlg R using (Σ)

  Σ-image : ∀ (g : A → ℚ) (xs : List A) (F : Fin (length xs) → Carrier)
          → (∀ l → F l ≈ h (g (List.lookup xs l))) → Σ (length xs) F ≈ h (sum g xs)
  Σ-image g []       F e = R.sym h-0
  Σ-image g (x ∷ xs) F e = R.trans
    (R.+-cong (e zero) (Σ-image g xs (λ l → F (suc l)) (λ l → e (suc l))))
    (R.sym (h-+ (g x) (sum g xs)))

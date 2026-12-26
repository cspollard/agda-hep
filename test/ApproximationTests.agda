{-# OPTIONS --without-K --safe #-}

-- One event with two values in the first of two bins, another with one in each:
-- the statistics of `HEP.Stats.Approximation`, on the finite measures.
module ApproximationTests where

open import Data.Integer.Base using (+_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _/_)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Nat.Base using (ℕ)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import HEP.Semantics.Run using (run)
open import HEP.Stats.Finite using (finite)
open import HEP.Stats.Measures using (module Measures)
open import HEP.Stats.Approximation finite
open Measures finite using (ret)

private
  q : _ → ℚ
  q n = + n / 1

  bins : Integrand Bool 2
  bins b = if b then 1ℚ ∷ 0ℚ ∷ [] else 0ℚ ∷ 1ℚ ∷ []

  events : List (List (ℚ × Bool))
  events = ((q 1 , true) ∷ (q 2 , true) ∷ []) ∷ ((q 1 , true) ∷ (q 3 , false) ∷ []) ∷ []

  kept : List (ℚ × Bool) → List (ℚ × Bool)
  kept e = e

  family : ℕ → ℚ^ 2 → Vec (ℚ^ 2) 2 → Measures.M finite (ℚ^ 2)
  family n x C = ret x

-- The Dirac measure is at the bin contents.
_ : result bins (point 2) kept events ≡ ret (q 4 ∷ q 3 ∷ [])
_ = refl

-- The first event adds 3² to its bin, not 1² + 2². The second fills both bins, so
-- they are correlated: 1 · 3.
_ : run (output bins (moments family (λ _ x _ → Measures.∫-ret finite x _))) kept events
    ≡ (2 , (q 4 ∷ q 3 ∷ []) , ((q 10 ∷ q 3 ∷ []) ∷ (q 3 ∷ q 9 ∷ []) ∷ []))
_ = refl

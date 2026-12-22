{-# OPTIONS --without-K --safe #-}

-- Covariances between bins, `Σ yᵢyⱼ` over events, transform correctly under any
-- two linear maps of the bins (`docs/Categories.md` §2.5). The theorem is
-- `HEP.Semantics.Counters.Cov.cov-lin`; here it is used on two events.
module CovarianceTests where

open import Data.List.Base using (List; []; _∷_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _*_; -_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import HEP.DSL.Types using (fromℕℚ)
open import HEP.Semantics.Counters using (module Cov; Σ-syntax)

private
  data Ev : Set where
    both one : Ev

  data Bin : Set where
    low high : Bin

  y : Ev → Bin → ℚ
  y both _    = 1ℚ
  y one  low  = 1ℚ
  y one  high = 0ℚ

  open Cov y

  es : List Ev
  es = both ∷ one ∷ []

  bins : List Bin
  bins = low ∷ high ∷ []

  total difference : Bin → ℚ
  total _         = 1ℚ
  difference low  = 1ℚ
  difference high = - 1ℚ

-- The variance of the total, and its covariance with the difference.
_ : Σ[ e ← es ] (lin bins total e * lin bins total e)
    ≡ Σ[ i ← bins ] Σ[ j ← bins ] ((total i * total j) * cov es i j)
_ = cov-lin es bins total total

_ : Σ[ e ← es ] (lin bins total e * lin bins total e) ≡ fromℕℚ 5
_ = refl

_ : Σ[ e ← es ] (lin bins total e * lin bins difference e)
    ≡ Σ[ i ← bins ] Σ[ j ← bins ] ((total i * difference j) * cov es i j)
_ = cov-lin es bins total difference

_ : Σ[ e ← es ] (lin bins total e * lin bins difference e) ≡ 1ℚ
_ = refl

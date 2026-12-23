{-# OPTIONS --without-K --safe #-}

-- The records an analysis is read into: a fill of a histogram, and a row of a
-- cutflow. The specification (`HEP.Semantics.Specification`) and the evaluators
-- both use them.
module HEP.Semantics.Output where

open import Data.Bool.Base using (Bool; if_then_else_)
open import Data.List.Base using (applyUpTo; filterᵇ; length)
open import Data.Maybe.Base using (Maybe)
open import Data.Nat.Base using (ℕ; suc; _∸_)
open import Data.Rational.Base using (ℚ; _*_; _-_; _≤ᵇ_)
open import Data.String.Base using (String)

open import HEP.DSL.Types
open import HEP.DSL.Variations using (Universe)

-- Reference binning. The compiled kernels mirror it (`HEP.MLIR.Sig`), but
-- work in `f64`, so values very close to an edge may differ:
-- the number of interior edges at or below `x`.
binOf : Axis → ℚ → ℕ
binOf (mkAxis n lo hi) x =
  if toℚ hi ≤ᵇ toℚ lo
  then 0
  else length (filterᵇ edgeBelow (applyUpTo suc (n ∸ 1)))
  where
    edgeBelow : ℕ → Bool
    edgeBelow k = fromℕℚ k * (toℚ hi - toℚ lo) ≤ᵇ (x - toℚ lo) * fromℕℚ n

-- A single histogram fill.
record FillRecord : Set where
  constructor mkFill
  field
    histPath : String
    varId    : Maybe ℕ
    fillAxis : Axis
    value    : ℚ
    fillWgt  : ℚ

open FillRecord public

-- Pass/fail weighted and unweighted counts at one cut, in one universe.
record CutEntry : Set where
  constructor mkCutEntry
  field
    cutVar  : Universe
    cutPath : String    -- channel path
    cutName : String    -- the name the analysis gives the row
    passN   : ℕ
    failN   : ℕ
    passW   : ℚ
    failW   : ℚ

open CutEntry public

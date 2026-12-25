{-# OPTIONS --without-K --safe #-}

-- The records an analysis is read into: a fill of a histogram, and a row of a
-- cutflow. The specification (`HEP.Semantics.Specification`) and the evaluators
-- both use them.
--
-- What one leaf records on a row (`payloadˡ`) is here. A record adds the channel
-- path and the weight, in the same way for every leaf.
module HEP.Semantics.Output where

open import Data.Bool.Base using (Bool; if_then_else_)
open import Data.List.Base
  using (List; []; _∷_; [_]; map; foldl; applyUpTo; filterᵇ; length)
open import Data.Product.Base using (_×_; _,_)
open import Data.Maybe.Base using (Maybe)
open import Data.Nat.Base using (ℕ; suc; _∸_)
open import Data.Rational.Base using (ℚ; _*_; _-_; _≤ᵇ_)
open import Data.String.Base using (String)

open import HEP.DSL.Param using (Param)
open import HEP.DSL.Types
open import HEP.DSL.Variations using (Universe)
open import HEP.DSL.Generators using (Leaf; histᵍ; tallyᵍ)
open import HEP.Semantics.Expr using (evalExpr)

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
    varId    : Maybe Param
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

------------------------------------------------------------------------
-- What a leaf records
------------------------------------------------------------------------

-- A fill of a histogram, or a tick of a cutflow row, by name.
data Payload : Set where
  fillᵖ : (name : String) → Axis → (value : ℚ) → Payload
  tickᵖ : (name : String) → (passed : Bool) → Payload

payloadˡ : ∀ {Γ} → Universe → Leaf Γ → Row Γ → List Payload
payloadˡ u (histᵍ n x e) r = [ fillᵖ n x (evalExpr u r e) ]
payloadˡ u (tallyᵍ n c)  r = [ tickᵖ n (evalExpr u r c) ]

data Record : Set where
  filled : List String → String → Axis → (value weight : ℚ) → Record
  ticked : List String → String → (passed : Bool) → (weight : ℚ) → Record

place : List String → ℚ → Payload → Record
place p w (fillᵖ n x v) = filled p n x v w
place p w (tickᵖ n q)   = ticked p n q w

records : ∀ {Γ} → Universe → Leaf Γ → List String × ℚ → Row Γ → List Record
records u l (p , w) r = map (place p w) (payloadˡ u l r)

-- A channel path, joined.
at : List String → String
at = foldl joinPath ""

-- The fill a record is, if it is one, in the universe it was computed in.
fills : Universe → Record → List FillRecord
fills u (filled p n x v w) = [ mkFill (joinPath (at p) n) u x v w ]
fills u (ticked _ _ _ _)   = []

{-# OPTIONS --without-K --safe #-}

-- The records an analysis is read into: a value kept under a name, with a
-- weight. The bag of the values of one name is what its output is a function of
-- (`HEP.Semantics.Run`). The specification (`HEP.Semantics.Specification`) and
-- the evaluators both use them.
--
-- A record also carries which output the value was kept for (`Outputˢ`), so a
-- histogram fill and a cutflow tick are patterns (`filled`, `ticked`).
--
-- What one leaf records on a row (`payloadˡ`) is here. A record adds the channel
-- path and the weight, in the same way for every leaf.
module HEP.Semantics.Output where

open import Data.Bool.Base using (Bool; if_then_else_)
open import Data.List.Base
  using (List; []; _∷_; [_]; map; foldl; applyUpTo; filterᵇ; length)
open import Data.Product.Base using (_×_; _,_)
open import Data.Nat.Base using (ℕ; suc; _∸_)
open import Data.Rational.Base using (ℚ; _*_; _-_; _≤ᵇ_)
open import Data.String.Base using (String)

open import HEP.DSL.Types
open import HEP.DSL.Point using (Point)
open import HEP.DSL.Generators using (Leaf; observeᵍ)
open import HEP.DSL.Output using (Outputˢ; histᵒ; tallyᵒ; foldᵒ)
open import HEP.Semantics.Expr using (evalExprs)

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
    varId    : Point
    fillAxis : Axis
    value    : ℚ
    fillWgt  : ℚ

open FillRecord public

-- Pass/fail weighted and unweighted counts at one cut, at one point.
record CutEntry : Set where
  constructor mkCutEntry
  field
    cutVar  : Point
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

-- A name, the output, and the values.
data Payload : Set where
  keptᵖ : (name : String) → ∀ {ys} → Outputˢ ys → ORow ys → Payload

-- A fill of a histogram, a tick of a cutflow row, and a value for a written
-- output.
pattern fillᵖ n x v  = keptᵖ n (histᵒ x) (v ∷ [])
pattern tickᵖ n q    = keptᵖ n tallyᵒ (q ∷ [])
pattern notedᵖ n W y = keptᵖ n (foldᵒ W) y

payloadˡ : ∀ {Γ} → Point → Leaf Γ → Row Γ → List Payload
payloadˡ u (observeᵍ n o es) r = [ keptᵖ n o (evalExprs u r es) ]

data Record : Set where
  keptʳ : List String → String → ∀ {ys} → Outputˢ ys → ORow ys → (weight : ℚ) → Record

pattern filled p n x v w  = keptʳ p n (histᵒ x) (v ∷ []) w
pattern ticked p n q w    = keptʳ p n tallyᵒ (q ∷ []) w
pattern noted p n W y w   = keptʳ p n (foldᵒ W) y w

place : List String → ℚ → Payload → Record
place p w (keptᵖ n o y) = keptʳ p n o y w

records : ∀ {Γ} → Point → Leaf Γ → List String × ℚ → Row Γ → List Record
records u l (p , w) r = map (place p w) (payloadˡ u l r)

-- A channel path, joined.
at : List String → String
at = foldl joinPath ""

-- The fill a record is, if it is one, at the point it was computed in.
fills : Point → Record → List FillRecord
fills u (filled p n x v w) = [ mkFill (joinPath (at p) n) u x v w ]
fills u (ticked _ _ _ _)   = []
fills u (noted _ _ _ _ _)  = []

{-# OPTIONS --without-K --safe #-}

-- WHICH INTEGRALS ARE WANTED, AND HOW THEY ARE KNOWN. The leaves of an analysis
-- keep values under names. A *declaration* says which integrals of those values
-- an analysis is for, and what is kept to know their uncertainty. It is part of
-- the definition of the analysis.
--
-- A declaration is a list of blocks. In a block, integrals may be correlated.
-- Between two blocks the covariance is *set to zero*, and is not tracked: a
-- choice of the analyser, since blocks share events and it is not zero in
-- general. So the covariance matrix is block diagonal, and as each block is a sum
-- of squares, it is one of a distribution whatever the blocks are.
--
--   correlated (bins nominal "pt" x ∷ bins (jes at up) "pt" x ∷ [])   one block
--   apart gaussian                                                    N × 1D
--
-- A family says which distribution stands for the integrals of a block. The type
-- of families is a parameter: `Family` has those meant for kernels, and
-- `HEP.Stats.Blocks` gives any type of families its meaning.
--
-- An integral in two blocks is two coordinates, treated as independent.
module HEP.DSL.Blocks where

open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.String.Base using (String)

open import HEP.DSL.Types
open import HEP.DSL.Expr
open import HEP.DSL.Output using (nums; Cells; inOne; inBins; Observable)
open import HEP.DSL.Point using (Point)

-- Integrals of the values with fields `ys` kept under the path `name` at the
-- point `pt`: for each cell and each component, `∫ 1[y in cell] · integrand y`.
-- The integrand reads numbers `inputs` that are the same for every event.
record Integrals (inputs : Fields) : Set where
  constructor integrals
  field
    pt         : Point
    name       : String
    {ys}       : Fields
    cells      : Cells ys
    {parts}    : List String
    integrand  : Exprs (vars ys ++ vars inputs) (nums parts)

open Integrals public

-- The bins of a histogram.
bins : ∀ {inputs} → Point → String → Axis → Integrals inputs
bins u h x = record
  { pt = u ; name = h ; ys = Observable ; cells = inBins x (col here)
  ; integrand = "sumw" ≔ litN 1 ⨾ done }

record Block (F : Set) (inputs : Fields) : Set where
  constructor block
  field
    family  : F
    members : List (Integrals inputs)

open Block public

Declaration : Set → Fields → Set
Declaration F inputs = List (Block F inputs)

data Family : Set where
  -- The estimate alone: every covariance in the block is zero too.
  point    : Family
  -- With the full covariance matrix, `d²` numbers for `d` integrals.
  gaussian : Family
  -- Each integral in a block of its own.
  apart    : Family → Family

exact correlated independent : ∀ {inputs} → List (Integrals inputs) → Block Family inputs
exact       = block point
correlated  = block gaussian
independent = block (apart gaussian)

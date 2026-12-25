{-# OPTIONS --without-K --safe #-}

-- An input with more objects than the schema allows: what is read of it, and how
-- many events that changes. (That the kernels do the same is `HEP.MLIR.KernelSpec`
-- and `HEP.MLIR.Truncated`, and tested by `make rt-test`.)
module TruncationTests where

open import Data.Bool.Base using (true; false)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (1ℚ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Collection using (Coll; select; from; countIn; sumIn)
open import HEP.DSL.Notation using (_≥_)
open import HEP.DSL.Point using (nominal)
open import HEP.Backend.Eval using (FillRecord; mkFill; evalStream)
open import HEP.Examples.Jets using (JetFields; jet; countAxis; htAxis)
open import HEP.MLIR.Truncated using (counted)
open import HEP.Semantics.Truncation

private
  Two : Schema
  Two = "jets" ∶* JetFields atMost 2 ∷ "muons" ∶* (("pt" , num) ∷ []) atMost 1 ∷ []

  μ : ℕ → ORow (("pt" , num) ∷ [])
  μ pt = fromℕℚ pt ∷ []

  -- The third jet is the only hard one.
  soft : RawEvent Two
  soft = mkRaw 1ℚ ((jet 10 true ∷ jet 20 false ∷ jet 100 true ∷ []) ∷ (μ 5 ∷ []) ∷ [])

  -- As many jets as there may be, and too many muons.
  full : RawEvent Two
  full = mkRaw 1ℚ ((jet 60 true ∷ jet 20 false ∷ []) ∷ (μ 5 ∷ μ 6 ∷ []) ∷ [])

  none : RawEvent Two
  none = mkRaw 1ℚ ([] ∷ [] ∷ [])

  input : List (RawEvent Two)
  input = soft ∷ full ∷ none ∷ []

  hard : Coll Two (("pt" , num) ∷ [])
  hard = select "jets" (# "pt" ≥ litN 50) ("pt" ≔ # "pt" ⨾ done)

  found : ℕ → FillRecord
  found n = mkFill "n" nominal countAxis (fromℕℚ n) 1ℚ

  -- The selection is of the first two jets, so the first event has no hard jet.
  _ : evalStream (hist1D "n" countAxis (countIn hard)) (map truncate input)
      ≡ found 0 ∷ found 1 ∷ found 0 ∷ []
  _ = refl

  _ : evalStream (hist1D "ht" htAxis (sumIn (from "jets") (# "pt"))) (map truncate (soft ∷ []))
      ≡ mkFill "ht" nominal htAxis (fromℕℚ 30) (fromℕℚ 1) ∷ []
  _ = refl

  _ : map (λ c → truncatedOf c input) (collections Two) ≡ 1 ∷ 1 ∷ []
  _ = refl

  _ : counted Two ≡ ("jets" , 2) ∷ ("muons" , 1) ∷ []
  _ = refl

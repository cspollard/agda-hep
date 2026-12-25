{-# OPTIONS --without-K --safe #-}

-- The bridge to the effects of `docs/Categories.md` (`HEP.Semantics.Bridge`) on
-- concrete events: a plain step as an arrow of `Sim`, and as the map of `𝕄`.
module BridgeTests where

open import Data.Bool.Base using (true; false)
open import Data.List.Base using (List; []; _∷_; [_])
open import Data.Maybe.Base using (nothing; just)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Step
open import HEP.Examples.Toy
open import HEP.Semantics.Bridge

private
  q : ℕ → ℚ
  q = fromℕℚ

  step : Step Toy Toy
  step = whereˢ (# "pass_trig") ⨾ weighˢ "id" (litN 3)

-- A passing event is multiplied by the weight.
_ : kept (simStep step (row (toyEvent 1 40 3 true false)) nothing)
    ≡ [ ([] , q 3) , row (toyEvent 1 40 3 true false) ]
_ = refl

-- A failing one has no row.
_ : kept (simStep step (row (toyEvent 1 40 3 false false)) nothing) ≡ []
_ = refl

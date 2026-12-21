{-# OPTIONS --without-K --safe #-}

-- The core and its reducers on concrete events. The general statements are in
-- `HEP.Semantics.Core`; these check that the outputs are what one expects.
module CoreTests where

open import Data.Bool.Base using (true; false)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Product.Base using (proj₁)
open import Data.Maybe.Base using (nothing)
open import Data.Nat.Base using (ℕ)
open import Data.Rational.Base using (ℚ; 0ℚ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import HEP.DSL.Types
open import HEP.DSL.Analysis using (channel)
open import HEP.Backend.Plan using (planOf; planHists)
open import HEP.Examples.Toy
open import HEP.Category.Fold using (mkMoments)
open import HEP.Core.Reducer
open import HEP.Core.Program
open import HEP.Core.Elaborate

private
  q : ℕ → ℚ
  q = fromℕℚ

  -- A barrel event of weight 1 and an endcap event of weight 2.
  events : List (Event Toy)
  events = toyEvent 1 40 3 true true ∷ toyEvent 2 50 2 true false ∷ []

  out : List Emission
  out = runStream nothing (elaborate demoAnalysis) events

-- Both `condSF` arms fill `signal/pt`; bin 4 holds the barrel event, with
-- weight 1·2, and bin 5 the endcap one, with weight 2·3.
_ : histState "signal/pt" 4 out ≡ mkMoments (q 2) (q 4) (q 80)
_ = refl

_ : histState "signal/pt" 5 out ≡ mkMoments (q 6) (q 36) (q 300)
_ = refl

-- Row 0 is the channel cut, row 1 the barrel/endcap branch.
_ : cutState 0 out ≡ mkCounts 2 0 (q 3) 0ℚ
_ = refl

_ : cutState 1 out ≡ mkCounts 1 1 (q 1) (q 2)
_ = refl

_ : cutState 2 out ≡ mkCounts 0 0 0ℚ 0ℚ
_ = refl

-- An empty channel name is still a path segment, in the plan as in the
-- evaluator: the plan reads its histograms off the elaborated program.
_ : map proj₁ (planHists (planOf {Toy} (channel "a" (channel "" ptH))))
  ≡ "a//pt" ∷ []
_ = refl

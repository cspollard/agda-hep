{-# OPTIONS --without-K --safe #-}

-- Collections: what the evaluator and cutflow say for them.
module JetTests where

open import Data.List.Base using (List; []; _∷_; map; take; filterᵇ; head; drop)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_; proj₁)
open import Data.Rational.Base using (ℚ)
open import Data.String.Base using (String)
import Data.String.Properties as StrP
open import Relation.Nullary.Decidable.Core using (does)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Show using (showExpr)
open import HEP.DSL.Variations using (variations)
open import HEP.Backend.Eval
open import HEP.Backend.Cutflow
open import HEP.Examples.Jets

private
  q : ℕ → ℚ
  q = fromℕℚ

  summary : List FillRecord → List (String × Maybe Param × ℚ × ℚ)
  summary = map (λ f → histPath f , varId f , value f , fillWgt f)

  one : ℕ → List (Event Jets)
  one n = take 1 (drop n jetEvents)

_ : showExpr nTags
    ≡ "fold(jets; x = (btag ? 1.0 : 0.0), ; s = 0.0, ; s = (s + x), ; s)"
_ = refl

_ : variations jetAnalysis ≡ jes ∷ []
_ = refl

-- Jets of 60 (tagged) and 30: 90 GeV of jets fails the cut; scaled up 25% it passes. `hard` keeps jets at
-- least as hard as `met` (scaled), and sums their unscaled `pt`.
_ : summary (evalStream jetAnalysis (one 0))
    ≡ ("all/met" , nothing , q 40 , q 1)
    ∷ ("obj/lead" , nothing , q 60 , q 1)
    ∷ ("obj/second" , nothing , q 30 , q 1)
    ∷ ("obj/leadtag" , nothing , q 60 , q 1)
    ∷ ("combo/taght" , nothing , q 60 , q 1)
    ∷ ("combo/gap" , nothing , q 30 , q 1)
    ∷ ("combo/three" , nothing , q 3 , q 1)
    ∷ ("jet/pt" , nothing , q 60 , q 2)
    ∷ ("jet/hard" , nothing , q 60 , q 4)
    ∷ ("jet/pt" , nothing , q 30 , q 2)
    ∷ ("rel/big" , nothing , q 60 , q 1)
    ∷ ("rel/ht" , nothing , q 90 , q 1)
    ∷ ("rel/big" , nothing , q 30 , q 1)
    ∷ ("rel/ht" , nothing , q 90 , q 1)
    ∷ ("sel/ht" , just jes , toℚ (dec 1125 1) , q 1)
    ∷ ("sel/njets" , just jes , q 2 , q 1)
    ∷ ("sel/hard" , just jes , q 60 , q 2)
    ∷ ("all/met" , just jes , q 40 , q 1)
    ∷ ("obj/lead" , just jes , q 75 , q 1)
    ∷ ("obj/second" , just jes , toℚ (dec 375 1) , q 1)
    ∷ ("obj/leadtag" , just jes , q 60 , q 1)
    ∷ ("obj/nhard" , just jes , q 2 , q 1)
    ∷ ("combo/taght" , just jes , q 60 , q 1)
    ∷ ("combo/gap" , just jes , toℚ (dec 375 1) , q 1)
    ∷ ("combo/three" , just jes , q 3 , q 1)
    ∷ ("jet/pt" , just jes , q 75 , q 2)
    ∷ ("jet/hard" , just jes , q 60 , q 4)
    ∷ ("jet/pt" , just jes , toℚ (dec 375 1) , q 2)
    -- With `ht` up at 112.5 the second jet, at 30, drops below 0.3 of it.
    ∷ ("rel/big" , just jes , q 60 , q 1)
    ∷ ("rel/ht" , just jes , toℚ (dec 1125 1) , q 1)
    ∷ ("rel/ht" , just jes , toℚ (dec 1125 1) , q 1)
    ∷ []
_ = refl

-- No jets: the sum is zero, `anyOf` is false and `allOf` true.
_ : summary (evalStream jetAnalysis (one 1))
    ≡ ("all/met" , nothing , q 20 , q 1) ∷ ("obj/nhard" , nothing , q 0 , q 1)
    ∷ ("combo/taght" , nothing , q 0 , q 1) ∷ ("combo/gap" , nothing , q 0 , q 1)
    ∷ ("combo/three" , nothing , q 3 , q 1)
    ∷ ("all/met" , just jes , q 20 , q 1) ∷ ("obj/nhard" , just jes , q 0 , q 1)
    ∷ ("combo/taght" , just jes , q 0 , q 1) ∷ ("combo/gap" , just jes , q 0 , q 1)
    ∷ ("combo/three" , just jes , q 3 , q 1) ∷ []
_ = refl

-- A cut inside `forEach` counts jets: of the two, one is at least as hard as
-- `met`, both nominally and with their `pt` scaled up.
_ : map (λ c → cutVar c , passN c , failN c)
        (filterᵇ (λ c → does (cutPath c StrP.≟ "jet"))
                 (cutflowStream jetAnalysis (one 0)))
    ≡ (nothing , 1 , 0) ∷ (nothing , 1 , 1)
    ∷ (just jes , 1 , 0) ∷ (just jes , 1 , 1) ∷ []
_ = refl


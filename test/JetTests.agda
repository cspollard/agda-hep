{-# OPTIONS --without-K --safe #-}

-- Collections: what the evaluator and cutflow say for them.
module JetTests where

open import Data.List.Base using (List; []; _∷_; map; take; filterᵇ; head; drop)
open import Data.Maybe.Base using (Maybe)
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

  summary : List FillRecord → List (String × Point × ℚ × ℚ)
  summary = map (λ f → histPath f , varId f , value f , fillWgt f)

  one : ℕ → List (Event Jets)
  one n = take 1 (drop n jetEvents)

_ : showExpr nTags
    ≡ "fold(jets; x = (btag ? 1.0 : 0.0), ; s = 0.0, ; s = (s + x), ; s)"
_ = refl

_ : variations jetAnalysis ≡ (jes , up) ∷ []
_ = refl

-- Jets of 60 (tagged) and 30: 90 GeV of jets fails the cut; scaled up 25% it passes. `hard` keeps jets at
-- least as hard as `met` (scaled), and sums their unscaled `pt`.
_ : summary (evalStream jetAnalysis (one 0))
    ≡ ("all/met" , nominal , q 40 , q 1)
    ∷ ("obj/lead" , nominal , q 60 , q 1)
    ∷ ("obj/second" , nominal , q 30 , q 1)
    ∷ ("obj/leadtag" , nominal , q 60 , q 1)
    ∷ ("combo/taght" , nominal , q 60 , q 1)
    ∷ ("combo/gap" , nominal , q 30 , q 1)
    ∷ ("combo/three" , nominal , q 3 , q 1)
    ∷ ("jet/pt" , nominal , q 60 , q 2)
    ∷ ("jet/hard" , nominal , q 60 , q 4)
    ∷ ("jet/pt" , nominal , q 30 , q 2)
    ∷ ("rel/big" , nominal , q 60 , q 1)
    ∷ ("rel/ht" , nominal , q 90 , q 1)
    ∷ ("rel/big" , nominal , q 30 , q 1)
    ∷ ("rel/ht" , nominal , q 90 , q 1)
    ∷ ("sel/ht" , jes at up , toℚ (dec 1125 1) , q 1)
    ∷ ("sel/njets" , jes at up , q 2 , q 1)
    ∷ ("sel/hard" , jes at up , q 60 , q 2)
    ∷ ("all/met" , jes at up , q 40 , q 1)
    ∷ ("obj/lead" , jes at up , q 75 , q 1)
    ∷ ("obj/second" , jes at up , toℚ (dec 375 1) , q 1)
    ∷ ("obj/leadtag" , jes at up , q 60 , q 1)
    ∷ ("obj/nhard" , jes at up , q 2 , q 1)
    ∷ ("combo/taght" , jes at up , q 60 , q 1)
    ∷ ("combo/gap" , jes at up , toℚ (dec 375 1) , q 1)
    ∷ ("combo/three" , jes at up , q 3 , q 1)
    ∷ ("jet/pt" , jes at up , q 75 , q 2)
    ∷ ("jet/hard" , jes at up , q 60 , q 4)
    ∷ ("jet/pt" , jes at up , toℚ (dec 375 1) , q 2)
    -- With `ht` up at 112.5 the second jet, at 30, drops below 0.3 of it.
    ∷ ("rel/big" , jes at up , q 60 , q 1)
    ∷ ("rel/ht" , jes at up , toℚ (dec 1125 1) , q 1)
    ∷ ("rel/ht" , jes at up , toℚ (dec 1125 1) , q 1)
    ∷ []
_ = refl

-- No jets: the sum is zero, `anyOf` is false and `allOf` true.
_ : summary (evalStream jetAnalysis (one 1))
    ≡ ("all/met" , nominal , q 20 , q 1) ∷ ("obj/nhard" , nominal , q 0 , q 1)
    ∷ ("combo/taght" , nominal , q 0 , q 1) ∷ ("combo/gap" , nominal , q 0 , q 1)
    ∷ ("combo/three" , nominal , q 3 , q 1)
    ∷ ("all/met" , jes at up , q 20 , q 1) ∷ ("obj/nhard" , jes at up , q 0 , q 1)
    ∷ ("combo/taght" , jes at up , q 0 , q 1) ∷ ("combo/gap" , jes at up , q 0 , q 1)
    ∷ ("combo/three" , jes at up , q 3 , q 1) ∷ []
_ = refl

-- A cut inside `forEach` counts jets: of the two, one is at least as hard as
-- `met`, both nominally and with their `pt` scaled up.
_ : map (λ c → cutVar c , passN c , failN c)
        (filterᵇ (λ c → does (cutPath c StrP.≟ "jet"))
                 (cutflowStream jetAnalysis (one 0)))
    ≡ (nominal , 1 , 0) ∷ (nominal , 1 , 1)
    ∷ (jes at up , 1 , 0) ∷ (jes at up , 1 , 1) ∷ []
_ = refl


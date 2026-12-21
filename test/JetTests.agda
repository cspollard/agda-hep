{-# OPTIONS --without-K --safe #-}

-- Collections: what the reference evaluator and cutflow say for them.
module JetTests where

open import Data.List.Base using (List; []; _∷_; map; take; filterᵇ; head; drop)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_; proj₁)
open import Data.Rational.Base using (ℚ)
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Show using (showExpr)
open import HEP.DSL.Variations using (variations)
open import HEP.Backend.Eval
open import HEP.Examples.Jets

private
  q : ℕ → ℚ
  q = fromℕℚ

  summary : List FillRecord → List (String × Maybe ℕ × ℚ × ℚ)
  summary = map (λ f → histPath f , varId f , value f , fillWgt f)

  one : ℕ → List (Event Jets)
  one n = take 1 (drop n jetEvents)

_ : showExpr nTags ≡ "sum(jets, (btag ? 1.0 : 0.0))"
_ = refl

_ : variations jetAnalysis ≡ 1 ∷ []
_ = refl

-- 90 GeV of jets fails the cut; scaled up 25% it passes. `hard` keeps jets at
-- least as hard as `met` (scaled), and sums their unscaled `pt`.
_ : summary (evalStream jetAnalysis (one 0))
    ≡ ("all/met" , nothing , q 40 , q 1)
    ∷ ("sel/ht" , just 1 , toℚ (dec 1125 1) , q 1)
    ∷ ("sel/njets" , just 1 , q 2 , q 1)
    ∷ ("sel/hard" , just 1 , q 60 , q 2)
    ∷ ("all/met" , just 1 , q 40 , q 1)
    ∷ []
_ = refl

-- No jets: the sum is zero and nothing passes.
_ : summary (evalStream jetAnalysis (one 1))
    ≡ ("all/met" , nothing , q 20 , q 1) ∷ ("all/met" , just 1 , q 20 , q 1) ∷ []
_ = refl

{-# OPTIONS --without-K --safe #-}

-- The translation into the design of `docs/Categories.md`
-- (`HEP.Semantics.Bridge`) on concrete events, and the example where squaring
-- per fill and per event differ.
module BridgeTests where

open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_; map; concatMap; applyUpTo; length; take; drop)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (just; nothing)
open import Data.Nat.Base using (ℕ; z≤n; s≤s)
open import Data.Product.Base using (_,_; proj₁)
open import Data.Rational.Base using (ℚ; 0ℚ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Step
open import HEP.DSL.Variations using (Universe; universes; variations)
open import HEP.Backend.Eval
open import HEP.Backend.Cutflow
open import HEP.Examples.Toy
open import HEP.Examples.Jets
open import HEP.Semantics.Core using (rows)
open import HEP.Semantics.Bridge
open import HEP.Semantics.Bridge.Instances
open import HEP.Core.Reducer
open import HEP.Core.Program using (runStream; histState)
open import HEP.Core.Elaborate using (elaborate)
open import HEP.Category.Fold using (BinMoments)

private
  q : ℕ → ℚ
  q = fromℕℚ

------------------------------------------------------------------------
-- Fills
------------------------------------------------------------------------

_ : concatMap (λ e → concatMap (λ u → fillsOf demoAnalysis u e)
                               (universes (variations demoAnalysis))) demoEvents
    ≡ evalStream demoAnalysis demoEvents
_ = refl

_ : concatMap (λ e → concatMap (λ u → fillsOf jetAnalysis u e)
                               (universes (variations jetAnalysis))) jetEvents
    ≡ evalStream jetAnalysis jetEvents
_ = refl

-- A failed event fills nothing.
_ : Fill.see (Fill.translate jetAnalysis) "" 0 (point (q 3) nothing) nothing ≡ []
_ = refl

------------------------------------------------------------------------
-- Cutflow rows
------------------------------------------------------------------------

_ : blocks (length (cutSites "" jetAnalysis)) (universes (variations jetAnalysis))
      (λ u k → Reducer._∙_ countsR
                 (cutOf jetAnalysis u (jetEvent 1 40 ((60 , true) ∷ (30 , false) ∷ []) true) k)
                 (cutOf jetAnalysis u (jetEvent 1 20 [] true) k))
    ≡ rows (cutflowStream jetAnalysis (take 2 jetEvents))
_ = refl

-- Row 0 of the toy analysis on a passing and on a failing event.
_ : cutOf demoAnalysis nothing (toyEvent 2 40 3 true true) 0 ≡ mkCounts 1 0 (q 2) 0ℚ
_ = refl

_ : cutOf demoAnalysis nothing (toyEvent 2 10 3 true true) 0 ≡ mkCounts 0 1 0ℚ (q 2)
_ = refl

-- Row 1 is behind it, so the failing event is not counted there.
_ : cutOf demoAnalysis nothing (toyEvent 2 10 3 true true) 1 ≡ mkCounts 0 0 0ℚ 0ℚ
_ = refl

------------------------------------------------------------------------
-- Counted steps
------------------------------------------------------------------------

private
  step : Step Toy Toy
  step = cut (# "pass_trig") ⨾ scaleBy 0 (litN 2) ⨾ cut (ge (# "pt") (litN 25))

  plainStep : NoEnter step
  plainStep = count (keep (weigh (count (keep nil))))

  -- Both sides of `meaning-via`, computed: two cutflow rows from `step` and one
  -- from the analysis after it.
  after : Analysis Toy
  after = when (# "is_barrel") ptH

  module C = Cut

  _ : C.sites (C.translate (via step after)) ≡ 3
  _ = refl

  _ : applyUpTo (C.see (C.translate (via step after)) "" 0
                       (point (q 1) (just (row (toyEvent 1 40 3 true false)))) nothing) 3
      ≡ applyUpTo (C.see (C.apply (C.meaning step plainStep) (C.translate after)) "" 0
                       (point (q 1) (just (row (toyEvent 1 40 3 true false)))) nothing) 3
  _ = refl

  _ : applyUpTo (C.see (C.apply (C.meaning step plainStep) (C.translate after)) "" 0
                       (point (q 1) (just (row (toyEvent 1 40 3 true false)))) nothing) 3
      ≡ mkCounts 1 0 (q 1) 0ℚ ∷ mkCounts 1 0 (q 2) 0ℚ ∷ mkCounts 0 1 0ℚ (q 2) ∷ []
  _ = refl

------------------------------------------------------------------------
-- Yields and variances
------------------------------------------------------------------------

-- One event of weight 1 with two jets in the same bin. The core squares each
-- fill and gets 2; per event, `y = 2` and the variance is 4.
private
  njet : Analysis Jets
  njet = forEach "jets" (hist1D "pt" htAxis (# "pt"))

  two : List (Event Jets)
  two = jetEvent 1 40 ((60 , true) ∷ (70 , false) ∷ []) true ∷ []

  module B = Bin (inHist "pt" 2)

_ : B.yield njet nothing (jetEvent 1 40 ((60 , true) ∷ (70 , false) ∷ []) true) ≡ q 2
_ = refl

_ : B.perEvent njet nothing two ≡ q 4
_ = refl

_ : B.perFill njet nothing two ≡ q 2
_ = refl

_ : BinMoments.sumw2 (histState "pt" 2 (runStream nothing (elaborate njet) two)) ≡ q 2
_ = refl

_ : BinMoments.sumw (histState "pt" 2 (runStream nothing (elaborate njet) two)) ≡ q 2
_ = refl

-- The toy analysis fills `signal/pt` from two exclusive arms, so at most once
-- per event, and the two variances agree.
private
  some : List (Event Toy)
  some = toyEvent 2 40 3 true true ∷ toyEvent 3 40 2 true false ∷ []

_ : Bin.perEvent (inHist "signal/pt" 4) demoAnalysis nothing some
    ≡ BinMoments.sumw2
        (histState "signal/pt" 4 (runStream nothing (elaborate demoAnalysis) some))
_ = variance-one-fill demoAnalysis nothing "signal/pt" 4 some (s≤s z≤n ∷ s≤s z≤n ∷ [])

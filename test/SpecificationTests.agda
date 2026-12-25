{-# OPTIONS --without-K --safe #-}

-- The specification (`HEP.Semantics.Specification`) of small analyses on
-- concrete events: fills, histogram bins, cutflows (of some events and of none),
-- variations, counted steps, and the example where squaring per fill and per
-- event differ. (`meaning` is opaque, so these checks unfold it.)
module SpecificationTests where

open import Data.Bool.Base using (true; false)
open import Data.List.Base using (List; []; _∷_; [_]; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Nat.Base using (ℕ; z≤n; s≤s)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Arrow
open import HEP.DSL.Step
open import HEP.Backend.Eval
open import HEP.Backend.Cutflow
open import HEP.Examples.Toy
open import HEP.Examples.Jets
open import HEP.Semantics.Meaning
open import HEP.Semantics.Specification hiding (at)  -- `_at_` makes points
open import HEP.Semantics.Step using (recorded; rows)
open import HEP.Semantics.Observe using (module Output)
open import HEP.Semantics.Yields
open import HEP.Core.Program using (runStream; histState)
open import HEP.Core.Elaborate using (elaborate)
open import HEP.Category.Fold using (BinMoments; mkMoments)

private
  q : ℕ → ℚ
  q = fromℕℚ

  two : List (Event Jets)
  two = jetEvent 1 40 ((60 , true) ∷ (70 , false) ∷ []) true ∷ []

------------------------------------------------------------------------
-- Fills and bins
------------------------------------------------------------------------

private
  njet : Analysis Jets
  njet = forEach "jets" (hist1D "pt" htAxis (# "pt"))

opaque
  unfolding meaning

  -- The evaluator, computed, and the specification, computed.
  _ : streamFills demoAnalysis demoEvents ≡ evalStream demoAnalysis demoEvents
  _ = refl

  -- Two fills of one bin in one event: `Σy²` is 4, not 2.
  _ : binContent nominal njet "pt" 2 two ≡ mkMoments (q 2) (q 4) (q 130)
  _ = refl

------------------------------------------------------------------------
-- Cutflows
------------------------------------------------------------------------

private
  named : Analysis Toy
  named = channel "sr" (whenAs "trigger" (# "pass_trig") ptH)

opaque
  unfolding meaning

  _ : streamCutflow named (toyEvent 2 40 3 true false ∷ toyEvent 3 40 3 false false ∷ [])
      ≡ mkCutEntry nominal "sr" "trigger" 1 1 (q 2) (q 3) ∷ []
  _ = refl

  -- No events: the declared rows, all zero.
  _ : streamCutflow named [] ≡ mkCutEntry nominal "sr" "trigger" 0 0 0ℚ 0ℚ ∷ []
  _ = refl

_ : cutflowStream named [] ≡ mkCutEntry nominal "sr" "trigger" 0 0 0ℚ 0ℚ ∷ []
_ = refl

------------------------------------------------------------------------
-- Variations
------------------------------------------------------------------------

private
  -- `pt` doubled when `jes` is shifted, which the trigger does not see.
  calibrate : Toy ⇒ Toy
  calibrate =
       varied jes up (# "pt") (mul (# "pt") (litN 2))
    ∷ᵉ # "njets" ∷ᵉ # "pass_trig" ∷ᵉ # "is_barrel" ∷ᵉ []

  calibrated : Analysis Toy
  calibrated = along calibrate (whenAs "trigger" (# "pass_trig") ptH)

opaque
  unfolding meaning

  _ : streamCutflow calibrated (toyEvent 2 40 3 true false ∷ [])
      ≡ mkCutEntry nominal "" "trigger" 1 0 (q 2) 0ℚ
      ∷ mkCutEntry (jes at up) "" "trigger" 1 0 (q 2) 0ℚ
      ∷ []
  _ = refl

------------------------------------------------------------------------
-- Steps that record
------------------------------------------------------------------------

private
  step : Step Toy Toy
  step = cut (# "pass_trig") ⨾ weighˢ "id" (litN 2) ⨾ cut (ge (# "pt") (litN 25))

  after : Analysis Toy
  after = when (# "is_barrel") ptH

  event : Event Toy
  event = toyEvent 1 40 3 true false

opaque
  unfolding meaning

  -- Both sides of `meaning-⨾`, computed: two ticks from `step`, then what the
  -- analysis after it records on the weighted row that it passes on.
  _ : recorded nominal step ([] , weight event) (row event)
      ++ Output.add Bag (meaning nominal after) ([] , weight event)
           (rows nominal step (row event))
      ≡ meaningEvent nominal (step ⨾ after) event
  _ = refl

------------------------------------------------------------------------
-- Yields and variances
------------------------------------------------------------------------

-- One event of weight 1 with two jets in the same bin. The core squares each
-- fill and gets 2; per event, `y = 2` and the variance is 4.
private
  module B = Bin (inHist "pt" 2)

opaque
  unfolding meaning

  _ : B.yield njet nominal (jetEvent 1 40 ((60 , true) ∷ (70 , false) ∷ []) true) ≡ q 2
  _ = refl

  _ : B.perEvent njet nominal two ≡ q 4
  _ = refl

_ : B.perFill njet nominal two ≡ q 2
_ = refl

_ : BinMoments.sumw2 (histState "pt" 2 (runStream nominal (elaborate njet) two)) ≡ q 2
_ = refl

_ : BinMoments.sumw (histState "pt" 2 (runStream nominal (elaborate njet) two)) ≡ q 2
_ = refl

-- The toy analysis fills `signal/pt` from two exclusive arms, so at most once
-- per event, and the two variances agree.
private
  some : List (Event Toy)
  some = toyEvent 2 40 3 true true ∷ toyEvent 3 40 2 true false ∷ []

_ : Bin.perEvent (inHist "signal/pt" 4) demoAnalysis nominal some
    ≡ BinMoments.sumw2
        (histState "signal/pt" 4 (runStream nominal (elaborate demoAnalysis) some))
_ = variance-one-fill demoAnalysis nominal "signal/pt" 4 some (s≤s z≤n ∷ s≤s z≤n ∷ [])

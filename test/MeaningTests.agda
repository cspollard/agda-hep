{-# OPTIONS --without-K --safe #-}

-- `meaning` (`HEP.Semantics.Meaning`) of small analyses on concrete events: a loop, a
-- channel, a calibration and a named cut. (`meaning` is opaque, so each check
-- unfolds it.) Also why the cutflow theorem needs distinct row keys.
module MeaningTests where

open import Data.Bool.Base using (true; false)
open import Data.List.Base using (List; []; _∷_; [_])
open import Data.Maybe.Base using (nothing; just)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import HEP.Category.CMon using (⟦_⟧ʰ)
open import HEP.Core.Reducer using (mkCounts)
open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Arrow
open import HEP.DSL.Step using (along)
open import HEP.Backend.Cutflow
open import HEP.Examples.Toy
open import HEP.Examples.Jets
open import HEP.Semantics.Meaning
open import HEP.Semantics.Meaning.Eval using (meaningEvent)
open import HEP.Semantics.Meaning.Cutflow using (count)

private
  q : ℕ → ℚ
  q = fromℕℚ

  event : Event Toy
  event = toyEvent 2 40 3 true false

------------------------------------------------------------------------
-- A channel and a named cut
------------------------------------------------------------------------

private
  named : Analysis Toy
  named = channel "sr" (whenAs "trigger" (# "pass_trig") ptH)

opaque
  unfolding meaning

  _ : meaningEvent nothing named event
      ≡ ticked [ "sr" ] "trigger" true (q 2)
      ∷ filled [ "sr" ] "pt" ptAxis (q 40) (q 2)
      ∷ []
  _ = refl

-- A failed cut records its tick and nothing under it.
opaque
  unfolding meaning

  _ : meaningEvent nothing (channel "sr" (whenAs "barrel" (# "is_barrel") ptH)) event
      ≡ ticked [ "sr" ] "barrel" false (q 2) ∷ []
  _ = refl

------------------------------------------------------------------------
-- A loop
------------------------------------------------------------------------

private
  loop : Analysis Jets
  loop = withSF "id" (litN 3) (forEach "jets" (channel "jet" (hist1D "pt" htAxis (# "pt"))))

opaque
  unfolding meaning

  _ : meaningEvent nothing loop (jetEvent 2 40 ((60 , true) ∷ (30 , false) ∷ []) true)
      ≡ filled [ "jet" ] "pt" htAxis (q 60) (q 6)
      ∷ filled [ "jet" ] "pt" htAxis (q 30) (q 6)
      ∷ []
  _ = refl

------------------------------------------------------------------------
-- A calibration
------------------------------------------------------------------------

private
  -- `pt` doubled with `jes` shifted.
  calibrate : Toy ⇒ Toy
  calibrate =
       varied jes (# "pt") (mul (# "pt") (litN 2))
    ∷ᵉ # "njets" ∷ᵉ # "pass_trig" ∷ᵉ # "is_barrel" ∷ᵉ []

  calibrated : Analysis Toy
  calibrated = along calibrate (when (ge (# "pt") (litN 50)) ptH)

opaque
  unfolding meaning

  _ : meaningEvent nothing calibrated event
      ≡ ticked [] "(pt >= 50.0)" false (q 2) ∷ []
  _ = refl

opaque
  unfolding meaning

  _ : meaningEvent (just jes) calibrated event
      ≡ ticked [] "(pt >= 50.0)" true (q 2)
      ∷ filled [] "pt" ptAxis (q 80) (q 2)
      ∷ []
  _ = refl

------------------------------------------------------------------------
-- Rows with one key
------------------------------------------------------------------------

private
  twice : Analysis Toy
  twice = whenAs "cut" (# "pass_trig") empty ∥ whenAs "cut" (# "pass_trig") empty

-- Each row counts the event once, and the key counts it twice.
_ : evalCutflow twice event
    ≡ mkCutEntry nothing "" "cut" 1 0 (q 2) (q 0)
    ∷ mkCutEntry nothing "" "cut" 1 0 (q 2) (q 0)
    ∷ []
_ = refl

opaque
  unfolding meaning

  _ : count ("" , "cut") (meaningEvent nothing twice event) ≡ mkCounts 2 0 (q 4) (q 0)
  _ = refl
  
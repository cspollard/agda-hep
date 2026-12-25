{-# OPTIONS --without-K --safe #-}

-- A four-column toy schema and the running example used by `exe/Main`, the
-- tests and `make rt-test`.
module HEP.Examples.Toy where

open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (ℕ)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Notation

Toy : Schema
Toy = "pt" ∶ num ∷ "njets" ∶ num ∷ "pass_trig" ∶ bool ∷ "is_barrel" ∶ bool ∷ []

toyEvent : (weight pt nJets : ℕ) → (passTrig isBarrel : Bool) → Event Toy
toyEvent w pt nj tr br =
  mkEvent (fromℕℚ w) (fromℕℚ pt ∷ fromℕℚ nj ∷ tr ∷ br ∷ [])

ptAxis nJetsAxis : Axis
ptAxis    = axis 30 0 300
nJetsAxis = axis 10 0 10

ptH nJetsH basicKinH : Analysis Toy
ptH       = hist1D "pt" ptAxis (# "pt")
nJetsH    = hist1D "njets" nJetsAxis (# "njets")
basicKinH = ptH ∥ nJetsH

trigAndPt : ℕ → Expr Toy bool
trigAndPt minPt = # "pass_trig" ∧ # "pt" ≥ litN minPt

-- The energy scale of jets.
jes : Param
jes = param "jes"

-- `pt` with a systematic: `jes` scales it up by 25%, which also lets more events
-- pass the cut.
ptScaled : Expr Toy num
ptScaled = varied jes up (# "pt") (# "pt" * lit (dec 125 2))

demoAnalysis : Analysis Toy
demoAnalysis =
  channelWithCut "signal" (# "pass_trig" ∧ ptScaled ≥ litN 25)
    (condSF (# "is_barrel") "id" (litN 2) (litN 3)
      (hist1D "pt" ptAxis ptScaled ∥ nJetsH))

demoEvents : List (Event Toy)
demoEvents =
    toyEvent 1 10 2 true  true
  ∷ toyEvent 1 30 3 false true
  ∷ toyEvent 1 30 2 true  true
  ∷ toyEvent 1 35 2 true  false
  ∷ toyEvent 1 60 5 true  true
  ∷ toyEvent 1 20 4 true  false
  ∷ toyEvent 1 90 1 true  false
  ∷ toyEvent 1 25 2 false false
  ∷ []

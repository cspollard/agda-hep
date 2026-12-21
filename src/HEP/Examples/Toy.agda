{-# OPTIONS --without-K --safe #-}

-- A four-column toy schema and the running example used by `exe/Main`, the
-- tests and `make rt-test`.
module HEP.Examples.Toy where

open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (ℕ)

open import HEP.DSL.Types
open import HEP.DSL.Analysis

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
trigAndPt minPt = andB (# "pass_trig") (ge (# "pt") (litN minPt))

demoAnalysis : Analysis Toy
demoAnalysis =
  channelWithCut "signal" (trigAndPt 25)
    (condSF (# "is_barrel") 0 (litN 2) (litN 3)
      (ptH ∥ withVar 1 nJetsH))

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

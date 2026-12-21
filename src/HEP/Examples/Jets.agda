{-# OPTIONS --without-K --safe #-}

-- A schema with a collection, and a running example that uses it.
module HEP.Examples.Jets where

open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_)

open import HEP.DSL.Types
open import HEP.DSL.Analysis

JetFields : Fields
JetFields = ("pt" , num) ∷ ("btag" , bool) ∷ []

Jets : Schema
Jets = "met" ∶ num ∷ "jets" ∶* JetFields ∷ "pass_trig" ∶ bool ∷ []

jet : (pt : ℕ) (btag : Bool) → ORow JetFields
jet pt b = fromℕℚ pt ∷ b ∷ []

jetEvent : (weight met : ℕ) → List (ℕ × Bool) → Bool → Event Jets
jetEvent w met js trig =
  mkEvent (fromℕℚ w) (fromℕℚ met ∷ map (λ { (p , b) → jet p b }) js ∷ trig ∷ [])

htAxis metAxis countAxis : Axis
htAxis    = axis 20 0 500
metAxis   = axis 10 0 200
countAxis = axis 8 0 8

-- Variation 1 scales every jet's `pt` up by 25%, which moves sums, the cut on
-- them, and the number of jets above `met`.
ht nJets nTags hardHt : Expr Jets num
ht     = sumOver "jets" (varied 1 (# "pt") (mul (# "pt") (lit (dec 125 2))))
nJets  = countOf "jets"
nTags  = sumOver "jets" (ite (# "btag") (litN 1) (litN 0))
hardHt = sumOver "jets"
           (ite (ge (varied 1 (# "pt") (mul (# "pt") (lit (dec 125 2)))) (# "met"))
                (# "pt") (litN 0))

jetAnalysis : Analysis Jets
jetAnalysis =
    channel "sel"
      (when (andB (# "pass_trig") (ge ht (litN 100)))
        (hist1D "ht" htAxis ht
         ∥ hist1D "njets" countAxis nJets
         ∥ withSF 0 (add (litN 1) nTags) (hist1D "hard" htAxis hardHt)))
  ∥ channel "all" (hist1D "met" metAxis (# "met"))

jetEvents : List (Event Jets)
jetEvents =
    jetEvent 1 40 ((60 , true) ∷ (30 , false) ∷ []) true     -- ht 90, 112.5 scaled
  ∷ jetEvent 1 20 [] true                                    -- no jets
  ∷ jetEvent 1 50 ((120 , false) ∷ []) true
  ∷ jetEvent 1 10 ((200 , true) ∷ (80 , true) ∷ (25 , false) ∷ []) false
  ∷ []

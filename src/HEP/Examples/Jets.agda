{-# OPTIONS --without-K --safe #-}

-- A schema with a collection, and a running example that uses it.
module HEP.Examples.Jets where

open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Notation
open import HEP.Examples.Toy public using (jes)
-- Qualified, like `Control.Foldl`: `F.sum`, `F.zipWith` and so on.
open import HEP.DSL.Fold as F
  using (Fold; mkFold; over; sumOver; countOf; maxOver; anyOf; allOf; leadingOf)

JetFields : Fields
JetFields = ("pt" , num) ∷ ("btag" , bool) ∷ []

Jets : Schema
Jets = "met" ∶ num ∷ "jets" ∶* JetFields atMost 20 ∷ "pass_trig" ∶ bool ∷ []

jet : (pt : ℕ) (btag : Bool) → ORow JetFields
jet pt b = fromℕℚ pt ∷ b ∷ []

-- An event of the input, with any number of jets, and the event that is read.
jetInput : (weight met : ℕ) → List (ℕ × Bool) → Bool → RawEvent Jets
jetInput w met js trig =
  mkRaw (fromℕℚ w) (fromℕℚ met ∷ map (λ { (p , b) → jet p b }) js ∷ trig ∷ [])

jetEvent : (weight met : ℕ) → List (ℕ × Bool) → Bool → Event Jets
jetEvent w met js trig = truncate (jetInput w met js trig)

htAxis metAxis countAxis : Axis
htAxis    = axis 20 0 500
metAxis   = axis 10 0 200
countAxis = axis 8 0 8

-- `jes` scales every jet's `pt` up by 25%, which moves sums, the cut on
-- them, and the number of jets above `met`.
ht nJets nTags hardHt : Expr Jets num
ht     = sumOver "jets" (varied jes up (# "pt") (# "pt" * lit (dec 125 2)))
nJets  = countOf "jets"
nTags  = sumOver "jets" (ite (# "btag") (litN 1) (litN 0))
hardHt = sumOver "jets"
           (ite (varied jes up (# "pt") (# "pt" * lit (dec 125 2)) ≥ # "met")
                (# "pt") (litN 0))

private
  -- `pt` of one jet, shifted by `jes`.
  ptUp : Expr (inner JetFields Jets) num
  ptUp = varied jes up (# "pt") (# "pt" * lit (dec 125 2))

-- Folds that are not sums. `secondLargest` is written out: the state is the
-- two largest values seen, and the result is one of them.
secondLargest : Fold (("x" , num) ∷ []) num
secondLargest =
  mkFold ("first" ≔ litN 0 ⨾ "second" ≔ litN 0 ⨾ done)
         (  "first"  ≔ ite (# "x" ≥ # "first") (# "x") (# "first")
          ⨾ "second" ≔ ite (# "x" ≥ # "first") (# "first")
                         (ite (# "x" ≥ # "second") (# "x") (# "second"))
          ⨾ done)
         (# "second")

-- The `pt` of the tagged inputs: filter `sum`, and say where its input is. A
-- fold built this way needs its inputs' types written down.
taggedSum : Fold (("pt" , num) ∷ ("tag" , bool) ∷ []) num
taggedSum = F.prefilter (# "tag") (F.premap ("x" ≔ # "pt" ⨾ done) F.sum)

leadPt secondPt leadTaggedPt : Expr Jets num
leadPt   = maxOver "jets" (natD 0) ptUp
secondPt = over "jets" ("x" ≔ ptUp ⨾ done) secondLargest
-- `pt` of the leading jet if it is tagged, and 0 otherwise.
leadTaggedPt =
  leadingOf "jets" ptUp (ite (# "btag") (# "pt") (litN 0)) (natD 0)

-- Folds built from other folds, each still one loop.
taggedHt gap three : Expr Jets num
taggedHt = over "jets" ("pt" ≔ # "pt" ⨾ "tag" ≔ # "btag" ⨾ done) taggedSum
-- How far the leading jet is above the second.
gap =
  over "jets" ("x" ≔ ptUp ⨾ done)
    (F.zipWith (# "a" + # "b" * lit (negD 1 0))
               (F.maximum (natD 0)) secondLargest)
-- A constant: a fold with no state.
three = over "jets" done (F.pure (litN 3))

anyTag allHard : Expr Jets bool
anyTag  = anyOf "jets" (# "btag")
allHard = allOf "jets" (ptUp ≥ litN 35)

jetAnalysis : Analysis Jets
jetAnalysis =
    channel "sel"
      (when (# "pass_trig" ∧ ht ≥ litN 100)
        (hist1D "ht" htAxis ht
         ∥ hist1D "njets" countAxis nJets
         ∥ withSF "btag" (litN 1 + nTags) (hist1D "hard" htAxis hardHt)))
  ∥ channel "all" (hist1D "met" metAxis (# "met"))
  ∥ channel "obj"
      ( when anyTag
          (hist1D "lead" htAxis leadPt
           ∥ hist1D "second" htAxis secondPt
           ∥ hist1D "leadtag" htAxis leadTaggedPt)
      ∥ when allHard (hist1D "nhard" countAxis nJets))
  ∥ channel "combo"
      ( hist1D "taght" htAxis taggedHt
      ∥ hist1D "gap" htAxis gap
      ∥ hist1D "three" countAxis three)
  -- Once per jet: the event's cut and weight carry into the loop, and a cut
  -- inside it counts jets.
  ∥ channel "jet"
      (when (# "pass_trig")
        (withSF "btag" (litN 1 + nTags)
          (forEach "jets"
            ( hist1D "pt" htAxis (varied jes up (# "pt") (# "pt" * lit (dec 125 2)))
            ∥ when (varied jes up (# "pt") (# "pt" * lit (dec 125 2)) ≥ # "met")
                (withSF "jet-btag" (ite (# "btag") (litN 2) (litN 1))
                  (hist1D "hard" htAxis (# "pt")))))))
  -- Event values inside the loop: `ht` is computed once per event, moves with
  -- the variation, and each jet is compared with it.
  ∥ channel "rel"
      (forEachWith "jets" ("ht" ≔ ht ⨾ "tagged" ≔ anyTag ⨾ done)
        ( when (# "tagged" ∧ # "pt" ≥ lit (dec 3 1) * # "ht")
            (hist1D "big" htAxis (# "pt"))
        ∥ hist1D "ht" htAxis (# "ht")))

jetEvents : List (Event Jets)
jetEvents =
    jetEvent 1 40 ((60 , true) ∷ (30 , false) ∷ []) true     -- ht 90, 112.5 scaled
  ∷ jetEvent 1 20 [] true                                    -- no jets
  ∷ jetEvent 1 50 ((120 , false) ∷ []) true
  ∷ jetEvent 1 10 ((200 , true) ∷ (80 , true) ∷ (25 , false) ∷ []) false
  ∷ []

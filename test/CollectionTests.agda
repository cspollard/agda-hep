{-# OPTIONS --without-K --safe #-}

-- Collections as values (`HEP.DSL.Collection`): the examples of
-- `docs/Collections.md` over `Jets`, what goes wrong without them, the weights
-- and the cutflow rows. All by evaluation, so these are tests on a few events;
-- the laws are in `HEP.Semantics.Collection`.
module CollectionTests where

open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ; 1ℚ)
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Notation using (_*_; _≥_; ¬_)
open import HEP.DSL.Collection
open import HEP.DSL.Fold as F using ()
open import HEP.DSL.Step using (via; Pipeline; recordᶜ; idᶜ; applyᶜ)
open import HEP.DSL.Dependence using (reaches)
open import HEP.Backend.Eval using (evalStream; FillRecord; varId; fillWgt; value; histPath)
open import HEP.Backend.Cutflow using (cutflowStream)
open import HEP.Backend.Static using (reapplied)
open import HEP.Backend.Check using (check; repeatedRow; duplicateSF)
open import HEP.Core.Reducer using (mkCounts)
open import HEP.Semantics.Core using (rows)
open import HEP.Semantics.Expr using (evalExpr)
open import HEP.Semantics.Collection using (elems)
open import HEP.Examples.Jets

private
  q : ℕ → ℚ
  q = fromℕℚ

------------------------------------------------------------------------
-- The definition
------------------------------------------------------------------------

GoodFields : Fields
GoodFields = ("pt" , num) ∷ ("btag" , bool) ∷ ("sf" , num) ∷ []

-- `pt` calibrated, 25% higher with `jes` shifted. The cut is on the calibrated one.
-- (Its schema has to be written: `inner fs Γ` does not determine `Γ`.)
pt′ : Expr (inner JetFields Jets) num
pt′ = varied jes up (# "pt") (# "pt" * lit (dec 125 2))

goodJets : Coll Jets GoodFields
goodJets = select "jets" (pt′ ≥ litN 40)
             (  "pt"   ≔ pt′
              ⨾ "btag" ≔ # "btag"
              ⨾ "sf"   ≔ ite (# "btag") (lit (dec 5 1)) (litN 2)
              ⨾ done)

nGood htGood leadGood : Expr Jets num
nGood    = countIn goodJets
htGood   = sumIn goodJets (# "pt")
leadGood = leadingIn goodJets (# "pt") (# "sf") (negD 1 0)

-- A definition from a definition.
goodB : Coll Jets (("pt" , num) ∷ [])
goodB = refine goodJets (# "btag") ("pt" ≔ # "pt" ⨾ done)

-- 60 (tagged), 35, 30 (tagged): one is good, and two with `jes` shifted, where 35
-- becomes 43.75.
event₁ : Event Jets
event₁ = jetEvent 1 50 ((35 , false) ∷ (60 , true) ∷ (30 , true) ∷ []) true

evalAt : ∀ {τ} → Point → Expr Jets τ → ⟦ τ ⟧ᵀ
evalAt u e = evalExpr u (row event₁) e

_ : evalAt nominal nGood ≡ q 1
_ = refl
_ : evalAt (jes at up) nGood ≡ q 2
_ = refl
_ : evalAt nominal htGood ≡ q 60
_ = refl
_ : evalAt (jes at up) htGood ≡ toℚ (dec 11875 2)      -- 43.75 + 75
_ = refl
_ : evalAt nominal leadGood ≡ toℚ (dec 5 1)
_ = refl
_ : elems nominal (row event₁) goodB ≡ (q 60 ∷ []) ∷ []
_ = refl

------------------------------------------------------------------------
-- One definition, several uses
------------------------------------------------------------------------

goodAnalysis : Analysis Jets
goodAnalysis =
    hist1D "met" metAxis (# "met")
  ∥ channel "two" (when (nGood ≥ litN 2) (hist1D "ht" htAxis htGood))
  ∥ channel "jet" (forEachIn goodJets
      (hist1D "pt" htAxis (# "pt") ∥ withSF "obj" (# "sf") (hist1D "wpt" htAxis (# "pt"))))
  ∥ channel "b" (forEachIn goodB (hist1D "pt" htAxis (# "pt")))

shown : List FillRecord → List (String × Point × ℚ × ℚ)
shown = map (λ f → histPath f , varId f , value f , fillWgt f)

_ : shown (evalStream goodAnalysis (event₁ ∷ []))
    ≡ ("met"    , nominal , q 50 , q 1)
    ∷ ("jet/pt"  , nominal , q 60 , q 1) ∷ ("jet/wpt" , nominal , q 60 , toℚ (dec 5 1))
    ∷ ("b/pt"    , nominal , q 60 , q 1)
    ∷ ("met"    , jes at up  , q 50 , q 1)
    ∷ ("two/ht"  , jes at up  , toℚ (dec 11875 2) , q 1)
    ∷ ("jet/pt"  , jes at up  , toℚ (dec 4375 2) , q 1) ∷ ("jet/wpt" , jes at up , toℚ (dec 4375 2) , q 2)
    ∷ ("jet/pt"  , jes at up  , q 75 , q 1) ∷ ("jet/wpt" , jes at up , q 75 , toℚ (dec 5 1))
    ∷ ("b/pt"    , jes at up  , q 75 , q 1)
    ∷ []
_ = refl

-- It passes every check of `compile`.
_ : check goodAnalysis ≡ []
_ = refl

-- The variation reaches what reads the collection, and not `met`.
_ : reaches goodAnalysis (jes at up) "met" ≡ false
_ = refl
_ : reaches goodAnalysis (jes at up) "b/pt" ≡ true
_ = refl

------------------------------------------------------------------------
-- What does not work
------------------------------------------------------------------------

-- Only changing the items of the objects that fail is not enough. `count` does
-- not read its items: whatever they are, it counts all three jets.
_ : ∀ {I} (items : Exprs (inner JetFields Jets) I)
  → evalAt nominal (foldᶜ (from "jets") items F.count) ≡ q 3
_ = λ items → refl

-- And `leading` notices them. No jet here is good, so the answer is the default,
-- -1. With the failing jets' key and value set to zero it is 0.
none-good : Event Jets
none-good = jetEvent 1 50 ((35 , false) ∷ []) true

zeroed : Expr Jets num
zeroed = foldᶜ (from "jets") (  "k" ≔ ite (pt′ ≥ litN 40) pt′ (litN 0)
                        ⨾ "v" ≔ ite (pt′ ≥ litN 40) pt′ (litN 0) ⨾ done)
                (F.leading (negD 1 0))

_ : evalExpr nominal (row none-good) leadGood ≡ toℚ (negD 1 0)
_ = refl
_ : evalExpr nominal (row none-good) zeroed ≡ q 0
_ = refl

------------------------------------------------------------------------
-- Weights: joint or apart
------------------------------------------------------------------------

twoGood : Event Jets
twoGood = jetEvent 1 50 ((60 , true) ∷ (30 , true) ∷ (80 , false) ∷ []) true

hpt : Analysis (inner GoodFields Jets)
hpt = hist1D "pt" htAxis (# "pt")

joint-loop apart-loop : Analysis Jets
joint-loop = via (weighAll "jet" goodJets (# "sf")) (forEachIn goodJets hpt)
apart-loop = forEachIn goodJets (withSF "jet" (# "sf") hpt)

nominalFills : Analysis Jets → List (ℚ × ℚ)
nominalFills a = go (evalStream a (twoGood ∷ []))
  where
    go : List FillRecord → List (ℚ × ℚ)
    go [] = []
    go (f ∷ fs) with varId f
    ... | []    = (value f , fillWgt f) ∷ go fs
    ... | _ ∷ _ = go fs

-- Each jet has the product of both factors, 0.5 · 2, or its own.
_ : nominalFills joint-loop ≡ (q 60 , q 1) ∷ (q 80 , q 1) ∷ []
_ = refl
_ : nominalFills apart-loop ≡ (q 60 , toℚ (dec 5 1)) ∷ (q 80 , q 2) ∷ []
_ = refl

-- A joint weight that counts the jets that failed: over the source.
withFailed : Analysis Jets
withFailed = via (weighAll "jet" (from "jets")
                           (ite (pt′ ≥ litN 40) (ite (# "btag") (lit (dec 5 1)) (litN 2)) (litN 3)))
                 (hist1D "met" metAxis (# "met"))
_ : nominalFills withFailed ≡ (q 50 , q 3) ∷ []
_ = refl

-- Over the good jets the same factor leaves the failing one's 3 out: 0.5 · 2.
_ : nominalFills (via (weighAll "jet" goodJets (ite (# "pt" ≥ litN 40) (# "sf") (litN 3)))
                 (hist1D "met" metAxis (# "met")))
    ≡ (q 50 , q 1) ∷ []
_ = refl

-- The slot is seen, once for the product and once for the loop. Both at once is
-- refused, and side by side is not.
_ : reapplied [] (via (weighAll "jet" goodJets (# "sf")) apart-loop) ≡ "jet" ∷ []
_ = refl
_ : reapplied [] (joint-loop ∥ apart-loop) ≡ []
_ = refl
_ : check (via (weighAll "jet" goodJets (# "sf")) apart-loop) ≡ duplicateSF "jet" ∷ []
_ = refl

-- What it does not see: one factor under two slots. True of any column today.
_ : reapplied [] (forEachIn goodJets (withSF "jet" (# "sf") (withSF "obj" (# "sf") hpt))) ≡ []
_ = refl

-- It is also strict: the same slot for two disjoint selections of the jets, one
-- after the other, is refused, though no jet is weighed twice.
goodL : Coll Jets GoodFields
goodL = refine goodJets (¬ # "btag") (allFields GoodFields {Jets})
goodBsf : Coll Jets GoodFields
goodBsf = refine goodJets (# "btag") (allFields GoodFields {Jets})

_ : reapplied [] (via (weighAll "jet" goodL (# "sf")) (via (weighAll "jet" goodBsf (# "sf")) (hist1D "met" metAxis (# "met"))))
    ≡ "jet" ∷ []
_ = refl

------------------------------------------------------------------------
-- Cutflow rows
------------------------------------------------------------------------

-- One row for the definition: how many of the source's objects it keeps, with
-- one copy for each variation.
_ : rows (cutflowStream (countObjects "good jets" goodJets) (event₁ ∷ []))
    ≡ mkCounts 1 2 (q 1) (q 2) ∷ mkCounts 2 1 (q 2) (q 1) ∷ []
_ = refl

-- As a pipeline it is recorded once, however many uses follow.
defined : Pipeline Jets Jets
defined = recordᶜ (countObjects "good jets" goodJets) idᶜ

_ : check (applyᶜ defined goodAnalysis) ≡ []
_ = refl

-- Counted at each use, two uses in one channel are refused.
_ : check (countObjects "good jets" goodJets ∥ countObjects "good jets" goodJets)
    ≡ repeatedRow "" "good jets" ∷ []
_ = refl

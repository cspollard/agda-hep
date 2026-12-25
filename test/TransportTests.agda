{-# OPTIONS --without-K --safe #-}

-- `bind`, `arr` and `letˢ` (`HEP.DSL.Step`): an analysis run on calibrated
-- columns that hide the input's, a fold that reads what an earlier fold bound,
-- and a calibration that does not commute with a cut. Also that bound values
-- alone do not send a histogram through the scratch.
module TransportTests where

open import Data.Bool.Base using (true; false)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties
  using (↭-length)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ)
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Negation.Core using (¬_)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Arrow
open import HEP.DSL.Notation using (_*_; _+_; _≥_)
open import HEP.DSL.Step
open import HEP.DSL.Fold using (sumOver)
open import HEP.Backend.Eval
open import HEP.Backend.Cutflow
open import HEP.Examples.Toy
open import HEP.Examples.Jets
open import HEP.Semantics hiding (at)  -- `_at_` makes points
open import HEP.Semantics.Core using (rows)
open import HEP.Core.Reducer using (mkCounts)
open import HEP.MLIR.Compile using (needScratch)

private
  q : ℕ → ℚ
  q = fromℕℚ

------------------------------------------------------------------------
-- A calibration that hides an input column
------------------------------------------------------------------------

private
  -- `pt` is twice the input's, and three times with `jes` shifted. The other
  -- columns are the input's.
  calib : Toy ⇒ Toy
  calib =
       varied jes up (# "pt" * litN 2) (# "pt" * litN 3)
    ∷ᵉ # "njets" ∷ᵉ # "pass_trig" ∷ᵉ # "is_barrel" ∷ᵉ []

  high : Analysis Toy
  high = when (# "pt" ≥ litN 50) (hist1D "pt" ptAxis (# "pt"))

  calibrated : Analysis Toy
  calibrated = along calib high

  some : List (Event Toy)
  some = toyEvent 1 30 2 true true ∷ toyEvent 1 20 3 true false ∷ []

  _ : evalStream calibrated some
      ≡ mkFill "pt" nominal ptAxis (q 60) (q 1)
      ∷ mkFill "pt" (jes at up) ptAxis (q 90) (q 1)
      ∷ mkFill "pt" (jes at up) ptAxis (q 60) (q 1)
      ∷ []
  _ = refl

  -- The input columns would pass nothing.
  _ : evalStream high some ≡ []
  _ = refl

  _ : rows (cutflowStream calibrated some)
      ≡ mkCounts 1 1 (q 1) (q 1) ∷ mkCounts 2 0 (q 2) (q 0) ∷ []
  _ = refl

  _ : rows (cutflowStream high some)
      ≡ mkCounts 0 2 (q 0) (q 2) ∷ []
  _ = refl

------------------------------------------------------------------------
-- A fold that reads what an earlier fold bound
------------------------------------------------------------------------

private
  WithHt Rel : Schema
  WithHt = "ht" ∶ num ∷ "jets" ∶* JetFields atMost 20 ∷ []
  -- A larger maximum is allowed.
  Rel    = "rel" ∶ num ∷ "ht" ∶ num ∷ "jets" ∶* JetFields atMost 30 ∷ []

  addHt : Jets ⇒ WithHt
  addHt = sumOver "jets" (# "pt") ∷ᵉ #* "jets" ∷ᶜ []

  -- The `pt` of the jets with at least half of `ht`.
  addRel : WithHt ⇒ Rel
  addRel =
       sumOver "jets" (ite (# "pt" + # "pt" ≥ # "ht") (# "pt") (litN 0))
    ∷ᵉ # "ht" ∷ᵉ #* "jets" ∷ᶜ []

  -- The cut and the body of the loop read the bound values.
  relative : Analysis Rel
  relative =
      when (# "rel" ≥ litN 1) (hist1D "rel" htAxis (# "rel"))
    ∥ forEach "jets" (when (# "pt" + # "pt" ≥ # "ht")
                           (hist1D "lead" htAxis (# "ht")))

  steps : Step Jets Rel
  steps = arrˢ addHt ⨾ arrˢ addRel

  events : List (Event Jets)
  events =
      jetEvent 1 40 ((60 , true) ∷ (30 , false) ∷ []) true
    ∷ jetEvent 1 20 ((10 , false) ∷ (10 , false) ∷ (10 , true) ∷ []) true
    ∷ []

  _ : evalStream (steps ⨾ relative) events
      ≡ mkFill "rel" nominal htAxis (q 60) (q 1)
      ∷ mkFill "lead" nominal htAxis (q 90) (q 1)
      ∷ []
  _ = refl

  -- One event passes the outer cut; in it one of two jets passes the inner one,
  -- and none of the three jets of the other.
  _ : rows (cutflowStream (steps ⨾ relative) events)
      ≡ mkCounts 1 1 (q 1) (q 1) ∷ mkCounts 1 4 (q 1) (q 4) ∷ []
  _ = refl

------------------------------------------------------------------------
-- A calibration does not commute with a cut
------------------------------------------------------------------------

private
  double : Step Toy Toy
  double = letˢ "pt" (# "pt" * litN 2) ⨾ arrˢ forget
    where
      -- Back to `Toy`, keeping the new `pt`, which hides the old one.
      forget : ("pt" ∶ num ∷ Toy) ⇒ Toy
      forget = # "pt" ∷ᵉ # "njets" ∷ᵉ # "pass_trig" ∷ᵉ # "is_barrel" ∷ᵉ []

  above : Step Toy Toy
  above = whereˢ (# "pt" ≥ litN 50)

  one : Event Toy
  one = toyEvent 1 30 2 true true

  _ : evalStream ((double ⨾ above) ⨾ ptH) (one ∷ [])
      ≡ mkFill "pt" nominal ptAxis (q 60) (q 1) ∷ []
  _ = refl

  _ : evalStream ((above ⨾ double) ⨾ ptH) (one ∷ [])
      ≡ []
  _ = refl

_ : ¬ ((double ⨾ above) ⨾ ptH ≋ (above ⨾ double) ⨾ ptH)
_ = λ p → one-none (↭-length (_≋_.at p (mkCtx (row one) "" (q 1) nominal)))
  where
    one-none : ¬ (1 ≡ 0)
    one-none ()

------------------------------------------------------------------------
-- `letˢ`
------------------------------------------------------------------------

private
  _ : evalStream (letˢ "pt2" (# "pt" + # "pt")
                      ⨾ hist1D "x" ptAxis (# "pt2" + # "pt"))
                 (one ∷ [])
      ≡ mkFill "x" nominal ptAxis (q 90) (q 1) ∷ []
  _ = refl

------------------------------------------------------------------------
-- Binding does not by itself need the scratch
------------------------------------------------------------------------

private
  _ : needScratch high ≡ []
  _ = refl

  _ : needScratch calibrated ≡ []
  _ = refl

  -- Jet by jet, a calibrated histogram needs it as the plain one does.
  _ : needScratch (steps ⨾ forEach "jets" (hist1D "pt" htAxis (# "pt")))
      ≡ needScratch {Jets} (forEach "jets" (hist1D "pt" htAxis (# "pt")))
  _ = refl

  _ : needScratch (steps ⨾ relative) ≡ "lead" ∷ []
  _ = refl

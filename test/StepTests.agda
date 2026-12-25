{-# OPTIONS --without-K --safe #-}

-- Steps (`HEP.DSL.Step`): one named selection on two analyses, the toy example
-- written with steps, why a step that records does not distribute over `∥`, and
-- a step that branches and rejoins.
module StepTests where

open import Data.Bool.Base using (true; false)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Nat.Base using (ℕ)
open import Data.Rational.Base using (ℚ)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (↭-length)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Relation.Nullary.Negation.Core using (¬_)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Step
open import HEP.Backend.Eval
open import HEP.Backend.Cutflow
open import HEP.Examples.Toy
open import HEP.Semantics.Core using (rows)
open import HEP.Semantics.Cutflow
open import HEP.Semantics using (_≋_)
open import HEP.Backend.Check using (check; repeatedRow)
open import HEP.Core.Reducer using (mkCounts)

private
  q : ℕ → ℚ
  q = fromℕℚ

------------------------------------------------------------------------
-- One selection, two analyses
------------------------------------------------------------------------

private
  -- A counted cut, then a scale factor.
  preselection : Step Toy Toy
  preselection = cut (# "pass_trig") ⨾ weighˢ "trig" (litN 2)

  some : List (Event Toy)
  some = toyEvent 1 40 3 true true ∷ toyEvent 1 30 2 false true ∷ []

_ : evalStream ((preselection ⨾ ptH)) some
    ≡ mkFill "pt" nominal ptAxis (q 40) (q 2) ∷ []
_ = refl

_ : evalStream ((preselection ⨾ nJetsH)) some
    ≡ mkFill "njets" nominal nJetsAxis (q 3) (q 2) ∷ []
_ = refl

-- One row, with the weight at the cut, so before the scale factor.
_ : rows (cutflowStream ((preselection ⨾ ptH)) some)
    ≡ mkCounts 1 1 (q 1) (q 1) ∷ []
_ = refl

_ : cutflowStream ((preselection ⨾ nJetsH)) some
    ≡ cutflowStream ((preselection ⨾ ptH)) some
_ = refl

------------------------------------------------------------------------
-- The toy example with steps
------------------------------------------------------------------------

private
  signal : Step Toy Toy
  signal = cut (andB (# "pass_trig") (ge ptScaled (litN 25)))

  -- One arm of the conditional scale factor.
  arm : Expr Toy bool → ℕ → Step Toy Toy
  arm c w = whereˢ c ⨾ weighˢ "id" (litN w)

  body : Analysis Toy
  body = hist1D "pt" ptAxis ptScaled ∥ nJetsH

  withSteps : Analysis Toy
  withSteps =
    channel "signal"
      ((signal ⨾ count (# "is_barrel")) ⨾
        (arm (# "is_barrel") 2 ⨾ body ∥ arm (notB (# "is_barrel")) 3 ⨾ body))

-- The same syntax, so the same fills, cutflow and kernel.
_ : withSteps ≡ demoAnalysis
_ = refl

_ : evalStream withSteps demoEvents ≡ evalStream demoAnalysis demoEvents
_ = refl

_ : cutflowStream withSteps demoEvents ≡ cutflowStream demoAnalysis demoEvents
_ = refl

------------------------------------------------------------------------
-- A step that records does not distribute over `∥`
------------------------------------------------------------------------

private
  once twice : Analysis Toy
  once  = preselection ⨾ (ptH ∥ nJetsH)
  twice = (preselection ⨾ ptH) ∥ (preselection ⨾ nJetsH)

  _ : length (cutSites "" once) ≡ 1
  _ = refl

  _ : length (cutSites "" twice) ≡ 2
  _ = refl

  -- The fills agree and the cutflows do not.
  _ : evalStream once some ≡ evalStream twice some
  _ = refl

_ : ¬ (once ≋ᶠ twice)
_ = λ p → absurd (cong length
              (rows-at p (mkCutCtx (row (toyEvent 1 40 3 true true)) "" (q 1) nominal true)))
  where
    absurd : ¬ (1 ≡ 2)
    absurd ()

-- The same of the fills, when the record is a fill.
private
  filling : Step Toy Toy
  filling = aside ptH ∥ pass

_ : ¬ ((filling ⨾ (nJetsH ∥ nJetsH)) ≋ ((filling ⨾ nJetsH) ∥ (filling ⨾ nJetsH)))
_ = λ p → absurd (↭-length (_≋_.at p (mkCtx (row (toyEvent 1 40 3 true true)) "" (q 1) nominal)))
  where
    absurd : ¬ (3 ≡ 4)
    absurd ()

------------------------------------------------------------------------
-- A step that branches and rejoins
------------------------------------------------------------------------

private
  -- One weight in the barrel and another outside it, then on together.
  joined : Step Toy Toy
  joined = guard (# "is_barrel") (withSF "eff" (litN 2) pass)
         ∥ guard (notB (# "is_barrel")) (withSF "ineff" (litN 3) pass)

  _ : Silent joined
  _ = _

  -- One event in the barrel and one outside it.
  apart : List (Event Toy)
  apart = toyEvent 1 40 3 true true ∷ toyEvent 1 30 2 true false ∷ []

  _ : evalStream (joined ⨾ ptH) apart
      ≡ mkFill "pt" nominal ptAxis (q 40) (q 2)
      ∷ mkFill "pt" nominal ptAxis (q 30) (q 3)
      ∷ []
  _ = refl

  _ : check (joined ⨾ ptH) ≡ []
  _ = refl

  -- What follows is copied into each branch, so a row in it is repeated.
  _ : check (joined ⨾ whenAs "trigger" (# "pass_trig") ptH)
      ≡ repeatedRow "" "trigger" ∷ []
  _ = refl

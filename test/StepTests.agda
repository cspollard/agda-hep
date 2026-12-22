{-# OPTIONS --without-K --safe #-}

-- Steps and counted steps (`HEP.DSL.Step`): one named selection on two
-- analyses, the toy example written with steps, and why a counted step does not
-- distribute over `∥`.
module StepTests where

open import Data.Bool.Base using (true; false)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Maybe.Base using (nothing)
open import Data.Nat.Base using (ℕ)
open import Data.Rational.Base using (ℚ)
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
open import HEP.Core.Reducer using (mkCounts)

private
  q : ℕ → ℚ
  q = fromℕℚ

------------------------------------------------------------------------
-- One selection, two analyses
------------------------------------------------------------------------

private
  -- A counted cut, then a scale factor.
  preselection : Counted Toy Toy
  preselection = cut (# "pass_trig") ⨾ᶜ plain (weighˢ 1 (litN 2))

  some : List (Event Toy)
  some = toyEvent 1 40 3 true true ∷ toyEvent 1 30 2 false true ∷ []

_ : evalStream (applyᶜ preselection ptH) some
    ≡ mkFill "pt" nothing ptAxis (q 40) (q 2) ∷ []
_ = refl

_ : evalStream (applyᶜ preselection nJetsH) some
    ≡ mkFill "njets" nothing nJetsAxis (q 3) (q 2) ∷ []
_ = refl

-- One row, with the weight at the cut, so before the scale factor.
_ : rows (cutflowStream (applyᶜ preselection ptH) some)
    ≡ mkCounts 1 1 (q 1) (q 1) ∷ []
_ = refl

_ : cutflowStream (applyᶜ preselection nJetsH) some
    ≡ cutflowStream (applyᶜ preselection ptH) some
_ = refl

------------------------------------------------------------------------
-- The toy example with steps
------------------------------------------------------------------------

private
  signal : Counted Toy Toy
  signal = cut (andB (# "pass_trig") (ge ptScaled (litN 25)))

  -- One arm of the conditional scale factor.
  arm : Expr Toy bool → ℕ → Step Toy Toy
  arm c w = whereˢ c ⨾ weighˢ 0 (litN w)

  body : Analysis Toy
  body = hist1D "pt" ptAxis ptScaled ∥ nJetsH

  withSteps : Analysis Toy
  withSteps =
    channel "signal"
      (applyᶜ (signal ⨾ᶜ count (# "is_barrel"))
        (via (arm (# "is_barrel") 2) body ∥ via (arm (notB (# "is_barrel")) 3) body))

-- The same syntax, so the same fills, cutflow and kernel.
_ : withSteps ≡ demoAnalysis
_ = refl

_ : evalStream withSteps demoEvents ≡ evalStream demoAnalysis demoEvents
_ = refl

_ : cutflowStream withSteps demoEvents ≡ cutflowStream demoAnalysis demoEvents
_ = refl

------------------------------------------------------------------------
-- A counted step records once
------------------------------------------------------------------------

private
  once twice : Analysis Toy
  once  = applyᶜ preselection (ptH ∥ nJetsH)
  twice = applyᶜ preselection ptH ∥ applyᶜ preselection nJetsH

  _ : length (cutSites "" once) ≡ 1
  _ = refl

  _ : length (cutSites "" twice) ≡ 2
  _ = refl

  -- The fills agree and the cutflows do not.
  _ : evalStream once some ≡ evalStream twice some
  _ = refl

_ : ¬ (once ≋ᶠ twice)
_ = λ p → absurd (cong length
              (rows-at p (mkCutCtx (row (toyEvent 1 40 3 true true)) "" (q 1) nothing true)))
  where
    absurd : ¬ (1 ≡ 2)
    absurd ()

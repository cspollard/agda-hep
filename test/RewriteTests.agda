{-# OPTIONS --without-K --safe #-}

-- The proven rewrites of `HEP.Transform.Rewrite` on concrete analyses.
module RewriteTests where

open import Data.List.Base using (List; []; _∷_)
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import HEP.DSL.Analysis
open import HEP.Backend.Eval using (FillRecord; evalStreamUnder)
open import HEP.Examples.Toy
open import HEP.Backend.Cutflow using (cutSites; cutflowStream)
open import HEP.Semantics
open import HEP.Transform.Rewrite

-- Two channels declared separately, as `channelsWithLabels`-style code and
-- copy-paste tend to produce, with the same selection and scale factor.
verbose : Analysis Toy
verbose =
    channel "sr" (when (# "pass_trig") (withSF "id" (litN 2) ptH))
  ∥ channel "cr" ptH
  ∥ channel "sr" (when (# "pass_trig") (withSF "id" (litN 2) nJetsH))

-- The selection is applied once; both counts stay, one cutflow row for each
-- declaration.
_ : result (share verbose)
  ≡ ( channel "cr" ptH
    ∥ channel "sr"
        ( tally "pass_trig" (# "pass_trig")
        ∥ when (# "pass_trig") (withSF "id" (litN 2) (ptH ∥ nJetsH))) )
_ = refl

_ : cutSites "" (result (share verbose)) ≡ cutSites "" verbose
_ = refl

_ : cutflowStream (result (share verbose)) demoEvents
  ≡ cutflowStream verbose demoEvents
_ = refl

_ : trace (share verbose)
  ≡ "share channel sr" ∷ "share cut pass_trig" ∷ "share sf id 2.0" ∷ []
_ = refl

-- Different weights must NOT be shared.
distinct : Analysis Toy
distinct = withSF "id" (litN 2) ptH ∥ withSF "id" (litN 3) nJetsH

_ : result (share distinct) ≡ distinct
_ = refl

nested : Analysis Toy
nested = when (# "pass_trig") (when (# "is_barrel") ptH)

-- The fill is under one conjunction; the two counts stay where they were.
_ : result (optimise nested)
  ≡ ( tally "pass_trig" (# "pass_trig")
    ∥ guard (# "pass_trig") (tally "is_barrel" (# "is_barrel"))
    ∥ guard (andB (# "pass_trig") (# "is_barrel")) ptH )
_ = refl

_ : cutSites "" (result (optimise nested)) ≡ cutSites "" nested
_ = refl

_ : cutflowStream (result (optimise nested)) demoEvents
  ≡ cutflowStream nested demoEvents
_ = refl

-- The guarantee comes with the rewrite: any histogram content is unchanged.
_ : ∀ vs f es → observe f (evalStreamUnder vs verbose es)
              ≡ observe f (evalStreamUnder vs (result (share verbose)) es)
_ = ≋-observe (proof (share verbose))

-- A shared varied weight is merged like any other; a different shift is not.
sys : Analysis Toy
sys = withSF "id" (varied jes up (litN 2) (litN 3)) ptH
    ∥ withSF "id" (varied jes up (litN 2) (litN 3)) nJetsH
    ∥ withSF "id" (varied jes up (litN 2) (litN 4)) ptH

_ : result (share sys)
  ≡ ( withSF "id" (varied jes up (litN 2) (litN 3)) (ptH ∥ nJetsH)
    ∥ withSF "id" (varied jes up (litN 2) (litN 4)) ptH )
_ = refl

{-# OPTIONS --without-K --safe #-}

-- Pipelines (`HEP.DSL.Surface`): the analyses they build are those written by
-- hand, one pipeline on two bodies, a pipeline that changes the schema, and the
-- conditional scale factor.
module PipelineTests where

open import Data.Bool.Base using (true; false)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Maybe.Base using (nothing)
open import Data.Nat.Base using (ℕ)
open import Data.Rational.Base using (ℚ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Arrow using (idᵃ; _∷ᵉ_)
open import HEP.DSL.Surface
  using (Pipeline; _>>_; require; requireAs; applySFStep; inChannel; applyCondSF;
         letStep; alongStep; fillHist; scoped; runPipeline; buildAnalysis)
open import HEP.DSL.Step using (Once; stepOf; via; whereˢ; weighˢ; _⨾_)
open import HEP.Backend.Eval
open import HEP.Backend.Cutflow
open import HEP.Examples.Toy

private
  q : ℕ → ℚ
  q = fromℕℚ

  some : List (Event Toy)
  some = toyEvent 1 40 3 true true ∷ toyEvent 1 30 2 false true
       ∷ toyEvent 1 60 1 true false ∷ []

------------------------------------------------------------------------
-- The analysis built is the one written by hand
------------------------------------------------------------------------

private
  all : Analysis Toy
  all = buildAnalysis do
    inChannel "sr"
    require (# "pass_trig")
    scoped do
      requireAs "barrel" (# "is_barrel")
      fillHist "barrel_pt" ptAxis (# "pt")
    applySFStep "id" (litN 2)
    fillHist "pt" ptAxis (# "pt")

  byHand : Analysis Toy
  byHand =
    channel "sr"
      (when (# "pass_trig")
        (whenAs "barrel" (# "is_barrel") (hist1D "barrel_pt" ptAxis (# "pt") ∥ empty)
         ∥ withSF "id" (litN 2) (hist1D "pt" ptAxis (# "pt") ∥ empty)))

_ : all ≡ byHand
_ = refl

------------------------------------------------------------------------
-- One pipeline, two bodies
------------------------------------------------------------------------

private
  preselection : Pipeline Toy Toy
  preselection = do
    require (# "pass_trig")
    applySFStep "trig" (litN 2)

_ : runPipeline preselection ptH ≡ when (# "pass_trig") (withSF "trig" (litN 2) ptH)
_ = refl

_ : runPipeline preselection nJetsH ≡ when (# "pass_trig") (withSF "trig" (litN 2) nJetsH)
_ = refl

_ : stepOf preselection ≡ whereˢ (# "pass_trig") ⨾ weighˢ "trig" (litN 2)
_ = refl

-- No generator of it repeats a row, which is found by itself.
_ : Once preselection
_ = _

------------------------------------------------------------------------
-- A pipeline that changes the schema
------------------------------------------------------------------------

private
  Doubled : Schema
  Doubled = "pt2" ∶ num ∷ Toy

  doubled : Pipeline Toy Doubled
  doubled = do
    require (# "pass_trig")
    letStep "pt2" (mul (# "pt") (litN 2))
    require (ge (# "pt2") (litN 100))

  body : Analysis Doubled
  body = hist1D "pt2" ptAxis (# "pt2")

_ : evalStream (runPipeline doubled body) some
    ≡ mkFill "pt2" nothing ptAxis (q 120) (q 1) ∷ []
_ = refl

-- Two rows, the second on the new column.
_ : length (cutSites "" (runPipeline doubled body)) ≡ 2
_ = refl

_ : runPipeline (alongStep (mul (# "pt") (litN 2) ∷ᵉ idᵃ)) body
    ≡ runPipeline (letStep "pt2" (mul (# "pt") (litN 2))) body
_ = refl

------------------------------------------------------------------------
-- The conditional scale factor
------------------------------------------------------------------------

private
  inside : Analysis Toy
  inside = when (# "pass_trig") ptH

  stepped branched : Analysis Toy
  stepped  = runPipeline (applyCondSF (# "is_barrel") "id" (litN 2) (litN 3)) inside
  branched = condSF (# "is_barrel") "id" (litN 2) (litN 3) inside

_ : evalStream stepped some ≡ evalStream branched some
_ = refl

-- The row inside is declared once, not once in each arm.
_ : length (cutSites "" stepped) ≡ 2
_ = refl

_ : length (cutSites "" branched) ≡ 3
_ = refl

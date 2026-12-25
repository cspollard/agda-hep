{-# OPTIONS --without-K --safe #-}

-- Analyses equal by the laws of the free presheaf (`_≈ᵗ_`): one derivation, and
-- what it gives at once, with the order of the rows left out.
module EqualTests where

open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
open import Data.Product.Base using (_,_)
open import Function.Base using (_∋_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Sites using (cutSites)
open import HEP.DSL.Dependence using (fills)
open import HEP.DSL.Variations using (variations)
open import HEP.Examples.Toy
open import HEP.Semantics using (_≋_)
open import HEP.Semantics.Specification using (streamCutflowUnder; binContent)
open import HEP.Semantics.Meaning.Eval using (≈ᵗ-≋)
open import HEP.Semantics.Meaning.Equal

open FreeAnalyses using (_≈ᵗ_; tr; ⊕-comm; act-⊕)

private
  c : Expr Toy bool
  c = # "pass_trig"

  apart together : Analysis Toy
  apart    = guard c (when (# "is_barrel") ptH) ∥ guard c nJetsH
  together = guard c (nJetsH ∥ when (# "is_barrel") ptH)

  same : apart ≈ᵗ together
  same = tr (⊕-comm _ _) (FreeAnalyses.sy (act-⊕ _ _ _))

  _ : apart ≋ together
  _ = ≈ᵗ-≋ same

  _ : ∀ es → binContent nominal apart "pt" 4 es ≡ binContent nominal together "pt" 4 es
  _ = ≈ᵗ-binContent same nominal "pt" 4

  _ : ∀ es → streamCutflowUnder [] apart es ↭ streamCutflowUnder [] together es
  _ = ≈ᵗ-streamCutflow same []

  _ : fills "pt" "" apart ≡ fills "pt" "" together
  _ = refl

-- The variations are not kept, which is why they are a parameter.
private
  vanishes : guard (ge ptScaled (litN 25)) (Analysis Toy ∋ empty) ≈ᵗ empty
  vanishes = FreeAnalyses.act-none _

  _ : variations (guard (ge ptScaled (litN 25)) (Analysis Toy ∋ empty)) ≡ (jes , up) ∷ []
  _ = refl

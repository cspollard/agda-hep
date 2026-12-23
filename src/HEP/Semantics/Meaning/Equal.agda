{-# OPTIONS --without-K --safe #-}

-- Analyses equal by the laws of the free presheaf (`_≈ᵗ_`,
-- `HEP.Category.FreePresheaf`: sums are a commutative monoid, and a generator
-- keeps sums) give the same outputs of the specification: the same fills up to
-- order, the same histogram bins, and the same cutflow rows with the same
-- counts, up to the order of the rows.
--
-- The laws do not keep the variations an analysis mentions (`guard c empty` is
-- `empty`), so the variations to run are a parameter. That the evaluator fills
-- the same is `HEP.Semantics.Meaning.Eval.≈ᵗ-≋`.
module HEP.Semantics.Meaning.Equal where

open import Data.List.Base using (List; []; _∷_; [_]; map; concatMap)
import Data.List.Properties as LP
open import Data.List.Relation.Binary.Permutation.Propositional
  using (_↭_; refl; ↭-reflexive; ↭-trans)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties
  using (map⁺)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans; cong)

open import HEP.Category.CMon
open import HEP.Category.Bag using (concatMap⁺; concatMap-cong-↭)
open import HEP.Category.Fold using (BinMoments)
open import HEP.Core.Reducer
open import HEP.DSL.Types
open import HEP.DSL.Analysis using (Analysis; module FreeAnalyses)
open import HEP.DSL.Sites using (cutSites; cutSites-≈ᵗ)
open import HEP.DSL.Variations using (Universe; universes)
open import HEP.Semantics.Output
open import HEP.Semantics.Meaning
open import HEP.Semantics.Specification

open FreeAnalyses using (_≈ᵗ_)

private
  variable
    Γ   : Schema
    a b : Analysis Γ

  module Moments = Reduce momentsR
  module Cuts    = Reduce countsR

-- The bag of each event, hence every output made from bags.
≈ᵗ-bag : a ≈ᵗ b → ∀ u e → meaningEvent u a e ↭ meaningEvent u b e
≈ᵗ-bag q u e = meaning-≈ᵗ u q ([] , weight e) (row e)

≈ᵗ-eventFills : a ≈ᵗ b → ∀ vs e → eventFillsUnder vs a e ↭ eventFillsUnder vs b e
≈ᵗ-eventFills q vs e =
  concatMap-cong-↭ (λ u → concatMap⁺ (fills u) (≈ᵗ-bag q u e)) (universes vs)

≈ᵗ-streamFills : a ≈ᵗ b → ∀ vs es → streamFillsUnder vs a es ↭ streamFillsUnder vs b es
≈ᵗ-streamFills q vs es = concatMap-cong-↭ (≈ᵗ-eventFills q vs) es

-- A bin does not see the order of a bag.
≈ᵗ-binContent : a ≈ᵗ b → ∀ u h i es → binContent u a h i es ≡ binContent u b h i es
≈ᵗ-binContent {a = a} {b} q u h i es =
  trans (Moments.reduce-map end (meaningEvent u a) es)
    (trans (Moments.reduce-cong (λ e → cong endBin (⟦⟧-cong (binTotal h i) (≈ᵗ-bag q u e))) es)
           (sym (Moments.reduce-map end (meaningEvent u b) es)))
  where end = λ m → endBin (⟦ binTotal h i ⟧ʰ m)

-- Nor does the count of a row.
≈ᵗ-rowContent : a ≈ᵗ b → ∀ u K es → rowContent u a K es ≡ rowContent u b K es
≈ᵗ-rowContent {a = a} {b} q u K es =
  trans (Cuts.reduce-map (count K) (meaningEvent u a) es)
    (trans (Cuts.reduce-cong (λ e → ⟦⟧-cong (countAt K) (≈ᵗ-bag q u e)) es)
           (sym (Cuts.reduce-map (count K) (meaningEvent u b) es)))

-- The same rows are declared (`cutSites-≈ᵗ`), in some order.
≈ᵗ-cutTable : a ≈ᵗ b → ∀ u es → cutTable u a es ↭ cutTable u b es
≈ᵗ-cutTable {a = a} {b} q u es =
  ↭-trans (map⁺ _ (cutSites-≈ᵗ q ""))
    (↭-reflexive (LP.map-cong (λ K → cong (entryOf u K) (≈ᵗ-rowContent q u K es))
                              (cutSites "" b)))

≈ᵗ-streamCutflow : a ≈ᵗ b → ∀ vs es → streamCutflowUnder vs a es ↭ streamCutflowUnder vs b es
≈ᵗ-streamCutflow q vs es = concatMap-cong-↭ (λ u → ≈ᵗ-cutTable q u es) (universes vs)

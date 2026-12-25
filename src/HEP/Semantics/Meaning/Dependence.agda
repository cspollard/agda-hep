{-# OPTIONS --without-K --safe #-}

-- What a point can change in the specification.
--
--   * `meaning-unmentioned`: at a point whose variations the analysis does not use,
--     the bag of an event is the nominal one;
--   * `binContent-unreached`: a bin of a histogram that the point does not
--     reach is the nominal one;
--   * `rowContent-unselected`: a cutflow row is the nominal one at a point
--     that no cut or scale factor depends on, whatever it does to observables.
--
-- The first and last are `HEP.Semantics.Meaning.Nominal`, proved of `meaning`
-- itself. The statement for bins is here because it goes by way of the core.
module HEP.Semantics.Meaning.Dependence where

open import Data.Bool.Base using (false)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Dependence using (reaches)
open import HEP.Semantics.PerEvent using (bin-unreached)
open import HEP.Semantics.Specification
open import HEP.Semantics.Meaning.Core using (binState-content)
open import HEP.Semantics.Meaning.Nominal public
  using ( meaning-unmentioned; meaning-unselected; count-unselected; rowContent-unselected
        ; meaning-unlisted; binContent-unlisted; rowContent-unlisted; meaning-agree)

private
  variable
    Γ : Schema

------------------------------------------------------------------------
-- Histogram bins
------------------------------------------------------------------------

binContent-unreached
  : ∀ (a : Analysis Γ) π h → reaches a π h ≡ false → ∀ b es
  → binContent π a h b es ≡ binContent nominal a h b es
binContent-unreached a π h q b es =
  trans (sym (binState-content a π h b es))
    (trans (bin-unreached a π h q b es) (binState-content a nominal h b es))

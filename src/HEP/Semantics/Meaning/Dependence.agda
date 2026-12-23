{-# OPTIONS --without-K --safe #-}

-- What a variation can change in the specification.
--
--   * `meaning-unmentioned`: under a variation the analysis does not mention,
--     the bag of an event is the nominal one;
--   * `binContent-unreached`: a bin of a histogram that the variation does not
--     reach is the nominal one;
--   * `rowContent-unselected`: a cutflow row is the nominal one under a variation
--     that no cut or scale factor depends on, whatever it does to observables.
--
-- The first and last are `HEP.Semantics.Meaning.Nominal`, proved of `meaning`
-- itself. The statement for bins is here because it goes by way of the core.
module HEP.Semantics.Meaning.Dependence where

open import Data.Bool.Base using (false)
open import Data.Maybe.Base using (just; nothing)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Dependence using (reaches)
open import HEP.Semantics.PerEvent using (bin-unreached)
open import HEP.Semantics.Specification
open import HEP.Semantics.Meaning.Core using (binState-content)
open import HEP.Semantics.Meaning.Nominal public
  using ( meaning-unmentioned; meaning-unselected; count-unselected; rowContent-unselected
        ; meaning-unlisted; binContent-unlisted; rowContent-unlisted)

private
  variable
    Γ : Schema

------------------------------------------------------------------------
-- Histogram bins
------------------------------------------------------------------------

binContent-unreached
  : ∀ (a : Analysis Γ) v h → reaches a v h ≡ false → ∀ b es
  → binContent (just v) a h b es ≡ binContent nothing a h b es
binContent-unreached a v h q b es =
  trans (sym (binState-content a (just v) h b es))
    (trans (bin-unreached a v h q b es) (binState-content a nothing h b es))

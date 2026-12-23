{-# OPTIONS --without-K --safe #-}

-- Transport (`docs/Categories.md`, "Arrows"): what an analysis of `Δ`, moved to `Γ`
-- by an arrow `f` (`along f`, which is `via (arrˢ f)`), does on an event of `Γ`
-- is what it did on the event of `Δ` that `f` makes of it.
--
--   * `transport-fills`: the fills, in the same order, in every universe;
--   * `transport-binState`: the histogram bins of a stream, per universe;
--   * `transport-cutflow`: the cutflow entries, names and counts.
--
-- The arrow is a generator of the syntax. The fills and the cutflow are so by
-- what the evaluators do for it (`eval-arr`, `cut-arr`), and the bins by what
-- `meaning` does (`meaning-arr`).
module HEP.Semantics.Transport where

open import Data.List.Base using (List; []; _∷_; map)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Rename
open import HEP.DSL.Arrow
open import HEP.DSL.Variations using (Universe)
open import HEP.DSL.Sites public using (cutSites-rename)
open import HEP.Backend.Eval
open import HEP.Backend.Cutflow
open import HEP.Category.CMon using (⟦_⟧ʰ)
open import HEP.Core.Program using (binState; runEvents; endBin; module Moments)
open import HEP.Core.Elaborate using (elaborate)
open import HEP.Semantics
open import HEP.Semantics.Arrow
open import HEP.Semantics.Meaning using (meaning-arr)
open import HEP.Semantics.Meaning.Eval using (meaningEvent)
open import HEP.Semantics.Specification using (binTotal)
open import HEP.Semantics.Meaning.Core using (binState-meaning)
open import HEP.Semantics.Cutflow using (cutflow; cut-arr)

private variable
  Γ Δ : Schema

transport-fills
  : (f : Γ ⇒ Δ) (a : Analysis Δ) → ∀ r p w u
  → ⟦ along f a ⟧ (mkCtx r p w u) ≡ ⟦ a ⟧ (mkCtx (⟦ f ⟧⇒ u r) p w u)
transport-fills f a r p w u = eval-arr f a r p w u

-- The event of `Δ` that `f` makes of an event of `Γ`, in one universe.
arrowEvent : Γ ⇒ Δ → Universe → Event Γ → Event Δ
arrowEvent f u e = mkEvent (weight e) (⟦ f ⟧⇒ u (row e))

transport-binState
  : (f : Γ ⇒ Δ) (a : Analysis Δ) → ∀ u h b es
  → binState h b (runEvents u (elaborate (along f a)) es)
    ≡ binState h b (runEvents u (elaborate a) (map (arrowEvent f u) es))
transport-binState f a u h b es =
  trans (binState-meaning (along f a) u h b es)
    (trans (Moments.reduce-cong
             (λ e → cong (λ m → endBin (⟦ binTotal h b ⟧ʰ m))
                         (meaning-arr u f a ([] , weight e) (row e)))
             es)
      (trans (sym (Moments.reduce-map
                    (λ e → endBin (⟦ binTotal h b ⟧ʰ (meaningEvent u a e)))
                    (arrowEvent f u) es))
             (sym (binState-meaning a u h b (map (arrowEvent f u) es)))))

transport-cutflow
  : (f : Γ ⇒ Δ) (a : Analysis Δ) → ∀ r p w u q
  → cutflow (along f a) (mkCutCtx r p w u q)
    ≡ cutflow a (mkCutCtx (⟦ f ⟧⇒ u r) p w u q)
transport-cutflow f a r p w u q = cut-arr f a r p w u q

{-# OPTIONS --without-K --safe #-}

-- Transport (`docs/Categories.md` §9.4): what an analysis of `Δ`, moved to `Γ`
-- by an arrow `f` (`along f`, which is `via (arrˢ f)`), does on an event of `Γ`
-- is what it did on the event of `Δ` that `f` makes of it.
--
--   * `transport-fills`: the fills, in the same order, in every universe;
--   * `transport-binState`: the histogram bins of a stream, per universe;
--   * `transport-cutflow`: the cutflow entries, names and counts.
--
-- The arrow is a generator of the syntax, so the fills and the cutflow are so by
-- definition, and the bins because `meaning` is (`meaning-arr`).
module HEP.Semantics.Transport where

open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Rename
open import HEP.DSL.Arrow
open import HEP.DSL.Variations using (Universe)
open import HEP.Backend.Eval
open import HEP.Backend.Cutflow
open import HEP.Category.CMon using (⟦_⟧ʰ)
open import HEP.Core.Program using (binState; runEvents; endBin; module Moments)
open import HEP.Core.Elaborate using (elaborate)
open import HEP.Semantics
open import HEP.Semantics.Arrow
open import HEP.Semantics.Meaning using (meaning-arr)
open import HEP.Semantics.Meaning.Eval using (meaningEvent)
open import HEP.Semantics.Meaning.Core using (binState-meaning; binTotal)
open import HEP.Semantics.Cutflow using (cutflow)

private variable
  Γ Δ : Schema

transport-fills
  : (f : Γ ⇒ Δ) (a : Analysis Δ) → ∀ r p w u
  → ⟦ along f a ⟧ (mkCtx r p w u) ≡ ⟦ a ⟧ (mkCtx (⟦ f ⟧⇒ u r) p w u)
transport-fills f a r p w u = refl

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
             (λ e → cong (λ m → endBin (⟦ binTotal u h b ⟧ʰ m))
                         (meaning-arr u f a ([] , weight e) (row e)))
             es)
      (trans (sym (Moments.reduce-map
                    (λ e → endBin (⟦ binTotal u h b ⟧ʰ (meaningEvent u a e)))
                    (arrowEvent f u) es))
             (sym (binState-meaning a u h b (map (arrowEvent f u) es)))))

transport-cutflow
  : (f : Γ ⇒ Δ) (a : Analysis Δ) → ∀ r p w u q
  → cutflow (along f a) (mkCutCtx r p w u q)
    ≡ cutflow a (mkCutCtx (⟦ f ⟧⇒ u r) p w u q)
transport-cutflow f a r p w u q = refl

------------------------------------------------------------------------
-- The cuts of a renamed analysis
------------------------------------------------------------------------

-- A renaming keeps the names of the rows.
cutSites-rename : (ρ : Ren Γ Δ) (a : Analysis Δ) → ∀ p
                → cutSites p (renameᵃ ρ a) ≡ cutSites p a
cutSites-rename ρ empty          p = refl
cutSites-rename ρ (a ∥ b)        p =
  cong₂ _++_ (cutSites-rename ρ a p) (cutSites-rename ρ b p)
cutSites-rename ρ (channel s a)  p = cutSites-rename ρ a (joinPath p s)
cutSites-rename ρ (guard c a)    p = cutSites-rename ρ a p
cutSites-rename ρ (tally n c)    p = refl
cutSites-rename ρ (withSF k w a) p = cutSites-rename ρ a p
cutSites-rename ρ (hist1D n x e) p = refl
cutSites-rename ρ (each {fs} {vs} c es a) p =
  cutSites-rename (innerʳ fs (underʳ vs ρ)) a p
cutSites-rename ρ (bind {vs} es a) p = cutSites-rename (underʳ vs ρ) a p
cutSites-rename ρ (along f a)    p = refl

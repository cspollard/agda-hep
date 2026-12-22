{-# OPTIONS --without-K --safe #-}

-- Transport (`docs/Categories.md` §9.4): what an analysis of `Δ`, moved to `Γ`
-- by an arrow `f` (`along f`, which is `via (arrˢ f)`), does on an event of `Γ`
-- is what it did on the event of `Δ` that `f` makes of it.
--
--   * `transport-fills`: the fills, in the same order, in every universe;
--   * `transport-binState`: the histogram bins of a stream, per universe;
--   * `transport-cutflow`: the cutflow entries, names and counts.
module HEP.Semantics.Transport where

open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Rename
open import HEP.DSL.Arrow
open import HEP.DSL.Step using (along)
open import HEP.DSL.Variations using (Universe)
open import HEP.Backend.Eval
open import HEP.Backend.Cutflow
open import HEP.Core.Program using (binState; runEvents; histState; endBin; run)
open import HEP.Core.Elaborate using (elaborate)
open import HEP.Core.Reducer using (Reducer; momentsR)
open import HEP.Semantics
open import HEP.Semantics.Core using (core-fills; only-fills; fillEmission)
open import HEP.Semantics.Arrow
open import HEP.Semantics.Rename
open import HEP.Semantics.Cutflow using (cutflow)

private variable
  Γ Δ : Schema

-- The row that `f` binds, read through `columnsOf`, is the row of `f`.
arrow-reads : (f : Γ ⇒ Δ) (u : Universe) (r : Row Γ)
            → Reads (columnsOf f) (bindRow (evalExprs u r (valuesOf f)) r) (⟦ f ⟧⇒ u r)
arrow-reads f u r x =
  trans (pull-reads (columnsOf f) _ x) (cong (λ r′ → lookupRow r′ x) (arrow-pull f u r))

transport-fills
  : (f : Γ ⇒ Δ) (a : Analysis Δ) → ∀ r p w u
  → ⟦ along f a ⟧ (mkCtx r p w u) ≡ ⟦ a ⟧ (mkCtx (⟦ f ⟧⇒ u r) p w u)
transport-fills f a r p w u =
  rename-fills (columnsOf f) _ _ (arrow-reads f u r) a p w u

-- The event of `Δ` that `f` makes of an event of `Γ`, in one universe.
arrowEvent : Γ ⇒ Δ → Universe → Event Γ → Event Δ
arrowEvent f u e = mkEvent (weight e) (⟦ f ⟧⇒ u (row e))

private
  transport-histState
    : (f : Γ ⇒ Δ) (a : Analysis Δ) → ∀ u h b (e : Event Γ)
    → histState h b (run u (row e) (weight e) (elaborate (along f a)))
      ≡ histState h b (run u (⟦ f ⟧⇒ u (row e)) (weight e) (elaborate a))
  transport-histState f a u h b e =
    trans (fills (along f a) (row e))
      (trans (cong (λ l → histState h b (map fillEmission l))
                   (transport-fills f a (row e) "" (weight e) u))
             (sym (fills a (⟦ f ⟧⇒ u (row e)))))
    where
      fills : ∀ {Θ} (x : Analysis Θ) r
            → histState h b (run u r (weight e) (elaborate x))
              ≡ histState h b (map fillEmission (⟦ x ⟧ (mkCtx r "" (weight e) u)))
      fills x r =
        trans (only-fills h b (run u r (weight e) (elaborate x)))
              (cong (histState h b) (core-fills x "" 0 r (weight e) u))

transport-binState
  : (f : Γ ⇒ Δ) (a : Analysis Δ) → ∀ u h b es
  → binState h b (runEvents u (elaborate (along f a)) es)
    ≡ binState h b (runEvents u (elaborate a) (map (arrowEvent f u) es))
transport-binState f a u h b []       = refl
transport-binState f a u h b (e ∷ es) =
  cong₂ (Reducer._∙_ momentsR)
        (cong endBin (transport-histState f a u h b e))
        (transport-binState f a u h b es)

transport-cutflow
  : (f : Γ ⇒ Δ) (a : Analysis Δ) → ∀ r p w u q
  → cutflow (along f a) (mkCutCtx r p w u q)
    ≡ cutflow a (mkCutCtx (⟦ f ⟧⇒ u r) p w u q)
transport-cutflow f a r p w u q =
  rename-cutflow (columnsOf f) _ _ (arrow-reads f u r) a p w u q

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

{-# OPTIONS --without-K --safe #-}

-- Transport (`docs/Categories.md` §9.4): what an analysis of `Δ`, moved to `Γ`
-- by an arrow `f` (`along f`, which is `via (arrˢ f)`), does on an event of `Γ`
-- is what it did on the event of `Δ` that `f` makes of it.
--
--   * `transport-fills`: the fills, in the same order, in every universe;
--   * `transport-binState`: the histogram bins of a stream, per universe;
--   * `transport-rows`: the cutflow counts, row by row;
--   * `transport-cutflow`: the cutflow entries, if the arrow keeps the names of
--     the collections.
module HEP.Semantics.Transport where

open import Data.List.Base using (List; []; _∷_; _++_; map; length)
open import Data.List.Properties using (length-++)
open import Data.Nat.Base using (_+_)
open import Data.Product.Base using (_,_)
open import Data.String.Base using (String)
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
open import HEP.Semantics.Core using (core-fills; only-fills; fillEmission; rows)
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

transport-rows
  : (f : Γ ⇒ Δ) (a : Analysis Δ) → ∀ r p w u q
  → rows (cutflow (along f a) (mkCutCtx r p w u q))
    ≡ rows (cutflow a (mkCutCtx (⟦ f ⟧⇒ u r) p w u q))
transport-rows f a r p w u q =
  rename-rows (columnsOf f) _ _ (arrow-reads f u r) a p w u q

transport-cutflow
  : (f : Γ ⇒ Δ) → KeepsNames (columnsOf f) → (a : Analysis Δ) → ∀ r p w u q
  → cutflow (along f a) (mkCutCtx r p w u q)
    ≡ cutflow a (mkCutCtx (⟦ f ⟧⇒ u r) p w u q)
transport-cutflow f names a r p w u q =
  rename-cutflow (columnsOf f) names _ _ (arrow-reads f u r) a p w u q

------------------------------------------------------------------------
-- The cuts of a renamed analysis
------------------------------------------------------------------------

-- As many as before, under any renaming.
length-cutSites-rename : (ρ : Ren Γ Δ) (a : Analysis Δ) → ∀ p
                       → length (cutSites p (renameᵃ ρ a)) ≡ length (cutSites p a)
length-cutSites-rename ρ empty          p = refl
length-cutSites-rename ρ (a ∥ b)        p =
  trans (length-++ (cutSites p (renameᵃ ρ a)))
    (trans (cong₂ _+_ (length-cutSites-rename ρ a p) (length-cutSites-rename ρ b p))
           (sym (length-++ (cutSites p a))))
length-cutSites-rename ρ (channel s a)  p = length-cutSites-rename ρ a (joinPath p s)
length-cutSites-rename ρ (guard c a)    p = length-cutSites-rename ρ a p
length-cutSites-rename ρ (tally c)      p = refl
length-cutSites-rename ρ (withSF k w a) p = length-cutSites-rename ρ a p
length-cutSites-rename ρ (hist1D n x e) p = refl
length-cutSites-rename ρ (each {fs} {vs} c es a) p =
  length-cutSites-rename (innerʳ fs (underʳ vs ρ)) a p
length-cutSites-rename ρ (bind {vs} es a) p = length-cutSites-rename (underʳ vs ρ) a p

-- The same ones, if the renaming keeps names.
cutSites-rename : (ρ : Ren Γ Δ) → KeepsNames ρ → (a : Analysis Δ) → ∀ p
                → cutSites p (renameᵃ ρ a) ≡ cutSites p a
cutSites-rename ρ h empty          p = refl
cutSites-rename ρ h (a ∥ b)        p =
  cong₂ _++_ (cutSites-rename ρ h a p) (cutSites-rename ρ h b p)
cutSites-rename ρ h (channel s a)  p = cutSites-rename ρ h a (joinPath p s)
cutSites-rename ρ h (guard c a)    p = cutSites-rename ρ h a p
cutSites-rename ρ h (tally c)      p = cong (λ n → (p , n) ∷ []) (show-rename ρ h c)
cutSites-rename ρ h (withSF k w a) p = cutSites-rename ρ h a p
cutSites-rename ρ h (hist1D n x e) p = refl
cutSites-rename ρ h (each {fs} {vs} c es a) p =
  cutSites-rename (innerʳ fs (underʳ vs ρ)) (keeps-inner fs {underʳ vs ρ} (keeps-under vs {ρ} h)) a p
cutSites-rename ρ h (bind {vs} es a) p =
  cutSites-rename (underʳ vs ρ) (keeps-under vs {ρ} h) a p

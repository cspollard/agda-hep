{-# OPTIONS --without-K --safe #-}

-- What an arrow between schemas means (`docs/Categories.md` §9.1): a function
-- on rows, one for each universe.
--
--   * `lookup-val`, `lookup-coll`: column by column, what it holds;
--   * `arrow-fromRen`: the arrow of a renaming reads the row through it;
--   * `arrow-id`: the identity arrow is the identity function.
--
-- Nothing yet acts on an analysis by an arrow: that needs `bind` (§9.3). For a
-- renaming it does, and `HEP.Semantics.Rename` has the theorems.
module HEP.Semantics.Arrow where

open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans)

open import HEP.DSL.Types
open import HEP.DSL.Rename
open import HEP.DSL.Arrow
open import HEP.DSL.Variations using (Universe)
open import HEP.Backend.Eval using (evalExpr)
open import HEP.Semantics.Rename using (pull; pull-id)

private variable
  Γ Δ : Schema
  τ   : BTy
  fs  : Fields

⟦_⟧⇒ : Γ ⇒ Δ → Universe → Row Γ → Row Δ
⟦ [] ⟧⇒     u r = []
⟦ e ∷ᵉ f ⟧⇒ u r = evalExpr u r e ∷ ⟦ f ⟧⇒ u r
⟦ x ∷ᶜ f ⟧⇒ u r = lookupRow r x ∷ ⟦ f ⟧⇒ u r

lookup-val : (f : Γ ⇒ Δ) → ∀ u r (x : Ref Δ (val τ))
           → lookupRow (⟦ f ⟧⇒ u r) x ≡ evalExpr u r (exprAt f x)
lookup-val (e ∷ᵉ f) u r here      = refl
lookup-val (_ ∷ᵉ f) u r (there x) = lookup-val f u r x
lookup-val (_ ∷ᶜ f) u r (there x) = lookup-val f u r x

lookup-coll : (f : Γ ⇒ Δ) → ∀ u r (x : Ref Δ (objs fs))
            → lookupRow (⟦ f ⟧⇒ u r) x ≡ lookupRow r (collAt f x)
lookup-coll (y ∷ᶜ f) u r here      = refl
lookup-coll (_ ∷ᵉ f) u r (there x) = lookup-coll f u r x
lookup-coll (_ ∷ᶜ f) u r (there x) = lookup-coll f u r x

arrow-fromRen : (ρ : Ren Γ Δ) → ∀ u r → ⟦ fromRen ρ ⟧⇒ u r ≡ pull ρ r
arrow-fromRen []                      u r = refl
arrow-fromRen (_∷_ {c = val _} x ρ)  u r = cong (lookupRow r x ∷_) (arrow-fromRen ρ u r)
arrow-fromRen (_∷_ {c = objs _} x ρ) u r = cong (lookupRow r x ∷_) (arrow-fromRen ρ u r)

arrow-id : ∀ u (r : Row Γ) → ⟦ idᵃ ⟧⇒ u r ≡ r
arrow-id u r = trans (arrow-fromRen idʳ u r) (pull-id r)

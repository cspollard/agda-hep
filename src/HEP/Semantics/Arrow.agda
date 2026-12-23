{-# OPTIONS --without-K --safe #-}

-- What an arrow between schemas means (`docs/Categories.md` §9.1): `⟦ f ⟧⇒`, a
-- function on rows for each universe, which is the reference evaluator's
-- (`HEP.Backend.Eval`).
--
--   * `lookup-val`, `lookup-coll`: column by column, what it holds;
--   * `arrow-fromRen`: the arrow of a renaming reads the row through it;
--   * `arrow-id`: the identity arrow is the identity function;
--   * `arrow-rename`: an arrow with renamed sources reads the row the renaming
--     reads;
--   * `arrow-reads`: what the arrow binds, read through `columnsOf`, is the row
--     of the arrow. So the core's binding and renaming emit what the program
--     emits on that row (`run-along`).
module HEP.Semantics.Arrow where

open import Data.List.Base using () renaming (_++_ to _++ˡ_)
open import Data.Rational.Base using (ℚ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans)

open import HEP.DSL.Types
open import HEP.DSL.Renaming
open import HEP.DSL.Arrow
open import HEP.DSL.Variations using (Universe)
open import HEP.Backend.Eval using (evalExpr; evalExprs)
open import HEP.Backend.Eval public using (⟦_⟧⇒)
open import HEP.Core.Program using (Program; run; define)
open import HEP.Core.Rename using (renameᵖ)
open import HEP.Semantics.Reads

private variable
  Γ Δ : Schema
  τ   : BTy
  fs  : Fields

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

pull-wk : ∀ {n d} {v : ⟦ d ⟧ᶜ} (ρ : Ren Γ Δ) (r : Row Γ)
        → pull (wk {d = column n d} ρ) (v ∷ r) ≡ pull ρ r
pull-wk []      r = refl
pull-wk (x ∷ ρ) r = cong (lookupRow r x ∷_) (pull-wk ρ r)

arrow-pull : (f : Γ ⇒ Δ) (u : Universe) (r : Row Γ)
           → pull (columnsOf f) (bindRow (evalExprs u r (valuesOf f)) r) ≡ ⟦ f ⟧⇒ u r
arrow-pull []       u r = refl
arrow-pull (e ∷ᵉ f) u r =
  cong (evalExpr u r e ∷_) (trans (pull-wk (columnsOf f) _) (arrow-pull f u r))
arrow-pull (_∷ᶜ_ {Δ = Δ} x f) u r =
  cong₂ _∷_ (lookup-past (scalarFields Δ) _ r x) (arrow-pull f u r)

arrow-rename : ∀ {Θ} (ρ : Ren Γ Θ) r r′ → Reads ρ r r′ → (f : Θ ⇒ Δ) → ∀ u
             → ⟦ renameArr ρ f ⟧⇒ u r ≡ ⟦ f ⟧⇒ u r′
arrow-rename ρ r r′ q []       u = refl
arrow-rename ρ r r′ q (e ∷ᵉ f) u =
  cong₂ _∷_ (rename-eval u ρ r r′ q e) (arrow-rename ρ r r′ q f u)
arrow-rename ρ r r′ q (x ∷ᶜ f) u = cong₂ _∷_ (q x) (arrow-rename ρ r r′ q f u)

arrow-reads : (f : Γ ⇒ Δ) (u : Universe) (r : Row Γ)
            → Reads (columnsOf f) (bindRow (evalExprs u r (valuesOf f)) r) (⟦ f ⟧⇒ u r)
arrow-reads f u r x =
  trans (pull-reads (columnsOf f) _ x) (cong (λ r′ → lookupRow r′ x) (arrow-pull f u r))

run-along : (f : Γ ⇒ Δ) (p : Program Δ) → ∀ u r (w : ℚ)
          → run u r w (define (valuesOf f) (renameᵖ (columnsOf f) p)) ≡ run u (⟦ f ⟧⇒ u r) w p
run-along f p u r w = run-rename u (columnsOf f) _ _ (arrow-reads f u r) w p

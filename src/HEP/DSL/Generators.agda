{-# OPTIONS --without-K --safe #-}

-- The generating steps and the leaves of analyses, over the schemas and
-- expressions of the DSL. Analyses are the free presheaf of commutative monoids
-- on these leaves, over the free category on these steps
-- (`HEP.Category.FreePresheaf`; `HEP.DSL.Analysis`).
--
-- `bindᵍ es`, and `eachᵍ` with values, are generators of their own although an
-- arrow could say the same: an arrow gives every column of its schema, so the
-- kernels would copy each scalar column and print differently. The meaning of
-- all the generators is one function (`gen`, `HEP.Semantics.Generators`).
module HEP.DSL.Generators where

open import Data.List.Base using () renaming (_++_ to _++ˡ_)
open import Data.Nat.Base using (ℕ)
open import Data.Quiver using (Quiver)
open import Data.String.Base using (String)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality using (_≡_; isEquivalence)

open import HEP.DSL.Types
open import HEP.DSL.Expr using (Expr; Exprs)
open import HEP.DSL.Arrow using (_⇒_)

-- One step from `Γ`.
data Gen (Γ : Schema) : Schema → Set where
  -- Into a named channel.
  withinᵍ : String → Gen Γ Γ
  -- A silent cut.
  keepᵍ   : Expr Γ bool → Gen Γ Γ
  -- A scale factor, in a slot.
  weighᵍ  : ℕ → Expr Γ num → Gen Γ Γ
  -- A pure map between schemas.
  arrᵍ    : ∀ {Δ} → Γ ⇒ Δ → Gen Γ Δ
  -- Once per object of a collection, with values computed once per event.
  eachᵍ   : ∀ {fs vs} → Ref Γ (objs fs) → Exprs Γ vs → Gen Γ (inner fs (vars vs ++ˡ Γ))
  -- New scalar columns, in front of the schema.
  bindᵍ   : ∀ {vs} → Exprs Γ vs → Gen Γ (vars vs ++ˡ Γ)

-- What can be recorded.
data Leaf (Γ : Schema) : Set where
  -- A 1D histogram fill: name, axis, observable.
  histᵍ  : String → Axis → Expr Γ num → Leaf Γ
  -- A cutflow row: its name, and the condition counted.
  tallyᵍ : String → Expr Γ bool → Leaf Γ

Gens : Quiver 0ℓ 0ℓ 0ℓ
Gens = record { Obj = Schema ; _⇒_ = Gen ; _≈_ = _≡_ ; equiv = isEquivalence }

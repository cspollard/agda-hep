{-# OPTIONS --without-K --safe #-}

-- Pure arrows between schemas (`docs/Categories.md` §9.1): for each column of
-- `Δ`, how to get it from `Γ`. A scalar column is an expression. A collection
-- is only passed on, whole. What an arrow means is in `HEP.Semantics.Arrow`.
--
-- Arrows are not composed here: the composite of two need not be an arrow
-- (§9.2).
module HEP.DSL.Arrow where

open import Data.List.Base using ([]; _∷_)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Rename

private variable
  Γ Δ : Schema
  τ   : BTy
  fs  : Fields

infix 3 _⇒_
infixr 5 _∷ᵉ_ _∷ᶜ_

data _⇒_ (Γ : Schema) : Schema → Set where
  []   : Γ ⇒ []
  -- A scalar column, from an expression.
  _∷ᵉ_ : ∀ {n τ Δ} → Expr Γ τ → Γ ⇒ Δ → Γ ⇒ (n ∶ τ ∷ Δ)
  -- A collection, from a collection of `Γ`.
  _∷ᶜ_ : ∀ {n fs Δ} → Ref Γ (objs fs) → Γ ⇒ Δ → Γ ⇒ (n ∶* fs ∷ Δ)

-- A renaming is the arrow whose columns are references.
fromRen : Ren Γ Δ → Γ ⇒ Δ
fromRen []                   = []
fromRen (_∷_ {c = val _} x ρ)  = col x ∷ᵉ fromRen ρ
fromRen (_∷_ {c = objs _} x ρ) = x ∷ᶜ fromRen ρ

idᵃ : Γ ⇒ Γ
idᵃ = fromRen idʳ

-- How each column is got.
exprAt : Γ ⇒ Δ → Ref Δ (val τ) → Expr Γ τ
exprAt (e ∷ᵉ f) here      = e
exprAt (_ ∷ᵉ f) (there x) = exprAt f x
exprAt (_ ∷ᶜ f) (there x) = exprAt f x

collAt : Γ ⇒ Δ → Ref Δ (objs fs) → Ref Γ (objs fs)
collAt (y ∷ᶜ f) here      = y
collAt (_ ∷ᵉ f) (there x) = collAt f x
collAt (_ ∷ᶜ f) (there x) = collAt f x

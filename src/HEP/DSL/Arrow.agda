{-# OPTIONS --without-K --safe #-}

-- Pure arrows between schemas (`docs/Categories.md` §9.1): for each column of
-- `Δ`, how to get it from `Γ`. A scalar column is an expression. A collection
-- is only passed on, whole. What an arrow means is in `HEP.Semantics.Arrow`.
--
-- An arrow acts on an analysis of `Δ` by binding its scalar columns
-- (`valuesOf`) and renaming the analysis to read them (`columnsOf`); that is
-- `arr` in `HEP.DSL.Step`.
--
-- Arrows are not composed here: the composite of two need not be an arrow
-- (§9.2).
module HEP.DSL.Arrow where

open import Data.List.Base using ([]; _∷_) renaming (_++_ to _++ˡ_)
open import Data.Product.Base using (_,_)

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

------------------------------------------------------------------------
-- An arrow as a binding and a renaming
------------------------------------------------------------------------

-- The scalar columns of a schema, as fields.
scalarFields : Schema → Fields
scalarFields []                     = []
scalarFields (column n (val τ) ∷ Δ)  = (n , τ) ∷ scalarFields Δ
scalarFields (column _ (objs _) ∷ Δ) = scalarFields Δ

-- What the arrow binds, under the names of `Δ`.
valuesOf : Γ ⇒ Δ → Exprs Γ (scalarFields Δ)
valuesOf []              = done
valuesOf (_∷ᵉ_ {n} e f)  = n ≔ e ⨾ valuesOf f
valuesOf (_ ∷ᶜ f)        = valuesOf f

-- Past one more column.
wk : ∀ {d} → Ren Γ Δ → Ren (d ∷ Γ) Δ
wk []      = []
wk (x ∷ ρ) = there x ∷ wk ρ

-- Where each column of `Δ` is read after binding: a scalar from the bound
-- values, a collection from `Γ`.
columnsOf : Γ ⇒ Δ → Ren (vars (scalarFields Δ) ++ˡ Γ) Δ
columnsOf []                 = []
columnsOf (e ∷ᵉ f)           = here ∷ wk (columnsOf f)
columnsOf (_∷ᶜ_ {Δ = Δ} x f) = past (scalarFields Δ) x ∷ columnsOf f

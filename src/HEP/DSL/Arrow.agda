{-# OPTIONS --without-K --safe #-}

-- Pure arrows between schemas (`docs/Language.md`): for each
-- column of `Δ`, how to get it from `Γ`. A scalar column is an expression. A
-- collection is only passed on, whole, at the same maximum or a larger one. An
-- arrow is one generator of the steps (`HEP.DSL.Generators`); what it means on a
-- row is `⟦_⟧⇒` (`HEP.Semantics.Expr`).
--
--   * A renaming acts on an arrow by renaming its columns' sources
--     (`renameArr`), and that action is one (`renameArr-id`, `renameArr-∘`).
--   * For the core, which has no arrows, an arrow is a binding of its scalar
--     columns (`valuesOf`) and a renaming that reads them (`columnsOf`).
--
-- Arrows are not composed here: the composite of two need not be an arrow.
module HEP.DSL.Arrow where

open import Data.Bool.Base using (T)
open import Data.List.Base using ([]; _∷_) renaming (_++_ to _++ˡ_)
open import Data.Nat.Base using (ℕ; _≤ᵇ_)
open import Data.Product.Base using (_,_)
open import Data.String.Base using (String; _++_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂)

open import HEP.DSL.Types
open import HEP.DSL.Expr
  using (Expr; Exprs; col; done; _≔_⨾_; showExpr)
open import HEP.DSL.Renaming

private variable
  Γ Δ : Schema
  τ   : BTy
  fs  : Fields
  c   : CTy

infix 3 _⇒_
infixr 5 _∷ᵉ_ _∷≤_ _∷ᶜ_

data _⇒_ (Γ : Schema) : Schema → Set where
  []   : Γ ⇒ []
  -- A scalar column, from an expression.
  _∷ᵉ_ : ∀ {n τ Δ} → Expr Γ τ → Γ ⇒ Δ → Γ ⇒ (n ∶ τ ∷ Δ)
  -- A collection, from one of `Γ` whose maximum is not larger.
  _∷≤_ : ∀ {n m fs Δ} → Within Γ m fs → Γ ⇒ Δ → Γ ⇒ (n ∶* fs atMost m ∷ Δ)

-- The same, for maxima that are known: `#* "jets" ∷ᶜ f`.
_∷ᶜ_ : ∀ {n k m} → Ref Γ (objs k fs) → {_ : T (k ≤ᵇ m)} → Γ ⇒ Δ → Γ ⇒ (n ∶* fs atMost m ∷ Δ)
_∷ᶜ_ x {p} f = passed x {p} ∷≤ f

-- A renaming is the arrow whose columns are references.
fromRen : Ren Γ Δ → Γ ⇒ Δ
fromRen []                   = []
fromRen (_∷_ {c = val _} x ρ)  = col x ∷ᵉ fromRen ρ
fromRen (_∷_ {c = objs _ _} x ρ) = x ∷≤ fromRen ρ

idᵃ : Γ ⇒ Γ
idᵃ = fromRen idʳ

-- How each column is got.
exprAt : Γ ⇒ Δ → Ref Δ (val τ) → Expr Γ τ
exprAt (e ∷ᵉ f) here      = e
exprAt (_ ∷ᵉ f) (there x) = exprAt f x
exprAt (_ ∷≤ f) (there x) = exprAt f x

collAt : ∀ {m} → Γ ⇒ Δ → Ref Δ (objs m fs) → Within Γ m fs
collAt (y ∷≤ f) here      = y
collAt (_ ∷ᵉ f) (there x) = collAt f x
collAt (_ ∷≤ f) (there x) = collAt f x

-- The row an arrow makes, given what expressions on the row evaluate to.
readArr : (∀ {τ} → Expr Γ τ → ⟦ τ ⟧ᵀ) → Row Γ → Γ ⇒ Δ → Row Δ
readArr value r []       = []
readArr value r (e ∷ᵉ f) = value e ∷ readArr value r f
readArr value r (x ∷≤ f) = lookupSource r x ∷ readArr value r f

-- Each column and what it is got from, for printing.
showArr : Γ ⇒ Δ → String
showArr []                   = ""
showArr (_∷ᵉ_ {n} e [])      = n ++ " := " ++ showExpr e
showArr (_∷ᵉ_ {n} e f)       = n ++ " := " ++ showExpr e ++ ", " ++ showArr f
showArr (_∷≤_ {n} x [])      = n ++ " := " ++ refName (source x)
showArr (_∷≤_ {n} x f)       = n ++ " := " ++ refName (source x) ++ ", " ++ showArr f

------------------------------------------------------------------------
-- Renaming the sources
------------------------------------------------------------------------

private variable
  Θ : Schema

renameArr : Ren Θ Γ → Γ ⇒ Δ → Θ ⇒ Δ
renameArr ρ []       = []
renameArr ρ (e ∷ᵉ f) = rename ρ e ∷ᵉ renameArr ρ f
renameArr ρ (x ∷≤ f) = through (ren ρ) x ∷≤ renameArr ρ f

renameArr-id : (f : Γ ⇒ Δ) → renameArr idʳ f ≡ f
renameArr-id []       = refl
renameArr-id (e ∷ᵉ f) = cong₂ _∷ᵉ_ (rename-id e) (renameArr-id f)
renameArr-id (x ∷≤ f) = cong₂ _∷≤_ (through-id x) (renameArr-id f)

renameArr-∘ : ∀ {Λ} (ρ : Ren Λ Θ) (σ : Ren Θ Γ) (f : Γ ⇒ Δ)
            → renameArr (ρ ∘ʳ σ) f ≡ renameArr ρ (renameArr σ f)
renameArr-∘ ρ σ []       = refl
renameArr-∘ ρ σ (e ∷ᵉ f) = cong₂ _∷ᵉ_ (rename-∘ ρ σ e) (renameArr-∘ ρ σ f)
renameArr-∘ ρ σ (x ∷≤ f) = cong₂ _∷≤_ (through-∘ ρ σ x) (renameArr-∘ ρ σ f)

------------------------------------------------------------------------
-- An arrow as a binding and a renaming
------------------------------------------------------------------------

-- The scalar columns of a schema, as fields.
scalarFields : Schema → Fields
scalarFields []                     = []
scalarFields (column n (val τ) ∷ Δ)  = (n , τ) ∷ scalarFields Δ
scalarFields (column _ (objs _ _) ∷ Δ) = scalarFields Δ

-- What the arrow binds, under the names of `Δ`.
valuesOf : Γ ⇒ Δ → Exprs Γ (scalarFields Δ)
valuesOf []              = done
valuesOf (_∷ᵉ_ {n} e f)  = n ≔ e ⨾ valuesOf f
valuesOf (_ ∷≤ f)        = valuesOf f

-- Past one more column.
wk : ∀ {d} → Ren Γ Δ → Ren (d ∷ Γ) Δ
wk []      = []
wk (x ∷ ρ) = past₁ x ∷ wk ρ

-- Where each column of `Δ` is read after binding: a scalar from the bound
-- values, a collection from `Γ`.
columnsOf : Γ ⇒ Δ → Ren (vars (scalarFields Δ) ++ˡ Γ) Δ
columnsOf []                 = []
columnsOf (e ∷ᵉ f)           = here ∷ wk (columnsOf f)
columnsOf (_∷≤_ {Δ = Δ} x f) = pastAll (scalarFields Δ) x ∷ columnsOf f

valuesOf-rename : ∀ {Θ} (ρ : Ren Θ Γ) (f : Γ ⇒ Δ)
                → valuesOf (renameArr ρ f) ≡ renames ρ (valuesOf f)
valuesOf-rename ρ []       = refl
valuesOf-rename ρ (e ∷ᵉ f) = cong (_ ≔ _ ⨾_) (valuesOf-rename ρ f)
valuesOf-rename ρ (_ ∷≤ f) = valuesOf-rename ρ f

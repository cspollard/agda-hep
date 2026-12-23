{-# OPTIONS --without-K --safe #-}

-- Which systematic variations an expression depends on, read off the syntax, two
-- ways: whether the value can differ under one variation (`uses`), and the list
-- of those named (`exprVars`).
module HEP.DSL.Uses where

open import Data.Bool.Base using (Bool; false; _∨_; if_then_else_)
open import Data.Bool.ListAction using (any)
open import Data.List.Base using (List; []; _∷_; foldr)
open import Data.Nat.Base using (ℕ; _≡ᵇ_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂)

open import HEP.DSL.Types
open import HEP.DSL.Expr
open import HEP.DSL.Renaming

private variable
  Γ Δ : Schema
  τ   : BTy
  fs  : Fields

-- Can the value of `e` differ from nominal when `v` is active? The shifted
-- side of a `varied` for another variation is never evaluated, so it does not
-- count.
uses    : ∀ {Γ τ} → ℕ → Expr Γ τ → Bool
usesAll : ∀ {Γ fs} → ℕ → Exprs Γ fs → Bool
uses v (col _)        = false
uses v (lit _)        = false
uses v (litB _)       = false
uses v (add a b)      = uses v a ∨ uses v b
uses v (mul a b)      = uses v a ∨ uses v b
uses v (ge a b)       = uses v a ∨ uses v b
uses v (eqN a b)      = uses v a ∨ uses v b
uses v (andB a b)     = uses v a ∨ uses v b
uses v (orB a b)      = uses v a ∨ uses v b
uses v (notB a)       = uses v a
uses v (ite c t f)    = uses v c ∨ uses v t ∨ uses v f
uses v (varied u a b) = (v ≡ᵇ u) ∨ uses v a
uses v (fold _ items start step result) =
  usesAll v items ∨ usesAll v start ∨ usesAll v step ∨ uses v result

usesAll v done         = false
usesAll v (n ≔ e ⨾ es) = uses v e ∨ usesAll v es

-- Union without repeats.
unionℕ : List ℕ → List ℕ → List ℕ
unionℕ xs ys = foldr (λ k zs → if any (k ≡ᵇ_) zs then zs else k ∷ zs) ys xs

exprVarsAlg : ExprAlg (λ _ _ → List ℕ) (λ _ _ → List ℕ)
exprVarsAlg = record
  { onCol    = λ _ → []
  ; onLit    = λ _ → []
  ; onLitB   = λ _ → []
  ; onAdd    = unionℕ
  ; onMul    = unionℕ
  ; onGe     = unionℕ
  ; onEqN    = unionℕ
  ; onAnd    = unionℕ
  ; onOr     = unionℕ
  ; onNot    = λ a → a
  ; onIte    = λ c t f → unionℕ c (unionℕ t f)
  ; onVaried = λ v a b → unionℕ (v ∷ []) (unionℕ a b)
  ; onFold   = λ _ items start step result →
                 unionℕ items (unionℕ start (unionℕ step result))
  ; onDone   = []
  ; onBind   = λ _ → unionℕ
  }

exprVars : ∀ {Γ τ} → Expr Γ τ → List ℕ
exprVars = foldExpr exprVarsAlg

exprsVars : ∀ {Γ fs} → Exprs Γ fs → List ℕ
exprsVars = foldExprs exprVarsAlg

exprVars-rename  : (ρ : Ren Γ Δ) (e : Expr Δ τ) → exprVars (rename ρ e) ≡ exprVars e
exprsVars-rename : (ρ : Ren Γ Δ) (es : Exprs Δ fs)
                 → exprsVars (renames ρ es) ≡ exprsVars es
exprVars-rename ρ (col x)        = refl
exprVars-rename ρ (lit d)        = refl
exprVars-rename ρ (litB b)       = refl
exprVars-rename ρ (add a b)      =
  cong₂ unionℕ (exprVars-rename ρ a) (exprVars-rename ρ b)
exprVars-rename ρ (mul a b)      =
  cong₂ unionℕ (exprVars-rename ρ a) (exprVars-rename ρ b)
exprVars-rename ρ (ge a b)       =
  cong₂ unionℕ (exprVars-rename ρ a) (exprVars-rename ρ b)
exprVars-rename ρ (eqN a b)      =
  cong₂ unionℕ (exprVars-rename ρ a) (exprVars-rename ρ b)
exprVars-rename ρ (andB a b)     =
  cong₂ unionℕ (exprVars-rename ρ a) (exprVars-rename ρ b)
exprVars-rename ρ (orB a b)      =
  cong₂ unionℕ (exprVars-rename ρ a) (exprVars-rename ρ b)
exprVars-rename ρ (notB a)       = exprVars-rename ρ a
exprVars-rename ρ (ite c t f)    =
  cong₂ unionℕ (exprVars-rename ρ c)
        (cong₂ unionℕ (exprVars-rename ρ t) (exprVars-rename ρ f))
exprVars-rename ρ (varied v a b) =
  cong (unionℕ (v ∷ []))
       (cong₂ unionℕ (exprVars-rename ρ a) (exprVars-rename ρ b))
exprVars-rename ρ (fold {fs} c items start step result) =
  cong (λ i → unionℕ i (unionℕ (exprsVars start)
                         (unionℕ (exprsVars step) (exprVars result))))
       (exprsVars-rename (innerʳ fs ρ) items)
exprsVars-rename ρ done         = refl
exprsVars-rename ρ (n ≔ e ⨾ es) =
  cong₂ unionℕ (exprVars-rename ρ e) (exprsVars-rename ρ es)

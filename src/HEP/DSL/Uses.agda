{-# OPTIONS --without-K --safe #-}

-- Which systematic variations an expression depends on, read off the syntax, two
-- ways: whether the value can differ under one variation (`uses`), and the list
-- of those named (`exprVars`). The list is complete: a variation that is not in
-- it is not used (`uses-unlisted`).
module HEP.DSL.Uses where

open import Data.Bool.Base using (Bool; true; false; _∨_; if_then_else_; T)
open import Data.Bool.ListAction using (any)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; foldr)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Relation.Unary.Any as Any using (here; there)
open import Data.List.Relation.Unary.Any.Properties using (any⁻)
open import Data.Nat.Base using (ℕ; _≡ᵇ_)
open import Data.Nat.Properties using (≡ᵇ⇒≡)
open import Data.Unit.Base using (tt)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; subst; cong; cong₂)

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

------------------------------------------------------------------------
-- A variation that is not listed is not used
------------------------------------------------------------------------

-- A union keeps the members of both sides.
unionℕ-∈ˡ : ∀ {v} xs ys → v ∈ xs → v ∈ unionℕ xs ys
unionℕ-∈ˡ (k ∷ xs) ys (here refl) with any (k ≡ᵇ_) (unionℕ xs ys) in eq
... | true  = Any.map (≡ᵇ⇒≡ k _) (any⁻ (k ≡ᵇ_) _ (subst T (sym eq) tt))
... | false = here refl
unionℕ-∈ˡ (k ∷ xs) ys (there p) with any (k ≡ᵇ_) (unionℕ xs ys)
... | true  = unionℕ-∈ˡ xs ys p
... | false = there (unionℕ-∈ˡ xs ys p)

unionℕ-∈ʳ : ∀ {v} xs ys → v ∈ ys → v ∈ unionℕ xs ys
unionℕ-∈ʳ []       ys p = p
unionℕ-∈ʳ (k ∷ xs) ys p with any (k ≡ᵇ_) (unionℕ xs ys)
... | true  = unionℕ-∈ʳ xs ys p
... | false = there (unionℕ-∈ʳ xs ys p)

private
  -- Two tests, each false if `v` is not in its list, against the union.
  ∨-unlisted : ∀ {v b c} xs ys → (v ∉ xs → b ≡ false) → (v ∉ ys → c ≡ false)
             → v ∉ unionℕ xs ys → b ∨ c ≡ false
  ∨-unlisted xs ys f g n = cong₂ _∨_ (f (n ∘ unionℕ-∈ˡ xs ys)) (g (n ∘ unionℕ-∈ʳ xs ys))

  ≡ᵇ-unlisted : ∀ v u → v ∉ u ∷ [] → (v ≡ᵇ u) ≡ false
  ≡ᵇ-unlisted v u n with v ≡ᵇ u in eq
  ... | false = refl
  ... | true  = ⊥-elim (n (here (≡ᵇ⇒≡ v u (subst T (sym eq) tt))))

uses-unlisted    : ∀ v (e : Expr Γ τ) → v ∉ exprVars e → uses v e ≡ false
usesAll-unlisted : ∀ v (es : Exprs Γ fs) → v ∉ exprsVars es → usesAll v es ≡ false
uses-unlisted v (col _)   _ = refl
uses-unlisted v (lit _)   _ = refl
uses-unlisted v (litB _)  _ = refl
uses-unlisted v (add a b) =
  ∨-unlisted (exprVars a) (exprVars b) (uses-unlisted v a) (uses-unlisted v b)
uses-unlisted v (mul a b) =
  ∨-unlisted (exprVars a) (exprVars b) (uses-unlisted v a) (uses-unlisted v b)
uses-unlisted v (ge a b)  =
  ∨-unlisted (exprVars a) (exprVars b) (uses-unlisted v a) (uses-unlisted v b)
uses-unlisted v (eqN a b) =
  ∨-unlisted (exprVars a) (exprVars b) (uses-unlisted v a) (uses-unlisted v b)
uses-unlisted v (andB a b) =
  ∨-unlisted (exprVars a) (exprVars b) (uses-unlisted v a) (uses-unlisted v b)
uses-unlisted v (orB a b) =
  ∨-unlisted (exprVars a) (exprVars b) (uses-unlisted v a) (uses-unlisted v b)
uses-unlisted v (notB a)  = uses-unlisted v a
uses-unlisted v (ite c t f) =
  ∨-unlisted (exprVars c) (unionℕ (exprVars t) (exprVars f)) (uses-unlisted v c)
    (∨-unlisted (exprVars t) (exprVars f) (uses-unlisted v t) (uses-unlisted v f))
uses-unlisted v (varied u a b) =
  ∨-unlisted (u ∷ []) (unionℕ (exprVars a) (exprVars b)) (≡ᵇ-unlisted v u)
    (λ n → uses-unlisted v a (n ∘ unionℕ-∈ˡ (exprVars a) (exprVars b)))
uses-unlisted v (fold _ items start step result) =
  ∨-unlisted (exprsVars items)
    (unionℕ (exprsVars start) (unionℕ (exprsVars step) (exprVars result)))
    (usesAll-unlisted v items)
    (∨-unlisted (exprsVars start) (unionℕ (exprsVars step) (exprVars result))
      (usesAll-unlisted v start)
      (∨-unlisted (exprsVars step) (exprVars result)
        (usesAll-unlisted v step) (uses-unlisted v result)))
usesAll-unlisted v done         _ = refl
usesAll-unlisted v (n ≔ e ⨾ es) =
  ∨-unlisted (exprVars e) (exprsVars es) (uses-unlisted v e) (usesAll-unlisted v es)

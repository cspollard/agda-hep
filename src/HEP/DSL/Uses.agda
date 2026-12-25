{-# OPTIONS --without-K --safe #-}

-- Which systematic variations an expression depends on, read off the syntax, two
-- ways: whether the value can differ from nominal at a point (`uses`), and the
-- list of shifts it names (`exprVars`). The list is complete: at a point where
-- no listed shift is active, the value is not used (`uses-unlisted`).
module HEP.DSL.Uses where

open import Data.Bool.Base using (Bool; false; _∨_)
open import Data.Integer.Base using (ℤ; 0ℤ)
import Data.Integer.Properties as ℤP
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Product.Base using (_,_)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; cong₂)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)

open import HEP.DSL.Types
open import HEP.DSL.Expr
open import HEP.DSL.Param using (Param)
open import HEP.DSL.Point
  using (Shift; Point; active; shiftOf; shiftOf-∈; unionˢ; Idle; off; idleˡ; idleʳ)
open import HEP.DSL.Renaming

private variable
  Γ Δ : Schema
  τ   : BTy
  fs  : Fields

-- Can the value of `e` differ from nominal at `π`? The shifted side of a
-- `varied` that is not active at `π` is never evaluated, so it does not count.
uses    : ∀ {Γ τ} → Point → Expr Γ τ → Bool
usesAll : ∀ {Γ fs} → Point → Exprs Γ fs → Bool
uses π (col _)          = false
uses π (lit _)          = false
uses π (litB _)         = false
uses π (add a b)        = uses π a ∨ uses π b
uses π (mul a b)        = uses π a ∨ uses π b
uses π (ge a b)         = uses π a ∨ uses π b
uses π (eqN a b)        = uses π a ∨ uses π b
uses π (andB a b)       = uses π a ∨ uses π b
uses π (orB a b)        = uses π a ∨ uses π b
uses π (notB a)         = uses π a
uses π (ite c t f)      = uses π c ∨ uses π t ∨ uses π f
uses π (varied p s a b) = active π p s ∨ uses π a
uses π (fold _ items start step result) =
  usesAll π items ∨ usesAll π start ∨ usesAll π step ∨ uses π result

usesAll π done         = false
usesAll π (n ≔ e ⨾ es) = uses π e ∨ usesAll π es

exprVarsAlg : ExprAlg (λ _ _ → List Shift) (λ _ _ → List Shift)
exprVarsAlg = record
  { onCol    = λ _ → []
  ; onLit    = λ _ → []
  ; onLitB   = λ _ → []
  ; onAdd    = unionˢ
  ; onMul    = unionˢ
  ; onGe     = unionˢ
  ; onEqN    = unionˢ
  ; onAnd    = unionˢ
  ; onOr     = unionˢ
  ; onNot    = λ a → a
  ; onIte    = λ c t f → unionˢ c (unionˢ t f)
  ; onVaried = λ p s a b → unionˢ (shiftOf p s) (unionˢ a b)
  ; onFold   = λ _ items start step result →
                 unionˢ items (unionˢ start (unionˢ step result))
  ; onDone   = []
  ; onBind   = λ _ → unionˢ
  }

exprVars : ∀ {Γ τ} → Expr Γ τ → List Shift
exprVars = foldExpr exprVarsAlg

exprsVars : ∀ {Γ fs} → Exprs Γ fs → List Shift
exprsVars = foldExprs exprVarsAlg

exprVars-rename  : (ρ : Ren Γ Δ) (e : Expr Δ τ) → exprVars (rename ρ e) ≡ exprVars e
exprsVars-rename : (ρ : Ren Γ Δ) (es : Exprs Δ fs)
                 → exprsVars (renames ρ es) ≡ exprsVars es
exprVars-rename ρ (col x)        = refl
exprVars-rename ρ (lit d)        = refl
exprVars-rename ρ (litB b)       = refl
exprVars-rename ρ (add a b)      =
  cong₂ unionˢ (exprVars-rename ρ a) (exprVars-rename ρ b)
exprVars-rename ρ (mul a b)      =
  cong₂ unionˢ (exprVars-rename ρ a) (exprVars-rename ρ b)
exprVars-rename ρ (ge a b)       =
  cong₂ unionˢ (exprVars-rename ρ a) (exprVars-rename ρ b)
exprVars-rename ρ (eqN a b)      =
  cong₂ unionˢ (exprVars-rename ρ a) (exprVars-rename ρ b)
exprVars-rename ρ (andB a b)     =
  cong₂ unionˢ (exprVars-rename ρ a) (exprVars-rename ρ b)
exprVars-rename ρ (orB a b)      =
  cong₂ unionˢ (exprVars-rename ρ a) (exprVars-rename ρ b)
exprVars-rename ρ (notB a)       = exprVars-rename ρ a
exprVars-rename ρ (ite c t f)    =
  cong₂ unionˢ (exprVars-rename ρ c)
        (cong₂ unionˢ (exprVars-rename ρ t) (exprVars-rename ρ f))
exprVars-rename ρ (varied p s a b) =
  cong (unionˢ (shiftOf p s))
       (cong₂ unionˢ (exprVars-rename ρ a) (exprVars-rename ρ b))
exprVars-rename ρ (fold {fs} c items start step result) =
  cong (λ i → unionˢ i (unionˢ (exprsVars start)
                         (unionˢ (exprsVars step) (exprVars result))))
       (exprsVars-rename (innerʳ fs ρ) items)
exprsVars-rename ρ done         = refl
exprsVars-rename ρ (n ≔ e ⨾ es) =
  cong₂ unionˢ (exprVars-rename ρ e) (exprsVars-rename ρ es)

------------------------------------------------------------------------
-- A shift that is not listed is not used
------------------------------------------------------------------------

private
  -- Two tests, each false if no shift in its list is active, against the union.
  ∨-unlisted : ∀ {π b c} xs ys → (Idle π xs → b ≡ false) → (Idle π ys → c ≡ false)
             → Idle π (unionˢ xs ys) → b ∨ c ≡ false
  ∨-unlisted xs ys f g n = cong₂ _∨_ (f (idleˡ xs ys n)) (g (idleʳ xs ys n))

  -- A shift that is not listed is at setting 0, which is never active.
  shift-unlisted : ∀ π p s → Idle π (shiftOf p s) → active π p s ≡ false
  shift-unlisted π p s n = by (s ℤP.≟ 0ℤ)
    where
      by : Dec (s ≡ 0ℤ) → active π p s ≡ false
      by (yes refl) = refl
      by (no s≢0)   = off n (shiftOf-∈ p s≢0)

uses-unlisted    : ∀ π (e : Expr Γ τ) → Idle π (exprVars e) → uses π e ≡ false
usesAll-unlisted : ∀ π (es : Exprs Γ fs) → Idle π (exprsVars es) → usesAll π es ≡ false
uses-unlisted π (col _)   _ = refl
uses-unlisted π (lit _)   _ = refl
uses-unlisted π (litB _)  _ = refl
uses-unlisted π (add a b) =
  ∨-unlisted (exprVars a) (exprVars b) (uses-unlisted π a) (uses-unlisted π b)
uses-unlisted π (mul a b) =
  ∨-unlisted (exprVars a) (exprVars b) (uses-unlisted π a) (uses-unlisted π b)
uses-unlisted π (ge a b)  =
  ∨-unlisted (exprVars a) (exprVars b) (uses-unlisted π a) (uses-unlisted π b)
uses-unlisted π (eqN a b) =
  ∨-unlisted (exprVars a) (exprVars b) (uses-unlisted π a) (uses-unlisted π b)
uses-unlisted π (andB a b) =
  ∨-unlisted (exprVars a) (exprVars b) (uses-unlisted π a) (uses-unlisted π b)
uses-unlisted π (orB a b) =
  ∨-unlisted (exprVars a) (exprVars b) (uses-unlisted π a) (uses-unlisted π b)
uses-unlisted π (notB a)  = uses-unlisted π a
uses-unlisted π (ite c t f) =
  ∨-unlisted (exprVars c) (unionˢ (exprVars t) (exprVars f)) (uses-unlisted π c)
    (∨-unlisted (exprVars t) (exprVars f) (uses-unlisted π t) (uses-unlisted π f))
uses-unlisted π (varied p s a b) =
  ∨-unlisted (shiftOf p s) (unionˢ (exprVars a) (exprVars b)) (shift-unlisted π p s)
    (λ n → uses-unlisted π a (idleˡ (exprVars a) (exprVars b) n))
uses-unlisted π (fold _ items start step result) =
  ∨-unlisted (exprsVars items)
    (unionˢ (exprsVars start) (unionˢ (exprsVars step) (exprVars result)))
    (usesAll-unlisted π items)
    (∨-unlisted (exprsVars start) (unionˢ (exprsVars step) (exprVars result))
      (usesAll-unlisted π start)
      (∨-unlisted (exprsVars step) (exprVars result)
        (usesAll-unlisted π step) (uses-unlisted π result)))
usesAll-unlisted π done         _ = refl
usesAll-unlisted π (n ≔ e ⨾ es) =
  ∨-unlisted (exprVars e) (exprsVars es) (uses-unlisted π e) (usesAll-unlisted π es)

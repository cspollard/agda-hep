{-# OPTIONS --without-K --safe #-}

-- What values mean: an expression is a function of the row, and an arrow
-- between schemas a function on rows, both under the active variation. The
-- specification (`HEP.Semantics.Specification`), the evaluators, the core and
-- the model of the kernels share these, so nothing here imports an evaluator.
module HEP.Semantics.Expr where

open import Data.Bool.Base using (Bool; false; _∧_; _∨_; not; if_then_else_)
open import Data.List.Base using ([]; _∷_)
open import Data.Maybe.Base using (just; nothing)
open import Data.Rational.Base using (_+_; _*_; _≤ᵇ_)
import Data.Rational.Properties as ℚP
open import Relation.Nullary.Decidable.Core using (does)

open import HEP.DSL.Types
open import HEP.DSL.Analysis using (Expr; Exprs)
open import HEP.DSL.Arrow using (_⇒_; readArr)
open import HEP.Core.Algebra using (algebra; cata)
open import HEP.DSL.Algebra using (ExprAlg; foldExpr; foldExprs)
open import HEP.DSL.Param using (Param; _≡ᵖ_)
open import HEP.DSL.Variations using (Universe)

-- Is `v` the parameter that is shifted?
active : Universe → Param → Bool
active nothing  _ = false
active (just u) v = u ≡ᵖ v

-- Expression evaluation algebra under one variation: a function of the row.
evalExprAlg : Universe → ExprAlg (λ Γ τ → Row Γ → ⟦ τ ⟧ᵀ) (λ Γ fs → Row Γ → ORow fs)
evalExprAlg u = record
  { onCol  = λ c row → lookupRow row c
  ; onLit  = λ d _ → toℚ d
  ; onLitB = λ b _ → b
  ; onAdd  = λ a b row → a row + b row
  ; onMul  = λ a b row → a row * b row
  ; onGe   = λ a b row → b row ≤ᵇ a row
  ; onEqN  = λ a b row → does (a row ℚP.≟ b row)
  ; onAnd  = λ a b row → a row ∧ b row
  ; onOr   = λ a b row → a row ∨ b row
  ; onNot  = λ a row → not (a row)
  ; onIte  = λ c t f row → if c row then t row else f row
  ; onVaried = λ v nom shifted row → if active u v then shifted row else nom row
  ; onFold = λ c items start step result row →
               result (asRow (cata (algebra (start [])
                                            (λ s o → step (stepRow s (items (innerRow o row)))))
                                   (lookupRow row c)))
  ; onDone = λ _ → []
  ; onBind = λ _ a rest row → a row ∷ rest row
  }

evalExpr : ∀ {Γ τ} → Universe → Row Γ → Expr Γ τ → ⟦ τ ⟧ᵀ
evalExpr u row e = foldExpr (evalExprAlg u) e row

evalExprs : ∀ {Γ fs} → Universe → Row Γ → Exprs Γ fs → ORow fs
evalExprs u row es = foldExprs (evalExprAlg u) es row

-- What an arrow between schemas means (`docs/Categories.md`, "Arrows"): a function
-- on rows, one for each universe. What it does is in `HEP.Semantics.Arrow`.
⟦_⟧⇒ : ∀ {Γ Δ} → Γ ⇒ Δ → Universe → Row Γ → Row Δ
⟦ f ⟧⇒ u row = readArr (evalExpr u row) row f

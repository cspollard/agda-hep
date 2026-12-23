{-# OPTIONS --without-K --safe #-}

-- Which systematic variations an analysis depends on. This fixes the set of
-- "universes" it is run in: nominal, then one per variation.
module HEP.DSL.Variations where

open import Data.Bool.Base using (if_then_else_)
open import Data.Bool.ListAction using (any)
open import Data.List.Base using (List; []; _∷_; map; foldr)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; _≡ᵇ_)

open import HEP.DSL.Types using (Schema)
open import HEP.DSL.Analysis
open import HEP.DSL.Algebra
open import HEP.DSL.Arrow using (valuesOf)

-- The variation an evaluation runs under; `nothing` is nominal.
Universe : Set
Universe = Maybe ℕ

universes : List ℕ → List Universe
universes vs = nothing ∷ map just vs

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

variationsAlg : AnalysisAlg (λ _ → List ℕ)
variationsAlg = record
  { onEmpty  = []
  ; onPar    = unionℕ
  ; onChan   = λ _ vs → vs
  ; onGuard  = λ c vs → unionℕ (exprVars c) vs
  ; onTally  = λ _ → exprVars
  ; onSF     = λ _ w vs → unionℕ (exprVars w) vs
  ; onHist1D = λ _ _ e → exprVars e
  ; onEach   = λ _ es vs → unionℕ (exprsVars es) vs
  ; onLet    = λ es vs → unionℕ (exprsVars es) vs
  ; onArr    = λ f vs → unionℕ (exprsVars (valuesOf f)) vs
  }

variations : ∀ {Γ} → Analysis Γ → List ℕ
variations = foldAnalysis variationsAlg

{-# OPTIONS --without-K --safe #-}

-- Backend Algebra interface (initial-algebra semantics / catamorphism).
--
-- Every backend for `agda-hep` is simply an `AnalysisAlg Γ R` — an algebra over
-- the DSL constructors. This separates analysis specification from backend
-- interpretation:
--   * `HEP.Backend.Static`   — schema/SF/variation audit
--   * `HEP.Backend.Eval`     — reference pure-Agda execution algebra
--   * `HEP.Backend.Cutflow`  — cut efficiencies
--   * `HEP.DSL.Show`         — pretty printer
--   * `HEP.MLIR.LowerAnalysis` — scalar and batched MLIR kernels
--
-- A `ValueAlg` is an algebra that sees expressions only through their values,
-- which is all that running an analysis on an event needs. What holds of every
-- such fold under systematic variations is in `HEP.Semantics.Dependence`.
module HEP.DSL.Algebra where

open import Data.Bool.Base using (Bool)
open import Data.Nat.Base using (ℕ)
open import Data.Rational.Base using (ℚ)
open import Data.String.Base using (String)

open import HEP.DSL.Types using (Schema; BTy; num; bool; ⟦_⟧ᵀ; Ref; Decimal; Axis)
open import HEP.DSL.Analysis

-- Algebra over typed expressions: a carrier `F τ` for every value type.
record ExprAlg (Γ : Schema) (F : BTy → Set) : Set where
  field
    onCol  : ∀ {τ} → Ref Γ τ → F τ
    onLit  : Decimal → F num
    onLitB : Bool → F bool
    onAdd  : F num → F num → F num
    onMul  : F num → F num → F num
    onGe   : F num → F num → F bool
    onEqN  : F num → F num → F bool
    onAnd  : F bool → F bool → F bool
    onOr   : F bool → F bool → F bool
    onNot  : F bool → F bool
    onIte  : ∀ {τ} → F bool → F τ → F τ → F τ
    onVaried : ∀ {τ} → ℕ → F τ → F τ → F τ

-- Catamorphism (fold) over `Expr`.
foldExpr : ∀ {Γ F} → ExprAlg Γ F → ∀ {τ} → Expr Γ τ → F τ
foldExpr {Γ} {F} alg = go
  where
    open ExprAlg alg
    go : ∀ {τ} → Expr Γ τ → F τ
    go (col r)     = onCol r
    go (lit d)     = onLit d
    go (litB b)    = onLitB b
    go (add a b)   = onAdd (go a) (go b)
    go (mul a b)   = onMul (go a) (go b)
    go (ge a b)    = onGe (go a) (go b)
    go (eqN a b)   = onEqN (go a) (go b)
    go (andB a b)  = onAnd (go a) (go b)
    go (orB a b)   = onOr (go a) (go b)
    go (notB a)    = onNot (go a)
    go (ite c t f) = onIte (go c) (go t) (go f)
    go (varied v a b) = onVaried v (go a) (go b)

-- Algebra over the `Analysis` DSL.
-- `onWhen` and `onBranch` correspond to `Selective` (`whenS` / `ifS`), and
-- `onEmpty` / `onPar` to the SMC product.
record AnalysisAlg (Γ : Schema) (R : Set) : Set where
  field
    onEmpty  : R
    onPar    : R → R → R
    onChan   : String → R → R
    onWhen   : Expr Γ bool → R → R
    onBranch : Expr Γ bool → R → R → R
    onSF     : ℕ → Expr Γ num → R → R
    onHist1D : String → Axis → Expr Γ num → R

-- Catamorphism (fold) over `Analysis`.
foldAnalysis : ∀ {Γ R} → AnalysisAlg Γ R → Analysis Γ → R
foldAnalysis {Γ} {R} alg = go
  where
    open AnalysisAlg alg
    go : Analysis Γ → R
    go empty          = onEmpty
    go (a ∥ b)        = onPar (go a) (go b)
    go (channel s a)  = onChan s (go a)
    go (when c a)     = onWhen c (go a)
    go (branch c t f) = onBranch c (go t) (go f)
    go (withSF k w a) = onSF k w (go a)
    go (hist1D s x e) = onHist1D s x e

-- A fold over an analysis that is told what each expression evaluated to. It
-- also gets the expression itself, for labels: the syntax is the same under
-- every variation, so only the value can carry a variation into the result.
-- State threaded from the root (path, weight, ...) goes in the carrier `S`.
record ValueAlg (Γ : Schema) (S : Set) : Set where
  field
    vEmpty  : S
    vPar    : S → S → S
    vChan   : String → S → S
    vWhen   : Expr Γ bool → Bool → S → S
    vBranch : Expr Γ bool → Bool → S → S → S
    vSF     : ℕ → Expr Γ num → ℚ → S → S
    vHist1D : String → Axis → Expr Γ num → ℚ → S

-- The `AnalysisAlg` it becomes once we know how to evaluate expressions.
reading : ∀ {Γ S} → ValueAlg Γ S → (∀ {τ} → Expr Γ τ → ⟦ τ ⟧ᵀ) → AnalysisAlg Γ S
reading φ val = record
  { onEmpty  = vEmpty
  ; onPar    = vPar
  ; onChan   = vChan
  ; onWhen   = λ c body → vWhen c (val c) body
  ; onBranch = λ c t f → vBranch c (val c) t f
  ; onSF     = λ k w body → vSF k w (val w) body
  ; onHist1D = λ n x e → vHist1D n x e (val e)
  }
  where open ValueAlg φ

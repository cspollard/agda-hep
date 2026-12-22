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
open import Data.List.Base using ([]; _∷_) renaming (_++_ to _++ˡ_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ)
open import Data.String.Base using (String)

open import HEP.DSL.Types
  using (Schema; Fields; BTy; num; bool; ⟦_⟧ᵀ; val; objs; inner; vars; Ref; Decimal; Axis)
open import HEP.DSL.Analysis

-- Algebra over typed expressions: a carrier `F τ` for every value type.
-- The parts of a `fold` live in other schemas, so an algebra is indexed by
-- them. `G` is the carrier for tuples.
record ExprAlg (F : Schema → BTy → Set) (G : Schema → Fields → Set) : Set where
  field
    onCol    : ∀ {Γ τ} → Ref Γ (val τ) → F Γ τ
    onLit    : ∀ {Γ} → Decimal → F Γ num
    onLitB   : ∀ {Γ} → Bool → F Γ bool
    onAdd    : ∀ {Γ} → F Γ num → F Γ num → F Γ num
    onMul    : ∀ {Γ} → F Γ num → F Γ num → F Γ num
    onGe     : ∀ {Γ} → F Γ num → F Γ num → F Γ bool
    onEqN    : ∀ {Γ} → F Γ num → F Γ num → F Γ bool
    onAnd    : ∀ {Γ} → F Γ bool → F Γ bool → F Γ bool
    onOr     : ∀ {Γ} → F Γ bool → F Γ bool → F Γ bool
    onNot    : ∀ {Γ} → F Γ bool → F Γ bool
    onIte    : ∀ {Γ τ} → F Γ bool → F Γ τ → F Γ τ → F Γ τ
    onVaried : ∀ {Γ τ} → ℕ → F Γ τ → F Γ τ → F Γ τ
    onFold   : ∀ {Γ fs it st τ} → Ref Γ (objs fs) → G (inner fs Γ) it → G [] st
             → G (vars (st ++ˡ it)) st → F (vars st) τ → F Γ τ
    onDone   : ∀ {Γ} → G Γ []
    onBind   : ∀ {Γ τ fs} (n : String) → F Γ τ → G Γ fs → G Γ ((n , τ) ∷ fs)

module _ {F G} (alg : ExprAlg F G) where
  open ExprAlg alg

  foldExpr  : ∀ {Γ τ} → Expr Γ τ → F Γ τ
  foldExprs : ∀ {Γ fs} → Exprs Γ fs → G Γ fs

  foldExpr (col r)     = onCol r
  foldExpr (lit d)     = onLit d
  foldExpr (litB b)    = onLitB b
  foldExpr (add a b)   = onAdd (foldExpr a) (foldExpr b)
  foldExpr (mul a b)   = onMul (foldExpr a) (foldExpr b)
  foldExpr (ge a b)    = onGe (foldExpr a) (foldExpr b)
  foldExpr (eqN a b)   = onEqN (foldExpr a) (foldExpr b)
  foldExpr (andB a b)  = onAnd (foldExpr a) (foldExpr b)
  foldExpr (orB a b)   = onOr (foldExpr a) (foldExpr b)
  foldExpr (notB a)    = onNot (foldExpr a)
  foldExpr (ite c t f) = onIte (foldExpr c) (foldExpr t) (foldExpr f)
  foldExpr (varied v a b) = onVaried v (foldExpr a) (foldExpr b)
  foldExpr (fold c items start step result) =
    onFold c (foldExprs items) (foldExprs start) (foldExprs step) (foldExpr result)

  foldExprs done          = onDone
  foldExprs (n ≔ e ⨾ es)  = onBind n (foldExpr e) (foldExprs es)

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
reading φ value = record
  { onEmpty  = vEmpty
  ; onPar    = vPar
  ; onChan   = vChan
  ; onWhen   = λ c body → vWhen c (value c) body
  ; onBranch = λ c t f → vBranch c (value c) t f
  ; onSF     = λ k w body → vSF k w (value w) body
  ; onHist1D = λ n x e → vHist1D n x e (value e)
  }
  where open ValueAlg φ

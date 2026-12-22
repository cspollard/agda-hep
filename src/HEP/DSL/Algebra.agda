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
--
-- (The MLIR kernels are lowered from the core program, `HEP.Core.Elaborate`.)
--
-- A `ValueAlg` is an algebra that sees expressions only through their values,
-- which is all that running an analysis on an event needs. What holds of every
-- such fold under systematic variations is in `HEP.Semantics.Dependence`.
module HEP.DSL.Algebra where

open import Data.Bool.Base using (Bool)
open import Data.List.Base using (List; []; _∷_; map) renaming (_++_ to _++ˡ_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ)
open import Data.String.Base using (String)

open import HEP.DSL.Types
  using (Schema; Fields; BTy; num; bool; ⟦_⟧ᵀ; val; objs; inner; vars; Ref; Decimal; Axis;
         Row; innerRow; zeroObj; lookupRow; ORow; bindRow)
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

-- The body of an `each` is an analysis in another schema, so an algebra over
-- analyses has a carrier for each schema.
record AnalysisAlg (R : Schema → Set) : Set where
  field
    onEmpty  : ∀ {Γ} → R Γ
    onPar    : ∀ {Γ} → R Γ → R Γ → R Γ
    onChan   : ∀ {Γ} → String → R Γ → R Γ
    onGuard  : ∀ {Γ} → Expr Γ bool → R Γ → R Γ
    onTally  : ∀ {Γ} → Expr Γ bool → R Γ
    onSF     : ∀ {Γ} → ℕ → Expr Γ num → R Γ → R Γ
    onHist1D : ∀ {Γ} → String → Axis → Expr Γ num → R Γ
    onEach   : ∀ {Γ fs vs} → Ref Γ (objs fs) → Exprs Γ vs
             → R (inner fs (vars vs ++ˡ Γ)) → R Γ
    onLet    : ∀ {Γ vs} → Exprs Γ vs → R (vars vs ++ˡ Γ) → R Γ

-- Catamorphism (fold) over `Analysis`.
module _ {R : Schema → Set} (alg : AnalysisAlg R) where
  open AnalysisAlg alg

  foldAnalysis : ∀ {Γ} → Analysis Γ → R Γ
  foldAnalysis empty          = onEmpty
  foldAnalysis (a ∥ b)        = onPar (foldAnalysis a) (foldAnalysis b)
  foldAnalysis (channel s a)  = onChan s (foldAnalysis a)
  foldAnalysis (guard c a)    = onGuard c (foldAnalysis a)
  foldAnalysis (tally c)      = onTally c
  foldAnalysis (withSF k w a) = onSF k w (foldAnalysis a)
  foldAnalysis (hist1D s x e) = onHist1D s x e
  foldAnalysis (each c es a)  = onEach c es (foldAnalysis a)
  foldAnalysis (bind es a)    = onLet es (foldAnalysis a)

-- A fold over an analysis that is told what each expression evaluated to. It
-- also gets the expression itself, for labels: the syntax is the same under
-- every variation, so only the value can carry a variation into the result.
-- State threaded from the root (path, weight, ...) goes in the carrier `S`.
-- `vEach` gets the body's result for every object, and first the body's result
-- on a blank object, for folds that need a zero shaped like the body.
record ValueAlg (S : Set) : Set where
  field
    vEmpty  : S
    vPar    : S → S → S
    vChan   : String → S → S
    vGuard  : ∀ {Γ} → Expr Γ bool → Bool → S → S
    vTally  : ∀ {Γ} → Expr Γ bool → Bool → S
    vSF     : ∀ {Γ} → ℕ → Expr Γ num → ℚ → S → S
    vHist1D : ∀ {Γ} → String → Axis → Expr Γ num → ℚ → S
    vEach   : ∀ {Γ fs vs} → Ref Γ (objs fs) → Exprs Γ vs → S → List S → S

-- The `AnalysisAlg` it becomes once we know how to evaluate expressions on a
-- row. The row changes under `each`, so it is an argument.
reading : ∀ {S} → ValueAlg S → (∀ {Γ τ} → Row Γ → Expr Γ τ → ⟦ τ ⟧ᵀ)
        → (∀ {Γ vs} → Row Γ → Exprs Γ vs → ORow vs)
        → AnalysisAlg (λ Γ → Row Γ → S)
reading φ value values = record
  { onEmpty  = λ _ → vEmpty
  ; onPar    = λ a b r → vPar (a r) (b r)
  ; onChan   = λ s a r → vChan s (a r)
  ; onGuard  = λ c body r → vGuard c (value r c) (body r)
  ; onTally  = λ c r → vTally c (value r c)
  ; onSF     = λ k w body r → vSF k w (value r w) (body r)
  ; onHist1D = λ n x e r → vHist1D n x e (value r e)
  ; onEach   = λ {_} {fs} c es body r →
                 let r′ = bindRow (values r es) r
                 in vEach c es (body (innerRow {fs} zeroObj r′))
                          (map (λ o → body (innerRow {fs} o r′)) (lookupRow r c))
  ; onLet    = λ es body r → body (bindRow (values r es) r)
  }
  where open ValueAlg φ

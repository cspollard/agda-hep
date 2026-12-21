{-# OPTIONS --without-K --safe #-}

-- Backend Algebra interface (initial-algebra semantics / catamorphism).
--
-- Every backend for `agda-hep` is simply an `AnalysisAlg R` — an algebra over
-- the DSL constructors. This guarantees clean separation between analysis
-- specification and backend interpretation:
--   * `HEP.Backend.Static`   — `Const M` Selective algebra (schema/SF/var audit)
--   * `HEP.Backend.Eval`     — reference pure-Agda execution algebra
--   * `HEP.Backend.VectorIR` — lowering algebra to a vectorized MLIR-like IR
--
-- Future backends (real MLIR text emission, C++/SIMD, GPU kernels, proof
-- checkers) plug into the exact same interface.
module HEP.DSL.Algebra where

open import Data.Bool.Base using (Bool)
open import Data.Nat.Base using (ℕ)
open import Data.String.Base using (String)

open import HEP.DSL.Analysis using (Expr; Analysis)

-- Algebra over observable/predicate expressions.
record ExprAlg (E : Set) : Set where
  field
    onLitN    : ℕ → E
    onPt      : E
    onNJets   : E
    onAdd     : E → E → E
    onMul     : E → E → E
    onLitB    : Bool → E
    onTrig    : E
    onBarrel  : E
    onGe      : E → E → E
    onEqN     : E → E → E
    onAnd     : E → E → E
    onNot     : E → E
    onIte     : E → E → E → E

-- Catamorphism (fold) over `Expr`.
foldExpr : ∀ {E : Set} → ExprAlg E → Expr → E
foldExpr {E} alg = go
  where
    open ExprAlg alg
    go : Expr → E
    go (Expr.litN n)    = onLitN n
    go Expr.varPt       = onPt
    go Expr.varNJets    = onNJets
    go (Expr.add a b)   = onAdd (go a) (go b)
    go (Expr.mul a b)   = onMul (go a) (go b)
    go (Expr.litB b)    = onLitB b
    go Expr.varTrig     = onTrig
    go Expr.varBarrel   = onBarrel
    go (Expr.ge a b)    = onGe (go a) (go b)
    go (Expr.eqN a b)   = onEqN (go a) (go b)
    go (Expr.andB a b)  = onAnd (go a) (go b)
    go (Expr.notB a)    = onNot (go a)
    go (Expr.ite c t f) = onIte (go c) (go t) (go f)

-- Algebra over the `Analysis` DSL.
-- Note how `onWhen` and `onBranch` correspond directly to `Selective`
-- (`whenS` / `ifS`), and `onEmpty` / `onPar` correspond to the SMC product.
record AnalysisAlg (R : Set) : Set where
  field
    onEmpty  : R
    onPar    : R → R → R
    onChan   : String → R → R
    onWhen   : Expr → R → R
    onBranch : Expr → R → R → R
    onSF     : ℕ → Expr → R → R
    onVar    : ℕ → R → R
    onHist1D : String → ℕ → Expr → R

-- Catamorphism (fold) over `Analysis`.
foldAnalysis : ∀ {R : Set} → AnalysisAlg R → Analysis → R
foldAnalysis {R} alg = go
  where
    open AnalysisAlg alg
    go : Analysis → R
    go Analysis.empty          = onEmpty
    go (a Analysis.∥ b)        = onPar (go a) (go b)
    go (Analysis.channel s a)  = onChan s (go a)
    go (Analysis.when c a)     = onWhen c (go a)
    go (Analysis.branch c t f) = onBranch c (go t) (go f)
    go (Analysis.withSF k w a) = onSF k w (go a)
    go (Analysis.withVar v a)  = onVar v (go a)
    go (Analysis.hist1D s n e) = onHist1D s n e

{-# OPTIONS --without-K --safe #-}

-- The recursor of analyses. An analysis is `empty`, a sum, a leaf, or a
-- generator's action (`HEP.DSL.Analysis`), so a fold has four cases, whatever
-- the generators and leaves are:
--   * `HEP.Backend.Eval`     — reference pure-Agda execution
--   * `HEP.Backend.Cutflow`  — cut efficiencies
--   * `HEP.DSL.Show`         — pretty printer
--   * `HEP.DSL.Variations`   — the variations an analysis mentions
--
-- What a fold needs to know of one generator or leaf is a function on it, in
-- `HEP.DSL.Generators` or beside what uses it.
--
-- (The MLIR kernels are lowered from the core program, `HEP.Core.Elaborate`.)
module HEP.DSL.Algebra where

open import HEP.DSL.Types using (Schema)
open import HEP.DSL.Analysis
open import HEP.DSL.Generators using (Gen; Leaf)
open import HEP.DSL.Expr public using (ExprAlg; foldExpr; foldExprs)

open FreeAnalyses using (leaf; act)

-- What comes after a generator may be in another schema, so an algebra has a
-- carrier for each schema. A generator's case is also given that analysis, for
-- what is read off its syntax.
record AnalysisAlg (R : Schema → Set) : Set where
  field
    onEmpty : ∀ {Γ} → R Γ
    onPar   : ∀ {Γ} → R Γ → R Γ → R Γ
    onLeaf  : ∀ {Γ} → Leaf Γ → R Γ
    onAct   : ∀ {Γ Δ} → Gen Γ Δ → Analysis Δ → R Δ → R Γ

-- Catamorphism (fold) over `Analysis`.
module _ {R : Schema → Set} (alg : AnalysisAlg R) where
  open AnalysisAlg alg

  foldAnalysis : ∀ {Γ} → Analysis Γ → R Γ
  foldAnalysis empty     = onEmpty
  foldAnalysis (a ∥ b)   = onPar (foldAnalysis a) (foldAnalysis b)
  foldAnalysis (leaf l)  = onLeaf l
  foldAnalysis (act g a) = onAct g a (foldAnalysis a)

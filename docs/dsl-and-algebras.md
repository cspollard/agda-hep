# DSL & Backend Algebras

This document covers the deep-embedded analysis language and its initial-algebra interface:

- [`HEP.DSL.Types`](../src/HEP/DSL/Types.agda)
- [`HEP.DSL.TypedExpr`](../src/HEP/DSL/TypedExpr.agda)
- [`HEP.DSL.Analysis`](../src/HEP/DSL/Analysis.agda)
- [`HEP.DSL.Surface`](../src/HEP/DSL/Surface.agda)
- [`HEP.DSL.Algebra`](../src/HEP/DSL/Algebra.agda)

---

## 1. First-Order Types & `DataKind` (`HEP.DSL.Types`)

- **`DataKind`** (`Data | MC`) finishes the unused stub in `src/Atlas/DataMC.hs` so Data and MC can be kept distinct at the type level.
- **`Ty`** defines first-order DSL types (`scalar`, `bool`, `unit`, `_⊗_`, `_⊕_`) with standard semantics `⟦_⟧ᵀ`. No higher-order closures appear in the core data model.
- **`Event W`** provides a minimal columnar event record (`weight`, `pt`, `etaBin`, `nJets`, `passTrig`, `isBarrel`) for tests and demos.

---

## 2. The Analysis DSL (`HEP.DSL.Analysis`)

The DSL is divided into two inspectable syntax trees:

1. **`Expr`** — observable and predicate expressions (`litN`, `varPt`, `varNJets`, `add`, `mul`, `litB`, `varTrig`, `varBarrel`, `ge`, `eqN`, `andB`, `notB`, and branchless `ite`).
2. **`Analysis`** — composable analysis graphs combining:
   - **Applicative / SMC fan-out:** `empty`, `_∥_` (shares a single event stream).
   - **Channel scoping:** `channel` (and helper `channelWithCut`).
   - **`Selective` control flow:** `when`, `branch` (and helper `condSF` for conditional barrel/endcap SFs).
   - **Effect & systematic scopes:** `withSF` (named slot ID + weight expression) and `withVar` (systematic variation ID).
   - **Leaf reductions:** `hist1D` (name, bin count, observable expression).

Because every constructor is plain syntax—with **no opaque host functions**—every backend can fully inspect the analysis before running any event.

---

## 3. Backends as Algebras (`HEP.DSL.Algebra`)

Instead of hard-coding an evaluator or code generator inside the DSL, every backend is simply an **algebra** over the DSL constructors:

- **`ExprAlg E`** with catamorphism `foldExpr : ExprAlg E → Expr → E`.
- **`AnalysisAlg R`** with catamorphism `foldAnalysis : AnalysisAlg R → Analysis → R`:
  - `onEmpty`, `onPar` — monoidal fan-out
  - `onChan` — channel label scoping
  - `onWhen`, `onBranch` — `Selective` conditionals
  - `onSF`, `onVar` — SF slot & variation scopes
  - `onHist1D` — leaf histogram reduction

Adding a new backend (e.g., emitting real MLIR text, C++/SIMD kernels, or a proof checker) requires only supplying a new `AnalysisAlg` record—no changes to the DSL or user analyses.

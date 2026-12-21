# `agda-hep`

A prototype Agda library (`--without-K --safe`) exploring a **categorical, statically analyzable HEP analysis DSL** designed to lower cleanly to high-performance backends (e.g., vectorized MLIR).

> **Current status:** Core interfaces and proofs are implemented with zero external dependencies beyond `standard-library-2.3` and `agda-categories`. `VectorIR` / `MLIRBridge` emit MLIR-like pseudocode, and `HEP.Stats.Model` is an abstract specification (not yet lowered to real MLIR). Wiring up the concrete `agda-mlir`, `agda-reals`, `agda-jet`, and `qbs` adapter packages is the next phase—see [`docs/roadmap.md`](docs/roadmap.md).

It is inspired by [`haskell-atlas`](..) and replaces dynamic hash-map monad transformer stacks (`MaybeT (WriterT SF (Variation (StrictMap T.Text)))`) with statically indexed families, `Selective` branching, Moore-machine folds, and **backends modeled as algebras** (catamorphisms out of a deep-embedded DSL).

## Architecture

```mermaid
flowchart LR
  DSL["Analysis DSL\n(src/HEP/DSL/Analysis.agda)"] --> ALG["AnalysisAlg R\nfoldAnalysis"]
  ALG --> STATIC["Static Backend\n(Const M schema & SF audit)"]
  ALG --> EVAL["Eval Backend\n(reference oracle)"]
  ALG --> VEC["VectorIR Backend\n(MLIR-like kernel sketch)"]
  VEC --> MLIR["Future: Real MLIR / SIMD"]
```

## Quick Start

Requires Agda 2.7.0.1 with `standard-library-2.3` and `agda-categories` registered in `~/.agda/libraries`.

```bash
cd agda-hep

# Typecheck all proof-backed tests (--without-K --safe)
agda --library-file="$HOME/.agda/libraries" -i src -i test -i exe test/Tests.agda

# Typecheck the demo executable
agda --library-file="$HOME/.agda/libraries" -i src -i test -i exe exe/Main.agda
```

## Directory Structure

| Path | Description |
| --- | --- |
| [`agda-hep.agda-lib`](agda-hep.agda-lib) | Agda library manifest (`standard-library-2.3`, `agda-categories`) |
| [`src/HEP.agda`](src/HEP.agda) | Top-level re-export module |
| [`src/HEP/Variation.agda`](src/HEP/Variation.agda) | Pointed finite-index variation family `(⊤ ⊎ Fin n) → A` and `Setoids` functor |
| [`src/HEP/ScaleFactor.agda`](src/HEP/ScaleFactor.agda) | Static slot bitmask `SFSlots n` with compile-time `Disjoint` checks & `combineSF!` |
| [`src/HEP/Category/Selective.agda`](src/HEP/Category/Selective.agda) | `Selective` applicative functor, `ConstSelective`, and `IdSelective` |
| [`src/HEP/Category/Moore.agda`](src/HEP/Category/Moore.agda) | Moore-machine streaming folds with `lmap` fusion and `fanout` |
| [`src/HEP/Category/Fold.agda`](src/HEP/Category/Fold.agda) | Dense `Hist nBins W` moment algebra (`mergeHist` / `scaleHist`) |
| [`src/HEP/DSL/Types.agda`](src/HEP/DSL/Types.agda) | `DataKind` (`Data` \| `MC`), first-order `Ty`, and `Event W` |
| [`src/HEP/DSL/TypedExpr.agda`](src/HEP/DSL/TypedExpr.agda) | Typed, context-indexed `TExpr Γ τ` with `ite` and closure-free `letIn` |
| [`src/HEP/DSL/Analysis.agda`](src/HEP/DSL/Analysis.agda) | Deep-embedded `Expr` and `Analysis` DSL |
| [`src/HEP/DSL/Surface.agda`](src/HEP/DSL/Surface.agda) | Ergonomic surface combinators (`channelsWithLabels`, `cut`, `GStep` `do`-notation) |
| [`src/HEP/DSL/Algebra.agda`](src/HEP/DSL/Algebra.agda) | `ExprAlg`, `AnalysisAlg`, and catamorphisms `foldExpr` / `foldAnalysis` |
| [`src/HEP/Backend/Static.agda`](src/HEP/Backend/Static.agda) | Path-sensitive static analysis & duplicate-SF detector |
| [`src/HEP/Backend/Eval.agda`](src/HEP/Backend/Eval.agda) | Pure-Agda reference evaluation oracle (`Event ℕ`) |
| [`src/HEP/Backend/Cutflow.agda`](src/HEP/Backend/Cutflow.agda) | Cutflow backend preserving pass/fail inefficiency SF weights |
| [`src/HEP/Backend/VectorIR.agda`](src/HEP/Backend/VectorIR.agda) | Vectorized MLIR-like IR lowering & printer |
| [`src/HEP/Backend/MLIRBridge.agda`](src/HEP/Backend/MLIRBridge.agda) | `agda-MLIR` type mirror, `TensorPlan`, and `compileToBundle` |
| [`src/HEP/Transform/Optimize.agda`](src/HEP/Transform/Optimize.agda) | Verified `deadBranchElim` pass with `deadBranchElim-sound` proof |
| [`src/HEP/Physics/Kinematics.agda`](src/HEP/Physics/Kinematics.agda) | Ring-parameterized `LVec`, `mass2`, `pt2`, `invMass2`, `deltaR2` |
| [`src/HEP/Physics/IRCSafety.agda`](src/HEP/Physics/IRCSafety.agda) | Abstract IRC-safety certificate interface & `composeIRC` (`agda-jet` seam) |
| [`src/HEP/Stats/Model.agda`](src/HEP/Stats/Model.agda) | `StatTemplate`, `linearTemplate`, `profileNLL`, and `InfoMetrics` (`qbs` / AD seam) |
| [`exe/Main.agda`](exe/Main.agda) | Demo printing a static report and lowered kernel |
| [`test/Tests.agda`](test/Tests.agda) | `refl`-checked proofs and unit tests |
| [`Agda.md`](Agda.md) | Original design review and roadmap notes |

## Design Documentation

- [Foundations: Variations, Scale Factors & Selective Functors](docs/foundations.md)
- [Streaming Folds: Moore Machines & Dense Histograms](docs/moore-and-histograms.md)
- [DSL & Backend Algebras](docs/dsl-and-algebras.md)
- [Backends: Static, Eval & VectorIR](docs/backends.md)
- [Domain Physics: Kinematics & IRC Safety](docs/physics.md)
- [Statistical Models, Inference & AD](docs/stats.md)
- [Roadmap & Ecosystem Integration Plan (`agda-MLIR`, `agda-reals`, `agda-jet`, `qbs`)](docs/roadmap.md)

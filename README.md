# `agda-hep`

A prototype Agda library (`--without-K --safe`) exploring a **categorical, statically analyzable HEP analysis DSL** designed to lower cleanly to high-performance backends (e.g., vectorized MLIR).

> **Current status:** All four submodule pillars are wired into the module hierarchy (`HEP.MLIR.*`, `HEP.Reals.*`, `HEP.Jet.*`, `HEP.QBS.*`) under `deps/` with a repo-local [`libraries`](libraries) manifest. `HEP.MLIR.*` lowers scalar `Expr`, full `Analysis` kernels (`LowerKernel` / `LowerBatch`), and `profileNLL` (plus dual-number AD) directly through `agda-mlir`'s `Codegen.Functor.emit` and `Codegen.Prog.program`, verified against a C11 runtime equivalence test (`make rt-test`). `HEP.Jet.Bishop` instantiates `agda-jet`'s `EE-Kt-isIRCSafe` directly over `agda-reals`'s constructive Bishop reals. See [`docs/Tutorial.lagda.md`](docs/Tutorial.lagda.md) for a walkthrough and [`docs/roadmap.md`](docs/roadmap.md) for next steps.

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

Requires Agda 2.7.0.1 with `standard-library-2.3`, `agda-categories`, and the initialized `deps/` submodules (`git submodule update --init`).

```bash
cd agda-hep

# Check module boundaries, all library modules (--safe), tests, and exe/Main
make RAMLIMIT=4G check

# Run the C11 runtime equivalence test against the HEP.Backend.Eval oracle
make rt-test

# Render browsable HTML documentation to ./html (and optionally serve on :8888)
make html
make htmlserve
```

You can also invoke Agda directly with the repo-local [`libraries`](libraries) manifest:

```bash
agda --library-file=libraries -i src -i test -i exe test/Tests.agda
```

## Directory Structure

| Path | Description |
| --- | --- |
| [`agda-hep.agda-lib`](agda-hep.agda-lib) | Agda library manifest (`standard-library-2.3`, `agda-categories`, `agda-reals`, `agda-mlir`, `JetAlg`) |
| [`Makefile`](Makefile) | `make check`, `make layout`, `make html`, `make htmlserve`, `make clean` |
| [`src/HEP.agda`](src/HEP.agda) | Top-level core re-export module |
| [`src/HEP/Everything.agda`](src/HEP/Everything.agda) | Aggregate importing all core and pillar modules (for `make check` & `make html`) |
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
| [`src/HEP/MLIR/Sig.agda`](src/HEP/MLIR/Sig.agda) | `ΣHEP : Sig`, `printHEP`, `eqHEP : Dec₂ ΣHEP`, `HistTensor`, and SoA batch ops |
| [`src/HEP/MLIR/LowerAnalysis.agda`](src/HEP/MLIR/LowerAnalysis.agda) | Lowers `Expr` to `Free ΣHEP` → real SSA MLIR via `agda-mlir` |
| [`src/HEP/MLIR/LowerKernel.agda`](src/HEP/MLIR/LowerKernel.agda) | Lowers full `Analysis` to fused `scf.for` `Prog` → real MLIR (`Codegen.Prog`) |
| [`src/HEP/MLIR/LowerBatch.agda`](src/HEP/MLIR/LowerBatch.agda) | Vectorized width-`B` SoA batch lowering with `BinTable` → real MLIR |
| [`src/HEP/MLIR/LowerStats.agda`](src/HEP/MLIR/LowerStats.agda) | Lowers `profileNLL` verbatim to `Free ΣHEP` → real SSA MLIR via `agda-mlir` |
| [`src/HEP/MLIR/StatsAD.agda`](src/HEP/MLIR/StatsAD.agda) | Dual-number AD lowering of `(profileNLL, ∂profileNLL/∂θ₀)` to real SSA MLIR |
| [`src/HEP/Reals/Kinematics.agda`](src/HEP/Reals/Kinematics.agda) | `OrderedHeytingField` (`deps/agda-reals`) → `RingOps` / constructive `LVec` |
| [`src/HEP/Reals/Bishop.agda`](src/HEP/Reals/Bishop.agda) | Concrete Bishop constructive-real `bishopRing` & `ℝ-LVec` kinematics |
| [`src/HEP/Jet/Adapter.agda`](src/HEP/Jet/Adapter.agda) | Packages `(collinearSafe × infraredSafe)` (`deps/agda-jet` shape) into `IRCSafeAlg` |
| [`src/HEP/Jet/FromReals.agda`](src/HEP/Jet/FromReals.agda) | Bridges `agda-reals` OHF & pseudo-ordered lattice → `agda-jet` OHF & `HasMin` |
| [`src/HEP/Jet/Bishop.agda`](src/HEP/Jet/Bishop.agda) | Instantiates `agda-jet`'s `EE-Kt-isIRCSafe` directly over constructive Bishop reals |
| [`src/HEP/QBS/Adapter.agda`](src/HEP/QBS/Adapter.agda) | `QBSStatsKernel` seam connecting `deps/qbs` to `profileNLL` & KL |
| [`runtime/hep_rt.h`](runtime/hep_rt.h), [`runtime/hep_rt.c`](runtime/hep_rt.c) | C11 histogram & batch-8 runtime ABI matching `HEP.MLIR.Sig` |
| [`runtime/test_equiv.c`](runtime/test_equiv.c) | Scalar vs. batch-8 equivalence test against `HEP.Backend.Eval` oracle |
| [`test/MLIRTests.agda`](test/MLIRTests.agda) | Verifies real `agda-mlir` lowering (`--without-K --safe`) |
| [`test/PillarTests.agda`](test/PillarTests.agda) | Verifies `HEP.Reals.*`, `HEP.Jet.*`, and `HEP.QBS.*` (`--without-K --safe`) |
| [`test/DeepTests.agda`](test/DeepTests.agda) | Verifies Bishop-real kinematics & AD-lowered `profileNLL` (`--without-K --safe`) |
| [`exe/Main.agda`](exe/Main.agda) | Demo printing a static report and lowered kernel |
| [`test/Tests.agda`](test/Tests.agda) | `refl`-checked proofs and unit tests |
| [`Agda.md`](Agda.md) | Original design review and roadmap notes |

## Design Documentation

- [Tutorial: From Analysis DSL to Vectorized MLIR (Literate Agda)](docs/Tutorial.lagda.md)
- [Foundations: Variations, Scale Factors & Selective Functors](docs/foundations.md)
- [Streaming Folds: Moore Machines & Dense Histograms](docs/moore-and-histograms.md)
- [DSL & Backend Algebras](docs/dsl-and-algebras.md)
- [Backends: Static, Eval, VectorIR & Real MLIR](docs/backends.md)
- [Vectorized Analysis & Histogram Filling Plan (`TensorPlan.md`)](docs/TensorPlan.md)
- [Domain Physics: Kinematics & IRC Safety](docs/physics.md)
- [Statistical Models, Inference & AD](docs/stats.md)
- [Roadmap & Ecosystem Integration Plan (`agda-MLIR`, `agda-reals`, `agda-jet`, `qbs`)](docs/roadmap.md)

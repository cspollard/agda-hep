# Vectorized Analysis & Histogram Filling Plan (`TensorPlan.md`)

This document captures the concrete architecture and staged implementation plan for lowering full `HEP.DSL.Analysis` pipelines and histogram filling to real MLIR via `deps/agda-mlir`.

---

## Current Baseline

Schema discovery is [`HEP.Backend.Plan`](../src/HEP/Backend/Plan.agda); both kernels come from [`HEP.MLIR.LowerAnalysis`](../src/HEP/MLIR/LowerAnalysis.agda), parameterized by lane width; bin ranges are `Axis` values in the AST; `make rt-test` compiles and runs them (see [`backends.md`](backends.md)). The phased record below is historical: it names modules that have since been merged and a C runtime (`hep_rt.c`, `test_equiv.c`) that has been removed.

---

## Target Architecture

1. **Dense histogram state tensor**: `tensor [nVars × nHists × nBins × 3] f64` (or `tensor [nTotalBins × 3] f64` flattened from `StaticReport`) storing `(sumw, sumw2, sumwx)` per bin.
2. **Branchless masked core + selective coarse branching**:
   - Cheap cuts (`onWhen` / `onBranch`) update a running mask (`arith.andi` / `arith.select`) to stay SIMD-friendly.
   - Expensive channels can optionally lower to `Prog.if` (`scf.if`).
3. **Zero-hashmap scale factors**: `onSF slotId wExpr` compiles to a scalar register multiply (`arith.mulf`), relying on `Static` verification of slot disjointness.
4. **CSE-enabled event loop**: `eqHEP : Dec₂ ΣHEP` plugs directly into `Codegen.Prog`, allowing `Codegen.CSE` to deduplicate shared kinematics/cut expressions across `Analysis._∥_` branches.
5. **Single fused pass**: `Analysis._∥_` sequences all channel updates into one `Prog.for` (`scf.for`) body over the event buffer.

---

## Phased Implementation

### Step 1 — Extend `ΣHEP` with `eqHEP` and Histogram / Binning Ops ✅ *(complete)*
- Add `constIdx`, `binIndex` (uniform linear bin lookup clamping to `[0, nBins-1]`), `zeroHistTensor`, and `histAccum` (`(hist, varIdx, histIdx, binIdx, mask, weight, obs) → hist`) to [Sig.agda](../src/HEP/MLIR/Sig.agda).
- Implement `eqHEP : Dec₂ ΣHEP` using `Syntax.DecEq` so `Codegen.Prog` can run `Codegen.CSE`.

### Step 2 — Full `Analysis` Lowering via `Codegen.Prog` (`HEP.MLIR.LowerKernel`) ✅ *(complete)*
- Define `LowerCtx` carrying `(chanPath, varId, histLookup)` and a pure `AnalysisAlg` lowering each analysis node into a `Prog 0 (EventObj × HistState) HistState` transformer (branchless `mask` + `weight` threading + `histAccum`).
- Wrap the fused body in `Prog.for nEvents` with `zeroHistTensor` initialization and emit real MLIR via `Codegen.Prog`.
- Assign static `(varIdx, histIdx)` indices from `StaticReport` (`analyze a`) so zero string comparisons exist at runtime.

### Step 3 — Binning Specs & Columnar / SIMD Batching ✅ *(complete)*
- Added `BinSpec` / `BinTable` side-table (`binLo`, `binHi`) keyed by histogram path in `LowerBatch` (since merged).
- Added SoA columnar batch ops over `tensor<Bxf64>` / `tensor<Bxi1>` (`splatF64`, `splatI1`, `addVecF64`, `mulVecF64`, `selectVecF64`, `cmpGeVecF64`, `andVecI1`, `notVecI1`, `loadBatch`, `histAccumBatch`) plus `eqHEP` clauses in [Sig.agda](../src/HEP/MLIR/Sig.agda).
- Implemented `compileBatchProg` / `emitBatchKernelMLIR` in `LowerBatch` (since merged) lowering `Analysis` over `nChunks` batches of width `B` via `Codegen.Prog`.
- *Follow-up:* lower elementwise ops and small fixed-`nBins` one-hot accumulation directly through `Signature.Linalg` / `vector` ops instead of `@hep_hist_accum_batch_B`.

### Step 4 — End-to-End Compilation & Runtime Harness ✅ *(partial: histogram runtime only, see `backends.md`)*
- Added C11 runtime ABI [hep_rt.h](../runtime/hep_rt.h) / `hep_rt.c` implementing `hep_hist_zero`, `hep_bin_index_range`, `hep_bin_index`, `hep_hist_accum`, `hep_hist_accum_batch_8`, and `hep_hist_dump_csv`.
- Added `rt-test` and `mlir-compile` targets to `Makefile`.
- *Note:* `mlir-opt` and `mlir-translate` are not currently installed in this environment, so `mlir-compile` is wired and ready once LLVM/MLIR tools are available.

### Step 5 — Equivalence Testing vs. Reference Evaluator ✅ *(complete)*
- Added `test_equiv.c` executing both scalar (`hep_hist_accum`) and width-8 batch (`hep_hist_accum_batch_8`) paths on an 8-event synthetic batch matching `demoAnalysis` and asserting exact agreement on `(sumw, sumw2, sumwx)`.
- Added matching `refl`-checked `evalStream oracleAnalysis oracleEvents` assertion in [MLIRTests.agda](../test/MLIRTests.agda) confirming exact agreement with the Agda reference evaluator.

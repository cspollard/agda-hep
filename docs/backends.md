# Backends: Static, Eval & VectorIR

`agda-hep` currently includes five backend / transformation modules built around `AnalysisAlg`:

- [`HEP.Backend.Static`](../src/HEP/Backend/Static.agda)
- [`HEP.Backend.Eval`](../src/HEP/Backend/Eval.agda)
- [`HEP.Backend.Cutflow`](../src/HEP/Backend/Cutflow.agda)
- [`HEP.Backend.VectorIR`](../src/HEP/Backend/VectorIR.agda)
- [`HEP.Backend.MLIRBridge`](../src/HEP/Backend/MLIRBridge.agda)
- [`HEP.Transform.Optimize`](../src/HEP/Transform/Optimize.agda)

---

## 1. Static Analysis Backend (`HEP.Backend.Static`)

`staticAlg : AnalysisAlg StaticReport` is the `Const M`-style `Selective` homomorphism. Without running a single event, `analyze` extracts:

- `hists : List (String × ℕ)` — all reachable histograms and bin counts.
- `sfSlots : List ℕ` — all referenced scale-factor slot IDs.
- `varIds : List ℕ` — all referenced systematic variation IDs.
- `hasDuplicateSF : Bool` — **path-sensitive** duplicate-SF detection:
  - In `mergePar` (concurrent `_∥_` branches), overlapping SF slot IDs **are** flagged as duplicates.
  - In `mergeBranch` (mutually exclusive `Selective` `branch`), using the same SF slot in both branches (e.g., barrel vs. endcap SF) is **not** flagged as a duplicate.

Both cases are checked by `refl` in [`test/Tests.agda`](../test/Tests.agda).

---

## 2. Reference Evaluation Oracle (`HEP.Backend.Eval`)

`evalAlg : AnalysisAlg EvalM` executes an `Analysis` over `Event ℕ` using exact `ℕ` arithmetic, producing a list of `FillRecord`s (`histPath`, `varId`, `nBins`, `value`, `fillWgt`).

Using exact `ℕ` arithmetic keeps the oracle `--without-K --safe` and lets tests verify trigger short-circuiting, barrel/endcap SF multiplication, and variation tagging purely by `refl`. It serves as the semantic specification that optimized backends should agree with.

---

## 3. Cutflow & Inefficiency SF Backend (`HEP.Backend.Cutflow`)

`cutflowAlg : AnalysisAlg CutflowM` tracks **both** `passN`/`passW` and `failN`/`failW` at every `when` cut. Even when an event fails a cut, its accumulated scale-factor weight is preserved in `failW`—closing the inefficiency-SF `TODO`s from `haskell-atlas` (`physObjH` and `collapsePO`). `mergeCutEntry` provides the pointwise monoid merge matching `mergeHist`.

---

## 4. Vectorized IR Backend & `agda-MLIR` Bridge (`VectorIR`, `MLIRBridge`)

`vectorIRAlg : AnalysisAlg LowerM` lowers an `Analysis` into a minimal `VecStmt` IR representing a single fused event loop (`scf.for`):

- `empty` → `nop`
- `_∥_` → `seq` (fused statements inside one pass)
- `when` / `branch` → `ifStmt` (`scf.if`, or `arith.select` for `ite` expressions)
- `withSF` → `mulSF` (scalar register multiply, zero hash maps)
- `hist1D` → `histAccum` (dense histogram tensor accumulation)

`emitKernel` renders `VecStmt` as readable MLIR-inspired pseudocode (see [`exe/Main.agda`](../exe/Main.agda)).

`HEP.Backend.MLIRBridge` mirrors `agda-MLIR`'s `Syntax.Ty.Scalar` (`toMLIRScalar`), derives a static `TensorPlan` from `StaticReport`, and packages everything in `MLIRBundle` via `compileToBundle`.

---

## 5. Verified Optimization Passes (`HEP.Transform.Optimize`)

`deadBranchElim : Analysis → Analysis` performs context-directed expression simplification (`simpNat` for numeric positions, `simpBool` for boolean positions), dead-branch elimination on `Selective` `when`/`branch`, and monoidal identity cleanup (`empty ∥ a → a`, empty scopes).

It comes with a machine-checked soundness theorem against `evalEvent`:

```agda
deadBranchElim-sound : ∀ a e → evalEvent (deadBranchElim a) e ≡ evalEvent a e
```

---

## 6. Real MLIR Backends (`HEP.MLIR.*`) & C11 Runtime

Beyond the `VecStmt` sketch, `agda-hep` lowers directly into `deps/agda-mlir`'s `Syntax.Prog ΣHEP` and `Codegen.Prog`:

- [`HEP.MLIR.Sig`](../src/HEP/MLIR/Sig.agda) — defines `ΣHEP`, `printHEP`, `eqHEP : Dec₂ ΣHEP` (enabling `Codegen.CSE`), static-shape `HistTensor`, and SoA batch types `BatchF64 B` / `BatchI1 B`.
- [`HEP.MLIR.LowerKernel`](../src/HEP/MLIR/LowerKernel.agda) — lowers full `Analysis` values to a single fused `scf.for` loop with static `(varIdx, histIdx)` indices from `StaticReport`, branchless masked cuts, and register-level SFs.
- [`HEP.MLIR.LowerBatch`](../src/HEP/MLIR/LowerBatch.agda) — lowers full `Analysis` values over width-`B` SoA chunks (`tensor<Bxf64>` / `tensor<Bxi1>`) with static `(lo, hi)` bounds from `BinTable`.
- [`runtime/hep_rt.h`](../runtime/hep_rt.h) / [`runtime/hep_rt.c`](../runtime/hep_rt.c) & [`runtime/test_equiv.c`](../runtime/test_equiv.c) — C11 runtime ABI and equivalence test verified against `HEP.Backend.Eval` (`make rt-test`).

See [`TensorPlan.md`](TensorPlan.md) for the staged plan and [`Tutorial.lagda.md`](Tutorial.lagda.md) for a worked literate Agda example.

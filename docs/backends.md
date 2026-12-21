# Backends: Static, Eval & VectorIR

`agda-hep` currently includes three concrete `AnalysisAlg` backends demonstrating how one analysis definition drives static verification, reference evaluation, and vectorized lowering:

- [`HEP.Backend.Static`](../src/HEP/Backend/Static.agda)
- [`HEP.Backend.Eval`](../src/HEP/Backend/Eval.agda)
- [`HEP.Backend.VectorIR`](../src/HEP/Backend/VectorIR.agda)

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

## 3. Vectorized IR Backend (`HEP.Backend.VectorIR`)

`vectorIRAlg : AnalysisAlg LowerM` lowers an `Analysis` into a minimal `VecStmt` IR representing a single fused event loop (`scf.for`):

- `empty` → `nop`
- `_∥_` → `seq` (fused statements inside one pass)
- `when` / `branch` → `ifStmt` (`scf.if`, or `arith.select` for `ite` expressions)
- `withSF` → `mulSF` (scalar register multiply, zero hash maps)
- `hist1D` → `histAccum` (dense histogram tensor accumulation)

`emitKernel` renders `VecStmt` as readable MLIR-inspired pseudocode (see [`exe/Main.agda`](../exe/Main.agda)).

---

## 4. Extending Toward Real MLIR

A production MLIR backend slots into the exact same `AnalysisAlg` interface by:
1. Replacing `Expr` literals/ops with typed `Float`/`f64` and 4-vector primitives.
2. Using the `StaticReport` output to allocate dense `memref<V×C×B×3×f64>` tensors up front.
3. Emitting `linalg.add` / `linalg.mul` kernels for `mergeHist` (`hadd`) and `scaleHist` (`scaleH`).
4. Choosing `arith.select` (branchless SIMD) vs. `scf.if` (short-circuiting) per `Selective` node using cost annotations.
5. Proving soundness in Agda that the lowering algebra preserves the semantics of `evalAlg`.

# Backends: Static, Eval, Cutflow & MLIR

`Static`, `Eval` and `Cutflow` are each an `AnalysisAlg` (see [`dsl-and-algebras.md`](dsl-and-algebras.md)). The MLIR lowering goes through the core program of `HEP.Core.Elaborate` instead.

- [`HEP.Backend.Static`](../src/HEP/Backend/Static.agda), with the tensor layout in [`HEP.Backend.Plan`](../src/HEP/Backend/Plan.agda)
- [`HEP.Backend.Eval`](../src/HEP/Backend/Eval.agda)
- [`HEP.Backend.Cutflow`](../src/HEP/Backend/Cutflow.agda)
- [`HEP.MLIR.LowerAnalysis`](../src/HEP/MLIR/LowerAnalysis.agda)

plus the verified pass [`HEP.Transform.Optimize`](../src/HEP/Transform/Optimize.agda).

---

## 1. Static Analysis Backend (`HEP.Backend.Static`)

`staticAlg` is a `Const M`-style `AnalysisAlg` (it does not instantiate `HEP.Category.Selective`). Without running a single event, `analyze` extracts:

- `hists : List (String × Axis)` — all reachable histograms and their axes.
- `sfSlots : List ℕ` — all referenced scale-factor slot IDs.
- `varIds : List ℕ` — every variation some cut, weight or observable depends on (`HEP.DSL.Variations.variations`, which the evaluator uses too).
- `hasDuplicateSF : Bool` — duplicate-SF detection. Double counting means **nesting**: `withSF k (… withSF k …)`.
  - Sibling `_∥_` analyses see the same event and weight context, so they may share a slot (fan-out is **not** flagged).
  - Mutually exclusive `branch` arms may share a slot (e.g., barrel vs. endcap SF).
- `hasHistConflict : Bool` — two histograms with the same path but different axes. Paths are those of the elaborated program, so the ones `Eval` and the kernels use.

These are checked by `refl` in [`test/Tests.agda`](../test/Tests.agda). `analyze` only reports; `compile` (below) refuses a flagged analysis.

### Checked compilation

`compile b name a` ([`HEP.MLIR.Compile`](../src/HEP/MLIR/Compile.agda)) is what a harness should call. It returns either `@name_scalar`, `@name_finalize` and, for `b = just B`, `@name_batch`, or the list of reasons it will not ([`HEP.Backend.Check`](../src/HEP/Backend/Check.agda)):

- a scale factor applied inside itself;
- one histogram path with two axes, or a histogram with no bins;
- a channel or histogram name containing `/`, which would make paths ambiguous;
- a column, collection or field name that is not made of ASCII letters, digits and `_`, or is used twice;
- a kernel name that is not an identifier, or a batch size of zero.

[`CompileProofs`](../src/HEP/MLIR/CompileProofs.agda) proves that an analysis which compiles has no empty axis (the hypothesis of the kernel theorem) and no nested scale factor. [`CheckProofs`](../src/HEP/Backend/CheckProofs.agda) says what the latter means for `Eval`: multiplying the weights of one slot by `c` multiplies each fill by `c` once or not at all. That the name checks give unambiguous, valid MLIR is only tested. The emitters underneath (`emitKernel` and the functions on it) are exported and check nothing.

`planOf : Analysis Γ → Plan` turns the report into the tensor layout `[nVars × nHists × nBins × 3]` (variation slot 0 is nominal) and the histogram and variation indices. [`StaticProofs`](../src/HEP/Backend/StaticProofs.agda) proves the histogram lookup the lowering uses is in bounds.

The lowering emits one update per variation slot inside the same loop, only for the histograms the variation reaches. Which side of each `varied` to take is decided when the kernel is generated, so there is no run-time select, and CSE shares what does not vary. A variation that does reach a histogram costs a fill of it per event, even if it changes only the weight.

---

## 2. Reference Evaluation Oracle (`HEP.Backend.Eval`)

`evalAlg : AnalysisAlg EvalM` executes an `Analysis Γ` over `Event Γ` (a weight and one row of the schema) in exact `ℚ` arithmetic, producing a list of `FillRecord`s (`histPath`, `varId`, `fillAxis`, `value`, `fillWgt`). `binOf : Axis → ℚ → ℕ` is the reference binning: uniform bins on `[lo, hi]`, with under- and overflow clamped into the edge bins.

Exact arithmetic lets tests check trigger short-circuiting, fractional scale factors and systematic variations by `refl`. It is the specification the compiled backends should agree with.

---

## 3. Cutflow & Inefficiency SF Backend (`HEP.Backend.Cutflow`)

`cutflowAlg : AnalysisAlg CutflowM` (where a cut inside `each` counts objects) tracks **both** `passN`/`passW` and `failN`/`failW` at every `when` cut and `branch` condition, separately for each variation. Entries (`cutVar`, `cutPath`, `cutName`, counts) come in the order the cuts are written, with zeros where an outer cut failed, so `cutflowStream` can add them up over events. Even when an event fails a cut, its accumulated scale-factor weight is preserved in `failW`—closing the inefficiency-SF `TODO`s from `haskell-atlas` (`physObjH` and `collapsePO`). `mergeCutEntry` provides the pointwise monoid merge matching `mergeHist`. The compiled kernels fill the same cutflow (§5).

---

## 4. Verified Optimization Passes (`HEP.Transform.Optimize`)

`deadBranchElim : Analysis Γ → Analysis Γ` performs expression simplification (`simp`), dead-branch elimination on `when`/`branch`, and monoidal identity cleanup (`empty ∥ a → a`, empty scopes). Both passes have machine-checked soundness theorems:

```agda
simp-sound           : ∀ e u r → evalExpr u r (simp e) ≡ evalExpr u r e
deadBranchElim-sound : ∀ a vs e → evalUnder vs (deadBranchElim a) e ≡ evalUnder vs a e
```

The proof-carrying rewrites (`fuseCuts`, `share`) are separate, in `HEP.Transform.Rewrite` ([`Semantics.md`](Semantics.md) §4).

---

## 5. MLIR Backend (`HEP.MLIR.*`) & C11 Runtime

`agda-hep` lowers into `deps/agda-mlir`'s free category `Syntax.Free ΣHEP` and prints with its block printer and CSE:

- [`HEP.MLIR.Sig`](../src/HEP/MLIR/Sig.agda) — `ΣHEP`, its printer and `eqHEP : Dec₂ ΣHEP` (enabling `Codegen.CSE`). Elementwise ops are indexed by a lane `Width` (`one` or `batch B`).
- [`HEP.MLIR.LowerAnalysis`](../src/HEP/MLIR/LowerAnalysis.agda) — one lowering for both widths, from the core program that `HEP.Core.Elaborate` makes of an analysis: a single fused `scf.for` loop filling histograms and cutflow, with branchless masked cuts, register-level scale factors, typed column loads, and axes and indices fixed at compile time. Each `each` is an inner `scf.for` over the event's objects (one per lane when batched). The loop body is a private function, `@name_body`, that writes the two buffers in place; with the tensors carried by the loop instead, MLIR's one-shot bufferization takes time exponential in the number of `each` loops.
- [`HEP.MLIR.Body`](../src/HEP/MLIR/Body.agda) — the parts of a `fold` and its `scf.for`; `printHEP` is here.
- [`HEP.MLIR.Model`](../src/HEP/MLIR/Model.agda), [`Correct`](../src/HEP/MLIR/Correct.agda), [`Kernel`](../src/HEP/MLIR/Kernel.agda) — a reference model of the operations and the proof that the analysis kernel is right in it.
- [`runtime/hep_rt.h`](../runtime/hep_rt.h) — the C view of a kernel: one buffer per column, the weights, an index range, and the histogram and cutflow buffers it adds into.
- [`exe/Emit.agda`](../exe/Emit.agda) and [`runtime/test_kernel.c`](../runtime/test_kernel.c) — the differential test (`make rt-test`).

### The kernel

`emitAnalysisKernelMLIR name a` (or `emitBatchKernelMLIR B name a`), which `compile` calls, prints one kernel:

```
@name(%col_<name>..., %weight, %begin, %end, %hist: memref<nVars × nHists × nBins × 3>, %cutflow: memref<nVars × nCuts × 4>)
```

and `emitFinalize name a` prints the function that completes its results:

```
@name(%hist, %cutflow)
```

A collection column `jets` is passed as `%off_jets: memref<?xi64>` followed by one flat array `%obj_jets.<field>` per field, in place of its `%col_` argument. Event `i` owns entries `[off[i], off[i+1])`, so there is one more offset than there are events. The offsets must be non-decreasing and within the arrays; the kernel does not check. A `fold` is an inner loop over that range (one per lane when batched), taking the objects in array order. A sum in another order can differ in the last bits in `f64`; a fold whose steps do not commute can differ altogether.

**Call finalize after filling and merging, before reading either buffer.** For each variation, the kernel only fills the histograms that variation can change (`Plan.histVariations`), and only fills its cutflow if some cut or weight depends on it (`Plan.cutVariations`). The other slots stay zero until finalize copies the nominal ones into them (`Plan.nominalCopies`, `Plan.cutCopies`). It overwrites, so calling it again is harmless.

**`Σw²` is summed per fill.** A histogram bin means `(Σy, Σy², Σwx)` with `y` the total weight of one event in the bin ([`Semantics.md`](Semantics.md), "Histogram bins"), and the kernel adds `w²` for each fill. The two agree unless one event fills the bin more than once; then, for positive weights, the kernel's number is too small. `perFillSumw2 a` (`HEP.MLIR.Compile`) lists the histograms where that can happen: those filled inside `each`, or from two places not under complementary cuts. It does not stop `compile`. [`KernelEvents`](../src/HEP/MLIR/KernelEvents.agda) proves that the other histograms hold the per-event values (`kernel-bin`), and that `Σw` and `Σwx` do on all of them (`kernel-bin-linear`).

**The cutflow buffer** holds `(passN, failN, passW, failW)` for each variation and cut, the same numbers as `HEP.Backend.Cutflow` (counts are stored as `f64`, exact up to 2⁵³). Row `k` is the `k`-th entry of `cutSites "" a`: the cuts in the order written. `emitCutNames` prints their channel paths and conditions as C string arrays. The two buffers must not overlap.

It needs no runtime library: binning is inline arithmetic and accumulation is `tensor.extract` / `tensor.insert`, which bufferizes in place. It **adds** into `%hist` and `%cutflow`, so calls over different ranges merge. Batched kernels use `vector<Bxf64>` for loads, cuts and weights, and accumulate lane by lane (the cutflow with an ordered `vector.reduction`); the caller runs the scalar kernel on the tail, into the same buffers (`loop-split` in [`Kernel`](../src/HEP/MLIR/Kernel.agda)).

### Testing

[`HEP.MLIR.Kernel`](../src/HEP/MLIR/Kernel.agda) proves, in an exact model of the operations, that the loop body followed by `finalize` fills every histogram and cutflow cell correctly ([`PhaseD.md`](PhaseD.md), "D1 as built"). The test below covers what that leaves out: the printed text, floating point and the toolchain.

`make rt-test` (needs `mlir-opt`, `mlir-translate` and `clang` from one LLVM release; tested with 23) compiles the kernels and compares every histogram and cutflow cell with `HEP.Backend.Eval` and `HEP.Backend.Cutflow` on about a thousand pseudo-random events, for the demo analysis, one covering the other operators, one whose variations each reach only some histograms and one with no cuts. It also checks that unreached slots are empty before finalize. The expected values are generated from Agda, not copied; their `Σw²` is the sum over fills, as the kernel's is.

This is differential testing, not verification. The oracle is exact `ℚ` and the kernel is `f64`: test values are multiples of 0.25 so that inputs and bin edges are exact, and sums are compared to a relative `1e-12`. Arbitrary inputs near a bin edge may bin differently.

### Current limits

- `HEP.MLIR.LowerStats` emits calls to `@hep_neg_log_*` symbols that nothing implements. (`StatsAD` uses a quadratic stand-in likelihood made of arithmetic only.) Neither is run by any test.
- Batched kernels are not faster than scalar ones (see [`TensorPlan.md`](TensorPlan.md)).

See [`Tutorial.lagda.md`](Tutorial.lagda.md) for a worked literate Agda example and [`TensorPlan.md`](TensorPlan.md) for the earlier staged plan.

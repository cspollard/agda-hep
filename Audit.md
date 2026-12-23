# agda-hep audit

Audit of `c59355f` (Phases A–C and D0–D3), 2026-12-22. It replaces the [initial audit](docs/Audit-initial.md) as the description of the code; the plan is in [`docs/roadmap.md`](docs/roadmap.md), which adopted the order this audit proposed.

**Scope and method.** `make check` and `make rt-test` were run on macOS (M2 Pro, Agda 2.7.0.1, LLVM 23) and both pass. The DSL, evaluator, cutflow, static pass, plan, semantics, rewrites, elaboration, lowering, kernel theorem, runtime and docs were read; the larger proof files (`Semantics/Core`, `Semantics/Dependence`, `MLIR/Correct`, `MLIR/Model`) were relied on as type-checked rather than reviewed line by line. `deps/*` was not audited. CI status on GitHub was not checked.

**Since the audit** (to 2026-12-23): step 1, checked compilation, is built. It closes §3.4, the batch-and-tail and duplicate-SF gaps of §3.5, and the first two points of §3.8. Later the same week: variances per event (1a, 1b), steps (2), arrows and binding (3), and one meaning (3′, M4 in part). So the specification is now `HEP.Semantics.Specification`, and `Eval` and `Cutflow` (§2) are proved to agree with it. A new *step* or *leaf* no longer needs a case in every evaluator and proof ([`docs/Meaning.md`](docs/Meaning.md) §5); the cost of a new *operator* in expressions (§4, item 5) is unchanged. The text below describes `c59355f`. It judged the code as a compiler and did not measure it against the project's goal, an algebra of analyses; that assessment is now in [`docs/roadmap.md`](docs/roadmap.md), "The goal", and it changed the order of the later steps.

## 1. Verdict

The core is in good shape: a small typed language, one reference meaning, and unusually strong statements connecting it to what is compiled. The weak side is everything needed to *use* it: there is no way to run a kernel on your own data, no performance baseline, the arithmetic is too small for real physics, and several side modules are not connected to anything.

## 2. What works

- **One specification.** `Eval` and `Cutflow` define meaning; the core program, the laws and the lowering are all proved against them. The order of work in `CLAUDE.md` (meaning, laws, core, lowering, test) is visible in the code.
- **The kernel theorem** (`HEP.MLIR.Kernel`) covers every histogram bin and cutflow row, every variation, both lane widths, folds and per-object loops, and is about the term that is printed. Its assumptions are stated, and `test/KernelTests.agda` shows that they can be met.
- **Proof hygiene.** `--without-K --safe` outside the executables; no postulates or unsafe pragmas in `src`, `test` or `docs`.
- **Variations** are ordinary expressions, so they reach cuts, weights and observables with no extra machinery, and skipping unaffected copies is proved rather than assumed.
- **Folds and `forEach`** add collections without a second language: a fold is syntax, and a per-object block is an ordinary analysis.
- **Differential testing** generates expected values from Agda, includes a batched run with a scalar tail, and checks that skipped slots are empty before `finalize`.
- **Fast loop.** An incremental `make check` took 26 s and `make rt-test` 49 s.
- **Docs** mostly separate "proved" from "tested".

## 3. What does not work well

In order of how much they matter for the stated goal.

### 3.1 The kernels cannot be used outside the test
The columns, types and shapes of each analysis are written by hand in `runtime/test_kernel.c` (a wrapper macro per schema) and `exe/Emit.agda`. Nothing emits the histogram names, axes or variation ids a host needs to read the output buffer. There is no I/O and no binding from Python or C++.

### 3.2 Performance is unknown, and batching does not pay
An informal timing of the `rt-test` kernels (numbers and conditions in [`docs/TensorPlan.md`](docs/TensorPlan.md)) has batch 8 slower than scalar for edge, split, flat and jets (jets: about 147 against 107 ns per event), and level for demo. Accumulation and every object loop are unrolled per lane, which also makes the MLIR large (about 1.6 MB of text for five analyses). The cause has not been profiled. Batched lowering costs proof and printer complexity, so it should earn its place or go.

### 3.3 The language is too small for real analyses
`Expr` has `add`, `mul`, `ge`, `eqN` and Boolean operations: no division, square root or trigonometry, so no invariant mass, `ΔR` or `mT`. There are no four-vector columns, no pairs or cross-collection cuts, no nested loops, and only 1D uniform histograms. `HEP.Physics.Kinematics`, `Reals`, `Jet` and `IRCSafety` cannot be reached from an analysis. All but the histogram limits are on the roadmap (D4, D5).

### 3.4 Problems are reported but not stopped
- `analyze` flags duplicate scale factors and histogram conflicts; `emitKernel` lowers such analyses anyway.
- Column names are not checked for being distinct or valid MLIR identifiers. With two columns of one name the loads are ambiguous, the theorem's `Stores` assumption can only hold if their data agree, and the printed function would declare the same argument twice. (From reading the code, not run.)
- An axis with no bins is filled into bin 0 by `Eval` and ignored by the kernels; the theorem excludes it with `NonEmptyAxes`, which nothing checks.
- Histogram identity is the joined string path, so channel `"a/b"` and channel `"a"` containing `"b"` are the same histogram.

### 3.5 Gaps between the proofs and the running program
- How a harness splits events between batched and scalar kernels and merges the buffers is not covered. This looks cheap to prove, since each loop only adds.
- The rewrites are not proved to keep the set of variations or the static report, and do not preserve cutflows.
- Nothing connects `hasDuplicateSF` to the evaluator.
- Floating point, the printed text and the toolchain are tested on five hand-written analyses, with inputs chosen to be exact in `f64`. Rounding near cuts and bin edges is never exercised.

### 3.6 Unconnected parts
`Category.Selective`, `ScaleFactor` and `Category.Fold`'s dense histograms are unused by the pipeline (`Category.Fold` is used only for `BinMoments`). `QBS.Adapter` imports nothing from `qbs`, yet the submodule is cloned and listed in `libraries`. `Stats.Model` is not fed by analysis output. `HEP.agda` re-exports several of these as if they were the user API.

### 3.7 Tests that assert less than they appear to
`test/DeepTests.agda` asserts nothing, and the sample kernels in `test/MLIRTests.agda` are only type-checked. No test compiles or runs the stats lowering or the derivative. `test/Tests.agda` mixes many topics in one large file.

### 3.8 Build details
- `_build/AllTests.agda` depends on the test files that exist, so deleting or renaming one can leave a stale import until `make clean`.
- `make layout` only rejects direct imports of submodule namespaces; a core module importing `HEP.MLIR.*` would pass.
- `elaborateAt` recomputes `cutSites` just to count rows, which is quadratic in the number of cuts; harmless at today's sizes. (The printed conditions are never forced by the count, so only the lists are rebuilt.)

## 4. How to improve

1. **Make compilation checked.** One function from an analysis to either MLIR or a list of reasons. It is small and closes §3.4.
2. **Give it a host interface.** Emit a manifest and write one generic runner. This also removes the per-schema C wrappers, so new test analyses become cheap. It is the step that turns a verified demo into a tool.
3. **Measure before extending the lowering.** Check in a benchmark; then decide about batching (per-lane sub-histograms, vectorizing only the cuts and weights, or removing the batched path).
4. **Bring numbers forward.** Split D4: numeric operations first, extra named folds later. Choose the abstract numeric interface before adding operators one by one, since each touches `Eval`, the laws, the core, the model, the proofs and the printer.
5. **Reduce the cost of a new operator.** That cost is the main drag on D4 and D5. Grouping primitive unary and binary operations under one constructor each, indexed by an operation code, would make most additions a single case.
6. **Test by generation.** Random analyses and random `f64` inputs against `Eval`, with a stated tolerance policy at edges.
7. **Prune.** Move unused modules under an `Experimental` namespace or delete them, drop `qbs` until something imports it, and make `HEP.agda` the user-facing API only.
8. **Extend the tutorial** to collections, `forEach`, cutflows and rewrites; it currently shows only the scalar toy analysis.

The order of work, which has since changed, is in [`docs/roadmap.md`](docs/roadmap.md), "Next steps".

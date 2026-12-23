# Backends: from an analysis to a kernel

An `Analysis` ([`DSL/Analysis`](../src/HEP/DSL/Analysis.agda)) is checked, evaluated in Agda, or lowered to MLIR. What it *means* is [`Semantics/Specification`](../src/HEP/Semantics/Specification.agda), and [`Semantics.md`](Semantics.md) explains it. A worked example is the [tutorial](Tutorial.lagda.md).

## The path

| Stage | Code | Notes |
|---|---|---|
| Static report and tensor layout | [`Backend/Static`](../src/HEP/Backend/Static.agda) (`analyze`), [`Backend/Plan`](../src/HEP/Backend/Plan.agda) | runs no events |
| Checks | [`Backend/Check`](../src/HEP/Backend/Check.agda) | `check` lists every reason to refuse |
| Entry point | [`MLIR/Compile`](../src/HEP/MLIR/Compile.agda) (`compile`) | MLIR text, or the list of problems |
| Evaluators, exact `ℚ` | [`Backend/Eval`](../src/HEP/Backend/Eval.agda), [`Backend/Cutflow`](../src/HEP/Backend/Cutflow.agda) | cutflows count passes and fails, per variation |
| Reducer core | [`Core/Elaborate`](../src/HEP/Core/Elaborate.agda), [`Core/Program`](../src/HEP/Core/Program.agda), [`Core/Reducer`](../src/HEP/Core/Reducer.agda) | guarded, weighted emissions; histograms and cutflow rows are two reducers |
| Lowering | [`MLIR/LowerAnalysis`](../src/HEP/MLIR/LowerAnalysis.agda), [`Sig`](../src/HEP/MLIR/Sig.agda), [`Body`](../src/HEP/MLIR/Body.agda), [`Update`](../src/HEP/MLIR/Update.agda) | a term over the operations `ΣHEP` of `agda-mlir`, printed after CSE |

`compile` is what a harness calls. It refuses a scale factor applied inside itself, one histogram path with two axes, an axis with no bins, `/` in a channel or histogram name, column or field names that are invalid or repeated, a bad kernel name, a zero batch size, and two cutflow rows with one name in one channel. The emitters underneath it check nothing.

Optional rewrites are in [`Transform/Optimize`](../src/HEP/Transform/Optimize.agda) and [`Transform/Rewrite`](../src/HEP/Transform/Rewrite.agda). `compile` does not run them.

## The kernel

`compile` emits `@name_scalar`, `@name_finalize` and, if asked, `@name_batch`. The C calling convention is in [`runtime/hep_rt.h`](../runtime/hep_rt.h).

- **One loop** over events fills histograms and cutflow. Cuts are masks, scale factors are multiplies, and `varied` is decided when the kernel is generated.
- **Buffers.** Histograms are `[vars × hists × bins × 3]` holding `(Σy, Σy², Σwx)`, with slot 0 nominal. The cutflow is `[vars × cuts × 4]` holding `(passN, failN, passW, failW)`, rows in `cutSites` order (`emitCutNames`). The kernel *adds* into both, so runs over different ranges merge.
- **Finalize.** A variation only fills what it can change. Call `@name_finalize` after filling and merging, before reading: it copies the nominal values into the slots left empty.
- **Σy².** `y` is one event's total weight in a bin. For the histograms an event may fill twice (`needScratch`), the kernel keeps that total in a per-call scratch and adds `w(w + 2y)` for each fill. The scratch is zeroed on every call, so do not call such a kernel on a few events at a time.
- **Collections** are ragged arrays ([`Core/Ragged`](../src/HEP/Core/Ragged.agda)): offsets (one more than there are events) and one flat array per field. Offsets must be non-decreasing and in range. The kernel does not check.
- **Loops over objects.** A `fold` ([`DSL/Fold`](../src/HEP/DSL/Fold.agda), meaning in [`Semantics/Fold`](../src/HEP/Semantics/Fold.agda)) and an `each` are inner loops in array order, one per lane when batched. The body over events is a private function on the buffers, because carrying the tensors through the loop made bufferization take exponential time.
- **Batched** kernels work on `B` events at a time; `begin` and `end` then count chunks. The caller runs the scalar kernel on the tail.

## What is proved

Over exact numbers:

- `compile` accepting an analysis implies no empty axis, no nested scale factor and distinct cutflow keys ([`CompileProofs`](../src/HEP/MLIR/CompileProofs.agda)).
- The evaluators agree with the specification (`embeds-stream` in [`Meaning/Eval`](../src/HEP/Semantics/Meaning/Eval.agda), `cutflow-stream` in [`Meaning/Cutflow`](../src/HEP/Semantics/Meaning/Cutflow.agda)).
- The core agrees with the evaluators ([`Semantics/Core`](../src/HEP/Semantics/Core.agda)) and holds what the specification says ([`Meaning/Core`](../src/HEP/Semantics/Meaning/Core.agda)).
- In a model of the MLIR operations ([`Model`](../src/HEP/MLIR/Model.agda)), the loop body followed by `finalize` fills every histogram and cutflow cell correctly, at any width (`kernel-bin`, `kernel-cut` in [`Kernel`](../src/HEP/MLIR/Kernel.agda); against the specification in [`KernelSpec`](../src/HEP/MLIR/KernelSpec.agda)).
- The body printed after CSE means the same as the term (`printed-correct`).
- Two kernels run in turn on the same buffers give the bins of all their events (`kernel-bin-split` in [`KernelEvents`](../src/HEP/MLIR/KernelEvents.agda)).

The kernel theorems assume that the input arrays hold the events (`Stores` in [`Correct`](../src/HEP/MLIR/Correct.agda)). [`KernelTests`](../test/KernelTests.agda) shows this can be met.

## What is only tested

`make rt-test` compiles kernels with LLVM/MLIR 23. It compares every histogram and cutflow cell with the specification, for scalar, batched-with-tail and split runs of several analyses ([`exe/Emit.agda`](../exe/Emit.agda), [`runtime/test_kernel.c`](../runtime/test_kernel.c)). Only this test covers:

- the printed text of each operation, the loops around the bodies, and the `finalize` loops;
- allocating, zeroing and passing on the scratch;
- floating point (compared to relative `1e-12` on inputs exact in `f64`; inputs near a bin edge may bin differently) and indices in bounds;
- that the names `compile` accepts give valid, unambiguous MLIR.

## Limits

- Expressions have no subtraction, division or square root.
- `each` does not nest, and its body cannot fold over a collection.
- Batched kernels are mostly slower than scalar ones, by informal timing. There is no checked-in benchmark.
- A weight-only variation redoes the bin computation. The cutflow is always filled. Histograms are padded to the widest axis.
- Loops are not merged across variations or `each` blocks. There is no parallel loop; the caller can split the range into separate buffers and add them.
- The likelihood operations of [`LowerStats`](../src/HEP/MLIR/LowerStats.agda) and [`StatsAD`](../src/HEP/MLIR/StatsAD.agda) call `@hep_neg_log_*`, which nothing implements. Their output is never compiled.

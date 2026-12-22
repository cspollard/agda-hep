# Tensor lowering: state and follow-ups

How an `Analysis` becomes a kernel today, and what is left. Usage, calling convention and test coverage are in [`backends.md`](backends.md); this file's earlier phase-by-phase plan is in git history.

## State

- **Layout** from [`HEP.Backend.Plan`](../src/HEP/Backend/Plan.agda): `[nVars × nHists × nBins × 3]`, holding `(sumw, sumw2, sumwx)`; variation slot 0 is nominal; `nBins` is the largest of the axes. The cutflow is a second tensor `[nVars × nCuts × 4]` holding `(passN, failN, passW, failW)`, rows in `cutSites` order.
- **One lowering** ([`HEP.MLIR.LowerAnalysis`](../src/HEP/MLIR/LowerAnalysis.agda)) over a lane width, one `scf.for`, cuts as masks, scale factors as multiplies, repeated subexpressions removed by `agda-mlir`'s CSE.
- **Self-contained ops** ([`HEP.MLIR.Sig`](../src/HEP/MLIR/Sig.agda)): column loads from `memref` arguments, inline binning, `tensor.extract` / `tensor.insert` accumulation that bufferizes in place.
- **Variations** are resolved when the kernel is generated. A histogram slot is filled only if the variation reaches the histogram, and cutflow rows only if some cut or weight depends on it; `emitFinalize` copies nominal into the rest.
- **Proved** against a model of the operations ([`HEP.MLIR.Kernel`](../src/HEP/MLIR/Kernel.agda)): the loop body then `finalize` fills every cell correctly.
- **Tested** by `make rt-test`: the printed text, floating point and the toolchain.

## Follow-ups

- **Batched kernels are mostly slower than scalar ones.** One informal measurement (2026-12-22, Apple M2 Pro, LLVM 23, `clang -O2`, the `rt-test` kernels run 4000 times over its 1003 cache-resident events; no benchmark is checked in), in ns per event, scalar / batch 8: demo 13 / 13, edge 27 / 31, split 9 / 10, flat 2.2 / 2.7, jets 107 / 147. The likely cause is that accumulation, and every `fold` and `each` loop, is unrolled lane by lane, but this has not been profiled.
- Batched kernels unroll accumulation per lane, so code size grows with `B × fills`, where each variation a histogram depends on is another fill. A variation that only changes weights could share the bin computation.
- Each cut costs four tensor updates per event (per lane when batched) and per variation the cutflow depends on, whether or not the caller wants a cutflow.
- Histogram tensors are dense and padded to the widest axis.
- Cheap cuts are masked and expensive channels are not branched around (`scf.if`); no cost model.
- No parallel loop; splitting `[begin, end)` into separate histograms and adding them is valid (`≋`, `observe-++`).

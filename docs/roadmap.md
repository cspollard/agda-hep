# Roadmap

The goal: an ergonomic, powerful library for defining HEP analysis tasks, where category theory is the engine for refactoring and proof, compiling to fast event loops and, later, to training pipelines for simulation-based inference (SBI). The reasoning behind this ordering is in [`Audit.md`](../Audit.md) §10.

## Phases

| Phase | Deliverable | Status |
|---|---|---|
| A | Fix build and correctness items, CI | ✅ Done |
| B | Typed column schema, single `Expr`, axes in the AST, shared `Plan`, one MLIR lowering, runnable kernels | ✅ Done |
| C | Denotation, equational laws, proof-carrying rewrites with a trace, [`Semantics.md`](Semantics.md) | ✅ Done (open points below) |
| — | Systematic variations that change values (`varied`), with laws and lowering | ✅ Done |
| — | Cutflows per variation, in Agda and in the kernels | ✅ Done |
| D | A reducer core (folds over events and objects), then jagged collections: [`PhaseD.md`](PhaseD.md) | 🟡 Core, proved lowering, folds and per-object programs over one collection (D0–D3) |
| E | `collect` feature tensors for SBI (a reducer), then differentiable semantics | ⬜ |
| F | Connect stats (`StatTemplate`) and, if needed, reals / IRC refinement | ⬜ |

## Phase D: folds over events and objects

Designed in [`PhaseD.md`](PhaseD.md). The main point: an analysis is a fold over events, and channels, bins, cutflows and sums over jets are all instances of it. **D0 is done:** `Analysis` elaborates into a core of guarded, weighted emissions into reducers, histograms and cutflows are two reducers, and one lowering fills both. **D1 is done:** the kernel body and `finalize`, in a model of the MLIR operations, are proved to fill what `Eval` and `Cutflow` say ([`PhaseD.md`](PhaseD.md), "D1 as built"). **D2 is done:** a schema can hold a collection, with a general fold over it (`sum`, `count`, `max`, `any` and others are instances); jets are lists in the specification and ragged arrays in the kernels. **D3 is done:** `forEach` runs a whole analysis once per object, so histograms, cuts and scale factors work per jet, variations included ([`PhaseD.md`](PhaseD.md), "D3 as built"). **Next is D4**: more named folds (`argmin` and the like) and abstract numeric operations.

## Open items from earlier phases

- **Variations** ([`Semantics.md`](Semantics.md) §1): shifted values must be computed by an expression or read from another column via `varied`; kernels skip histograms a variation cannot reach, but still redo the bin computation for weight-only variations; kernels always fill the cutflow, with no option to leave it out; the output is not yet connected to `Stats.Model`'s templates.
- **Scale-factor invariant.** No theorem connects `Static.hasDuplicateSF` to the evaluator. `HEP.ScaleFactor` (type-level slots) is not used by the DSL.
- **Flagged analyses are still lowered** (duplicate SF, histogram conflict).
- **Stats kernels do not link** (`@hep_neg_log_*` is unimplemented). Verified tensor reverse-mode AD through `agda-mlir` (`AD.Full`) is not wired up.
- **Unused by the pipeline:** `Category.Selective`, `Category.Fold`, `ScaleFactor`, `Variation` (used only by `Stats.Model`). Connect them or move them aside (Audit §2.6).
- **Rewrites:** the static report of a rewritten analysis is not proved equal to the original's; expression equality is syntactic; no cost model (e.g. `scf.if` versus masking).
- **Performance** is unmeasured. Batched kernels accumulate lane by lane.
- **Module layout** suggestions in Audit §3 (curated `HEP.agda`, namespaces by role) are not done.

## Submodules

| Submodule | Used for | State |
|---|---|---|
| [`agda-mlir`](https://github.com/cspollard/agda-mlir.git) | `HEP.MLIR.*` | Load-bearing. |
| [`agda-reals`](https://github.com/cspollard/agda-reals.git) | `HEP.Reals.*`, `HEP.Jet.FromReals` | Kinematics adapters. Its internal logic is deliberately unused for now ([`Semantics.md`](Semantics.md) §7). |
| [`agda-jet`](https://github.com/cspollard/agda-jet.git) | `HEP.Jet.*` | `e⁺e⁻` kₜ instantiated over Bishop reals. Hadron kₜ, C/A and anti-kₜ need `ElementaryOps`. Not connected to the DSL. |
| [`qbs`](https://github.com/cspollard/qbs.git) | (none) | Nothing imports it. `HEP.QBS.Adapter` is an interface record only. |

## Constraints

- The core (`Variation`, `ScaleFactor`, `Category`, `Core`, `DSL`, `Backend`, `Transform`, `Semantics`, `Physics`, `Stats`, `Examples`) is `--without-K --safe` and does not import submodules (`make layout` checks this).
- Proofs are over exact numbers; kernels are `f64`. Keep the two claims separate.

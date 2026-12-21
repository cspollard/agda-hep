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
| D | Jagged collections with laws and lowering | ⬜ Next |
| E | Reducer generalisation (`collect` feature tensors for SBI), then differentiable semantics | ⬜ |
| F | Connect stats (`StatTemplate`) and, if needed, reals / IRC refinement | ⬜ |

## Phase D: jagged collections

Nothing is implemented yet. Intended shape (Audit §10.4), to be designed rather than taken as fixed:

- Schema gains collection columns (`jets : Coll {pt, eta, phi, m}`) next to scalar ones.
- First-order, typed combinators: `filter`, `map`, `sortBy`, `take n`, `count`, `any` / `all`, `sum`, `max`, `argmax`, `pairs`. No host closures, so `Expr` will need bound variables (it has none today).
- Semantics extends `HEP.Backend.Eval`; laws (`filter` fusion, `map` / `filter` commuting, ...) go in `HEP.Semantics.Laws`.
- Lowering to flat values plus offsets (Arrow style). Kernel arguments are flat `memref<?x...>` today, so offsets are just more arguments.
- `varied` must work for collection columns and combinators (e.g. a jet energy scale applied by `map`).
- Per-object scale factors, reduced into the event weight. This is the first real test of the scale-factor invariant.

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

- The core (`Variation`, `ScaleFactor`, `Category`, `DSL`, `Backend`, `Transform`, `Semantics`, `Physics`, `Stats`, `Examples`) is `--without-K --safe` and does not import submodules (`make layout` checks this).
- Proofs are over exact numbers; kernels are `f64`. Keep the two claims separate.

# Roadmap

The goal: an algebra of HEP analyses, where steps are combined, composed and transported by operations with laws, category theory is the engine for refactoring and proof, and the result compiles to fast event loops and, later, to training pipelines for simulation-based inference (SBI). The reasoning behind this ordering is in the [initial audit](Audit-initial.md) §10. The current state of the code is assessed in [`Audit.md`](../Audit.md).

## The goal: an algebra of analyses

Analysis steps should be values that can be combined, composed and transported by operations with laws, and the compiled code should follow from those laws. This is the purpose of the project; the DSL, the kernels and their proofs serve it.

The design is in [`Categories.md`](Categories.md). In one line: **a step is a Kleisli arrow of bags of weighted values, an analysis is an observation of steps in a commutative monoid, and transport is precomposition.** Assessed against it, 2026-12-22:

| Operation | Today | Missing |
|---|---|---|
| Combine analyses | `∥` is a commutative monoid up to order of fills; laws for `when`, `channel` and `withSF`; `share` and `fuseCuts` carry proofs | no laws for `each` (two loops over one collection are never merged), nested channels or commuting cuts; no equivalence preserves cutflows |
| Combine folds | `Fold` has `map`, `zipWith`, `premap` and `prefilter`, with their meanings proved | the profunctor and applicative laws are not stated; no scans |
| Compose steps | `Surface.GStep` chains functions `Analysis → Analysis` | steps as syntax with `⨾` and laws; a step that defines a value or a collection for later ones |
| Define objects | `forEach` and `over` run on the input collections only | collection-valued expressions; two collections in scope at once (overlap removal, pairs) |
| Transport | none | `via`: apply a step, renaming or calibration to an analysis. [`Design-notes.md`](Design-notes.md) §5.3 asked for this |
| Outputs | histograms and cutflows are reducers, which are the right algebras | the result of a run is a list of fills keyed by strings, with no operations of its own and no map to `Stats.Model` |
| Variations | proved independence of what a variation does not touch | nothing needed in the semantics; grades need laws under `⨾` |

`agda-categories` is used only by `HEP.Variation`, which the pipeline does not use. Laws are stated as small records over `≡`, and a separate module can show they are the usual structures.

## Next steps

Adopted 2026-12-22 after the [audit](../Audit.md), and reordered the same day to put the algebra first: the host interface and new operators should be built on it. Steps run in this order.

| Step | Deliverable | Done when |
|---|---|---|
| 1. Checked compilation ✅ | One entry point that returns MLIR or a list of reasons (duplicate SF, histogram conflict, bad or repeated column names, empty axis); the small proof and build gaps of [`Audit.md`](../Audit.md) §3.5 and §3.8 | done: `compile`, see [`backends.md`](backends.md) |
| **2. The calculus** (next) | `Step` with `let`, `where`, `weigh`, `each` and `⨾`; analyses as `∅`, `∥`, `channel`, `hist`, `tally`, `via`; today's constructors derived; laws 1–5 of [`Categories.md`](Categories.md) §4 | every current analysis keeps its fills and cutflows (proved), a named selection is applied to two analyses, and the kernels are unchanged. Spike: [`KleisliTests`](../test/KleisliTests.agda) |
| 3. Binding and projection | Arrows between schemas; one new binding node in the core, lowered and proved | an analysis written for one schema runs on another and on a calibrated scalar column, by one operation each |
| 4. Collections as values | Collections stay in scope inside loops; comprehensions, records, options | "good jets" is defined once and used by several analyses; overlap removal and pairs are expressible |
| 5. Results as algebras | Typed keys, homomorphisms between results, `StatTemplate` built from a run | a likelihood template comes from an analysis without hand-written glue |
| 6. Host interface | A manifest (columns, types, histogram names and axes, variations, cut rows) and one generic runner that reads it, for example from NumPy arrays | an analysis runs on a user's data without editing C |
| 7. Performance baseline | A checked-in benchmark on realistic sample sizes; then fix or remove the batched kernels | numbers recorded; batched beats scalar or is gone |
| 8. D4a: numbers | `sub`, `div`, `sqrt` and what four-vectors need, over an abstract number object | invariant mass of a fixed pair is expressible |
| 9. Random differential testing | Generated analyses and events, including values that are not exact in `f64` | runs in CI with a fixed seed |
| 10. The rest of D4 and D5 | [`PhaseD.md`](PhaseD.md) §5, as far as step 4 has not covered it | benchmark queries Q1–Q8 expressible and tested |

Every new construct is a pure map, a step or an observation ([`Categories.md`](Categories.md) §3), and comes with its meaning and its laws.

Alongside, when convenient: move what nothing uses (`Category.Selective`, `ScaleFactor`) out of the main library, and decide before Phase F whether `Reals` and `Jet` belong in this repository. Keep `deps/qbs` in view: it is the route from the bag semantics to measures for SBI ([`Categories.md`](Categories.md) §2.2).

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

Designed in [`PhaseD.md`](PhaseD.md). The main point: an analysis is a fold over events, and channels, bins, cutflows and sums over jets are all instances of it. **D0 is done:** `Analysis` elaborates into a core of guarded, weighted emissions into reducers, histograms and cutflows are two reducers, and one lowering fills both. **D1 is done:** the kernel body and `finalize`, in a model of the MLIR operations, are proved to fill what `Eval` and `Cutflow` say ([`PhaseD.md`](PhaseD.md), "D1 as built"). **D2 is done:** a schema can hold a collection, with a general fold over it (`sum`, `count`, `max`, `any` and others are instances); jets are lists in the specification and ragged arrays in the kernels. **D3 is done:** `forEach` runs a whole analysis once per object, so histograms, cuts and scale factors work per jet, variations included ([`PhaseD.md`](PhaseD.md), "D3 as built"). D4 (numbers, then more named folds such as `argmin`) and D5 (several bound objects) are steps 4, 8 and 10 above.

## Open items from earlier phases

- **Variations** ([`Semantics.md`](Semantics.md) §1): shifted values must be computed by an expression or read from another column via `varied`; kernels skip histograms a variation cannot reach, but still redo the bin computation for weight-only variations; kernels always fill the cutflow, with no option to leave it out; the output is not yet connected to `Stats.Model`'s templates.
- **Scale factors.** `HEP.ScaleFactor` (type-level slots) is not used by the DSL.
- **Stats kernels do not link** (`@hep_neg_log_*` is unimplemented). Verified tensor reverse-mode AD through `agda-mlir` (`AD.Full`) is not wired up.
- **Unused by the pipeline:** `Category.Selective`, the dense histograms of `Category.Fold` (only `BinMoments` is used), `ScaleFactor`, `Variation` (used only by `Stats.Model`). Connect them or move them aside ([initial audit](Audit-initial.md) §2.6).
- **Rewrites:** the static report of a rewritten analysis is not proved equal to the original's; expression equality is syntactic; no cost model (e.g. `scf.if` versus masking).
- **Performance** has no benchmark. An informal timing has the batched kernels mostly slower than the scalar ones ([`TensorPlan.md`](TensorPlan.md)).
- **Checks.** `compile` rejects bad names, but that the accepted ones give valid, unambiguous MLIR is not proved. Kernels do not check the offsets they are given.
- **Module layout** suggestions in [initial audit](Audit-initial.md) §3 (curated `HEP.agda`, namespaces by role) are not done.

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

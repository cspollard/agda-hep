# Roadmap

The goal: an algebra of HEP analyses, where steps are combined, composed and transported by operations with laws, category theory is the engine for refactoring and proof, and the result compiles to fast event loops and, later, to training pipelines for simulation-based inference (SBI). The reasoning behind this ordering is in the [initial audit](Audit-initial.md) §10. The current state of the code is assessed in [`Audit.md`](../Audit.md).

## The goal: an algebra of analyses

Analysis steps should be values that can be combined, composed and transported by operations with laws, and the compiled code should follow from those laws. This is the purpose of the project; the DSL, the kernels and their proofs serve it.

The design is in [`Categories.md`](Categories.md). In one line: **a step is a Kleisli arrow of bags of weighted values, an analysis is an observation of steps in a commutative monoid, and transport is precomposition.** Assessed against it, 2026-12-23:

| Operation | Today | Missing |
|---|---|---|
| Combine analyses | `∥` is a commutative monoid up to order of fills; laws for `when`, `channel`, `withSF` and `each`; `share` and `fuseCuts` carry proofs; `≋ᶠ` is equality of cutflows; analyses equal by the laws of sums (`≈ᵗ`) have the same fills, bins and cutflow counts | no rewrite merges two loops over one collection; no laws for nested channels; `share` and `fuseCuts` say nothing about cutflows |
| Combine folds | `Fold` has `map`, `zipWith`, `premap` and `prefilter`, with their meanings proved | the profunctor and applicative laws are not stated; no scans |
| Compose steps | `Step` and `Pipeline` (a step that records on the way, what a `do` block builds) are syntax with `⨾`, and laws 1–5 of [`Categories.md`](Categories.md) §4 hold of steps | a step that defines a collection for later ones (`letStep` and `alongStep` define scalar columns) |
| Define objects | a selection of one collection with computed fields is a value (`Coll`), folded and looped over by derived forms, with laws | a selection in an arrow, so that an existing analysis runs on it; two collections in scope at once (overlap removal, pairs) |
| Transport | `via` puts any step in front of an analysis, including a calibration of scalar columns (`arrˢ`, `along`); `renameᵃ` moves it to another schema. Proved for fills, bins and cutflow counts | calibrate the objects of a collection |
| Outputs | histograms and cutflows are reducers, which are the right algebras | the result of a run is a list of fills keyed by strings, with no operations of its own and no map to `Stats.Model` |
| Variations | proved independence of what a variation does not touch | nothing needed in the semantics; grades need laws under `⨾` |

The syntax of analyses and steps is the free presheaf over a path category (`HEP.DSL.Analysis`, `HEP.DSL.Step`), and the meaning of an analysis as a whole (`HEP.Semantics.Meaning`, step 3′) is built from `agda-categories`, as is `HEP.Variation`. The evaluators and the lowering are algebras over the syntax.

## Next steps

Adopted 2026-12-22 after the [audit](../Audit.md), and reordered the same day to put the algebra first: the host interface and new operators should be built on it. Steps 1a and 1b were added when variances were found to be per fill. Steps run in this order.

| Step | Deliverable | Done when |
|---|---|---|
| 1. Checked compilation ✅ | One entry point that returns MLIR or a list of reasons (duplicate SF, histogram conflict, bad or repeated column names, empty axis); the small proof and build gaps of [`Audit.md`](../Audit.md) §3.5 and §3.8 | done: `compile`, see [`backends.md`](backends.md) |
| 1a. Variances per event, in the specification ✅ | A bin means `(Σy, Σy², Σwx)`, with `y` one event's total weight in it (`binState`); histograms as families of counters with covariances; the check `fillsOnceAt` for where fills and events agree | done: `HEP.Semantics.PerEvent`, `HEP.Semantics.Counters`, `HEP.Backend.FillsOnce` |
| 1b. Variances per event, in the kernels ✅ | Kernels that square each event's total, through a scratch, for the histograms an event may fill twice (`needScratch`); the others are unchanged | done: `kernel-bin` holds for every analysis, and `rt-test` compares with `binState`. For the jets analysis it costs about 20% more time per event scalar and 10% batched, up to 2.6 times for the test analysis that fills little else, and nothing where no histogram needs it ([`backends.md`](backends.md)) |
| 2. The calculus ✅ | `Step` with `where`, `weigh` and `⨾`; counted steps (`cut`, now a `Pipeline`); looping left to `each`; `guard`, `withSF` and `when` are steps applied to an analysis; laws 1–5 of [`Categories.md`](Categories.md) §4 | done: `HEP.DSL.Step`, `HEP.Semantics.Step`. [`StepTests`](../test/StepTests.agda) applies one selection to two analyses |
| 3. Binding and projection ✅ (3d left) | Arrows between schemas, one expression or collection reference per column; the `let` step; one new binding node in the core, lowered and proved. Designed in [`Categories.md`](Categories.md) §9, in stages: **3a** to **3c** done (renamings and arrows; `bind` and `arr`, with the transport theorem; the lowering and its proof); **3d** refinements, when needed | an analysis written for one schema runs on another and on a calibrated scalar column, by one operation each |
| **3′. One meaning** ✅ (M0 to M4 done) | Analyses as the free presheaf of commutative monoids on their leaves, over the category of steps. Their meaning is what each event's leaves record; the specification of fills, bins and cutflows is made of images of it, the evaluators and the core are proved to agree, and each law is proved once. [`Meaning.md`](Meaning.md), stages M0 to M4. **M0**: a cutflow row is a channel path and a name. **M1**: the setting in the library, with the evaluators proved to be images of `meaning`. **M2**: `Analysis` *is* the free presheaf, the DSL is notation for it, steps are chains of generators, and the laws come from `𝕄` and `meaning`. **M3**: `HEP.Semantics.Specification` is the definition, `rt-test` compares kernels with it, and the second translation of the bridge is gone. **M4**: a new generator or leaf is cheap (done: the evaluators and most proofs are uniform in the generator). The variations a generator or leaf lists are proved to be all it uses, so no universe that could differ from nominal is left out (done). A `do` block of `HEP.DSL.Surface` builds a `Pipeline`, syntax with a composition and laws (done). The remaining folds are `interpret` where that pays, and analyses equal by the laws of the free presheaf have the same outputs (done). Next is step 4 | there is one definition of what an analysis means, each law has one proof, and kernels print the same text |
| 4. Collections as values | Collections stay in scope inside loops; comprehensions, records, options | "good jets" is defined once and used by several analyses; overlap removal and pairs are expressible. Designed in [`Collections.md`](Collections.md), in stages. Stage 1 ✅: a selected and calibrated collection is defined once, with folds and loops over it (`HEP.DSL.Collection`, `HEP.Semantics.Collection`). **Next:** stage 2, selections in arrows |
| 5. Results as algebras | Typed keys, homomorphisms between results, `StatTemplate` built from a run. **Merging bins**: always for yields; for variances when `fillsOnceAt` passes, otherwise from covariances or refused. **Covariances as an output**, on request, for chosen bins or histograms. | a likelihood template comes from an analysis without hand-written glue |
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
| F | Connect stats (`StatTemplate`), [say what `Σw` and `Σw²` approximate](#long-term-the-distributions-behind-the-stored-sums) and, if needed, reals / IRC refinement | ⬜ |

## Phase D: folds over events and objects

Designed in [`PhaseD.md`](PhaseD.md). The main point: an analysis is a fold over events, and channels, bins, cutflows and sums over jets are all instances of it. **D0 is done:** `Analysis` elaborates into a core of guarded, weighted emissions into reducers, histograms and cutflows are two reducers, and one lowering fills both. **D1 is done:** the kernel body and `finalize`, in a model of the MLIR operations, are proved to fill what `Eval` and `Cutflow` say ([`PhaseD.md`](PhaseD.md), "D1 as built"). **D2 is done:** a schema can hold a collection, with a general fold over it (`sum`, `count`, `max`, `any` and others are instances); jets are lists in the specification and ragged arrays in the kernels. **D3 is done:** `forEach` runs a whole analysis once per object, so histograms, cuts and scale factors work per jet, variations included ([`PhaseD.md`](PhaseD.md), "D3 as built"). D4 (numbers, then more named folds such as `argmin`) and D5 (several bound objects) are steps 4, 8 and 10 above.

## Long term: the distributions behind the stored sums

A histogram stores `Σy` and `Σy²` per bin, with `y` an event's total weight in the bin, and a fit then treats them as a distribution. The goal is to prove which distribution the bin contents really have, which one a fit puts in its place, and how far apart they are. None of the statements about probability is proved yet, and it does not block the steps above.

**The model.** Events are independent draws from a law on `(weight, observables)`, and their number is Poisson with mean `λ`. The bin contents are then a sum of a Poisson number of independent vectors `y`: a *compound Poisson* vector. In order:

1. **Moments.** `E[Σy] = λ E[y]` and `Cov(Σyᵢ, Σyⱼ) = λ E[yᵢyⱼ]`, so `Σyᵢyⱼ` over events is an unbiased estimate of the covariance. This turns the main statistical claim of [`Categories.md`](Categories.md) §2.5 into a theorem.
2. **Independent bins.** If no event contributes to two bins, the bins are independent, not only uncorrelated. With unit weights each bin is exactly Poisson. This gives the statistical meaning of a diagonal covariance. The part about sums is proved: the off-diagonal is zero for every sample exactly when no event contributes to two bins (`uncorrelated⇔oneBin` in `HEP.Semantics.Counters`).
3. **What two numbers cannot say.** Laws of `y` with equal first and second moments and different third moments give different bin distributions, so `(Σy, Σy²)` fixes an approximation and not a distribution.
4. **The approximations.** Two are in common use, and both match the stored mean and variance:
   - the scaled Poisson `s · Poisson(n)` with `s = Σy²/Σy` and `n = (Σy)²/Σy²`. It is exact when all non-zero weights are equal, and needs `Σy > 0`;
   - the Gaussian with mean `Σy` and variance `Σy²`, for large `λ`.

   Each needs a bound on its error, or at least a limit theorem. Chebyshev's inequality gives a first, weaker bound for any law with these moments.
5. **The likelihood.** Connect these to the terms of `Stats.Model`, including the finite size of simulated samples, where the stored sums are themselves random estimates.

Also to settle: a sample generated with a fixed number of events has a multinomial count, so its bins are weakly anticorrelated and the Poisson model is an approximation.

**What the submodules offer** (read 2026-12-22, not tried):

| Needed | Where |
|---|---|
| Measures, products, independence, iid families, covariance matrices | `qbs`: `Continuous.{SFinite,Product,Independence,IID,RandomVector}` |
| Moments of sums of a fixed number of draws, Chebyshev, the weak law | `qbs`: `Inference.{IIDLaw,WeakLaw}` |
| Gaussians, with mean and variance | `qbs`: `Inference.{GaussReal,GaussShift,GaussVar}` |
| `exp` and series, to normalise a Poisson | both; `agda-reals`: `Data.Real.Abstract`, with Bishop's reals as the instance |
| The Poisson distribution, sums of a random number of draws, a central limit theorem | neither. The first two look like the place to start; the last is a large piece of work |

Two costs to plan for: the continuous model of `qbs` takes excluded middle as a module parameter, and it has its own numbers, so a map from the rationals of `Eval` is needed. These proofs live outside the core directories, which do not import submodules.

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
| [`qbs`](https://github.com/cspollard/qbs.git) | (none) | Nothing imports it. `HEP.QBS.Adapter` is an interface record only. Planned use: [the distributions behind the stored sums](#long-term-the-distributions-behind-the-stored-sums). |

## Constraints

- The core (`Variation`, `ScaleFactor`, `Category`, `Core`, `DSL`, `Backend`, `Transform`, `Semantics`, `Physics`, `Stats`, `Examples`) is `--without-K --safe` and does not import submodules (`make layout` checks this).
- Proofs are over exact numbers; kernels are `f64`. Keep the two claims separate.

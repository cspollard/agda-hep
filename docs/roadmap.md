# Roadmap

The purpose is simulation-based inference: [`Model.md`](Model.md) says what the whole pipeline means. The means is an algebra of analyses ([`Categories.md`](Categories.md)): steps, analyses and results are values with operations and laws, and fast code follows from the laws.

## Built

The loop over simulated events, from a typed schema to a kernel.

| | Where |
|---|---|
| The language: analyses, steps, pipelines, arrows between schemas, systematic variations, collections with folds and loops, selections as values, infix operators, columns and collections by name | `HEP.DSL.*`; [tutorial](Tutorial.lagda.md) |
| One meaning, a specification made of its images, and laws | `HEP.Semantics.*`; [`Semantics.md`](Semantics.md) |
| Results: histograms with the variance of event totals, covariances between bins, cutflows | `HEP.Semantics.{PerEvent,Counters}` |
| From simulation to a likelihood, over an interface to measures: unbiased estimates for every analysis, likelihoods in general, Poisson, binned and shape-only data, interpolation between runs, and one worked example | `HEP.Stats.*`, `HEP.Examples.Counting`; [`Model.md`](Model.md) |
| Checked compilation to kernels, proved in a model of MLIR and tested against the specification | `HEP.MLIR.*`; [`backends.md`](backends.md) |

## L1, the pipeline end to end

Done: from a model to a likelihood, on one worked example with several bins, with every approximation named ([`Model.md`](Model.md), "Plan"). The example is [`HEP.Examples.Counting`](../src/HEP/Examples/Counting.agda), built from the theorems of `HEP.Stats` over an interface that [`qbs`](qbs-requests.md) satisfies (`HEP.QBS.Instance`).

## After L1

First comes a short design, to be reviewed before any code, of named parameters and points of parameter space: HistFactory-like likelihoods and typed results need both. The order after that is still to be decided. Each new construct is a pure map, a step or an observation, and comes with its meaning and laws.

**Inference**

- **Points of parameter space.** A run takes a finite set of points, each shifting any number of parameters. Today it shifts one at a time. Parameters and scale factors have names; today they are bare numbers, so two that pick the same one are silently one. An up/down pair is two points of one parameter, and the likelihood uses the same names.
- **Typed results.** Counts, rates and signed estimates as different types, with typed keys and homomorphisms between them, such as merging bins (variances merge if `fillsOnceAt` passes, and otherwise need covariances). Results at points, with errors that are shared (one sample) or independent (different samples). A likelihood template comes from a run with no hand-written glue.
- **HistFactory-like likelihoods**, the usual binned model: channels × samples × modifiers, with constraint terms. There already: Poisson bins, sums of samples with strengths, any interpolation, products of independent measurements, a Poisson constraint. Missing:
  - several channels that share parameters, and modifiers as values that combine: free and constrained normalisations, correlated shapes, a free or constrained factor for each bin;
  - the standard interpolations (piecewise linear and exponential, and the smooth ones), each as an `Interpolation`, with the hypothesis it stands for;
  - Gaussian constraints. Their auxiliary data are real numbers, and `Measures` has only discrete spaces, so this needs more from the interface (`qbs` has the reals);
  - the per-bin term for finite simulation, which is the item below;
  - reading or writing a `pyhf` workspace, to compare values with an independent implementation.
- **Correlated entries.** One input row is one event. Samples whose rows belong together, such as NLO counter-events, need a column that groups them, or must be refused.
- **Data and simulation.** A run on data must leave out scale factors and variations. Nothing enforces that yet.
- **Learned ratios and summaries.** Losses and features as reducers, then derivatives. For derivatives, `agda-mlir` now proves that the SSA block it generates for `grad` of a loss computes the true gradient (`AD.Full.EndToEnd`), over exact scalars whose order is decidable; our folds over events are not in its language. `collect`, which returns features of each event, needs an output buffer whose size depends on the data.
- **Finite simulation.** The sample as one more measurement in the likelihood. The law of a bin is compound Poisson. Two approximations match its mean and variance, the scaled Poisson and the Gaussian, and each needs a bound on its error.
- **Rates estimated as zero or negative**, as samples with negative weights allow. This is delicate: refusing, clipping and merging bins each change the inference. It belongs with finite simulation.

**Language**

- **Column types** beyond `num` and `bool`, when an example needs them: integers first (charges, counts, flags), then categories (flavour, data-taking period). Each needs a meaning, an input buffer, a lowering and its proofs.
- **Collections, stage 2** ([`Collections.md`](Collections.md)): selections in arrows, then several objects in scope, for pairs and overlap removal.
- **Numbers.** `Expr` has no subtraction, division or square root, so no invariant masses. Histograms are one-dimensional and uniform.
- A target for coverage: the eight queries of the [ADL benchmark](https://arxiv.org/abs/2104.12615).

**Use**

- **Host interface.** A manifest of columns, histograms, variations and cuts, and one runner that reads it, so that an analysis runs on a user's data without editing C.
- **Performance.** A checked-in benchmark, then fix or remove the batched kernels, which were mostly slower in an informal timing.
- **Random differential testing**, including values that are not exact in `f64`. Tests now use hand-written analyses and exact inputs.

## Known weaknesses

- **Only tested, not proved:** the printed MLIR, the toolchain, and rounding. That accepted names give unambiguous MLIR is not proved, and kernels do not check the offsets they are given.
- **Rewrites** (`HEP.Transform.*`) are not proved to keep cutflows or the static report, and `compile` does not apply them.
- **Kernels** always fill the cutflow, and redo the binning for variations that change only a weight.
- **`HEP.Stats.Model` is a toy**, apart from the rest of `HEP.Stats`: linear interpolation only, no term for finite simulation, and nothing minimises. Its kernels do not link.
- **Not used by the pipeline:** `Category.Selective`, `ScaleFactor`, the dense histograms of `Category.Fold`, `Physics`, `Reals`, `Jet`, `QBS.Adapter`. `HEP.agda` still exports some of them. Connect them or move them out.

## Submodules

| | Used for |
|---|---|
| [`agda-mlir`](https://github.com/cspollard/agda-mlir) | the kernels (`HEP.MLIR.*`) |
| [`agda-reals`](https://github.com/cspollard/agda-reals), [`agda-jet`](https://github.com/cspollard/agda-jet) | adapters for kinematics and jet clustering, not connected to the language |
| [`qbs`](https://github.com/cspollard/qbs) | the general instance of `HEP.Stats.Measures` and of Poisson processes (`HEP.QBS.Instance`), for [`Model.md`](Model.md) |

The core is `--without-K --safe` and imports no submodule (`make layout`). Proofs are over exact numbers and kernels are `f64`: keep the two claims apart. Each submodule is pinned to a commit of its `main`. `agda-reals` and `agda-mlir` have submodules of their own (`agda-logic`, `agda-nn`), which nothing we import needs.

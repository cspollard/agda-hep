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

First come named parameters and points of parameter space: HistFactory-like likelihoods and typed results need both. The design is in [`Parameters.md`](Parameters.md), in four stages. Names and points are built (stages 1 and 2); stage 3, points as an input of the run, is next.

**Then, proposed: a first real analysis**, such as the mass peak of `Z → μμ`, from files to a fitted signal strength. In this order:

1. a manifest and a generic runner ("Use");
2. histograms with under- and overflow and edges of any width ("Language");
3. arithmetic for masses and angles, with a policy for NaN ("Language");
4. two objects in scope ("Language");
5. an export to `pyhf`, which does the fit ("Inference").

The order after that is still to be decided. Each new construct is a pure map, a step or an observation, and comes with its meaning and laws.

**Inference**

- **Points of parameter space** ([`Parameters.md`](Parameters.md)). A run takes a finite set of points, each shifting any number of parameters. The meaning is defined at any point; `compile` still shifts one parameter at a time. Left are the list of points as an input, with its checks, and a likelihood that uses the same points.
- **Typed results.** Counts, rates and signed estimates as different types, with typed keys and homomorphisms between them, such as merging bins (variances merge if `fillsOnceAt` passes, and otherwise need covariances). Results at points, with errors that are shared (one sample) or independent (different samples). A likelihood template comes from a run with no hand-written glue.
- **HistFactory-like likelihoods**, the usual binned model: channels × samples × modifiers, with constraint terms. There already: Poisson bins, sums of samples with strengths, any interpolation, products of independent measurements, a Poisson constraint. Missing:
  - several channels that share parameters, and modifiers as values that combine: free and constrained normalisations, correlated shapes, a free or constrained factor for each bin;
  - the standard interpolations (piecewise linear and exponential, and the smooth ones), each as an `Interpolation`, with the hypothesis it stands for;
  - Gaussian constraints. Their auxiliary data are real numbers, and `Measures` has only discrete spaces, so this needs more from the interface (`qbs` has the reals);
  - the per-bin term for finite simulation, which is the item below;
  - writing a `pyhf` workspace from the outputs of a run. This gives a fit, limits and profiling before we have any of our own, and an independent implementation to compare values with. Only models of its form can be written, and `HEP.Stats` stays the specification.
- **A likelihood that runs.** `HEP.Stats` is a theory: nothing evaluates its likelihoods on the output of a kernel. Later, and for what `pyhf` cannot express: compile the negative log-likelihood and its gradient, and minimise it.
- **Correlated entries.** One input row is one event. Samples whose rows belong together, such as NLO counter-events, need a column that groups them, or must be refused.
- **Data and simulation.** A run on data must leave out scale factors and variations. Nothing enforces that yet: `DataKind` is defined and not used.
- **Learned ratios and summaries.** Losses and features as reducers, then derivatives. For derivatives, `agda-mlir` now proves that the SSA block it generates for `grad` of a loss computes the true gradient (`AD.Full.EndToEnd`), over exact scalars whose order is decidable; our folds over events are not in its language. `collect`, which returns features of each event, needs an output buffer whose size depends on the data.
- **Finite simulation.** The sample as one more measurement in the likelihood. The law of a bin is compound Poisson. Two approximations match its mean and variance, the scaled Poisson and the Gaussian, and each needs a bound on its error.
- **Rates estimated as zero or negative**, as samples with negative weights allow. This is delicate: refusing, clipping and merging bins each change the inference. It belongs with finite simulation.

**Language**

- **Column types** beyond `num` and `bool`, when an example needs them: integers first (charges, counts, flags), then categories (flavour, data-taking period). Each needs a meaning, an input buffer, a lowering and its proofs.
- **Collections, stage 2** ([`Collections.md`](Collections.md)): selections in arrows, then several objects in scope, for pairs and overlap removal.
- **Collections in scope together** (stage 5 there), for `m_ll`, `m_jj` and overlap removal. It changes the core and the kernels, and needs its own design. A leading and subleading object by a fold may be enough for a first `Z → μμ`.
- **Numbers.** `Expr` has no subtraction, division, absolute value, square root or trigonometry, so no invariant masses or `ΔR`. Values are exact rationals: subtraction and absolute value fit, division needs a rule at zero, and a square root or a cosine is not rational. **Open:** what those mean. They could be operations that the semantics takes as given, or values could be reals, whose order is not decidable.
- **NaN.** `a > b` is `¬ (b ≥ a)`, right over ℚ, but true in a kernel if either side is NaN. Such an event passes the cut and is put in the first bin. Give strict comparisons their own operations, false on NaN. **Open:** `¬ (b ≥ a)` and `a > b` then differ in a kernel, though the laws make them equal; the alternative is to refuse NaN in the input, and in any operation that can make one.
- **Histograms** are one-dimensional and uniform, and what is off the axis goes in the first or last bin. Needed: under- and overflow kept apart or dropped, as the axis says; edges of any width; then two dimensions.
- A target for coverage: the eight queries of the [ADL benchmark](https://arxiv.org/abs/2104.12615).

**Use**

- **Host interface.** `compile` also writes a manifest (JSON) of columns, histograms with their axes, variations and cuts, and one runner reads it, so that an analysis runs on a user's data without editing C. The runner checks the offsets of collections, which kernels trust.
- **Files.** The kernels' columns and offsets are laid out nearly as Arrow's, so a thin runner in Python can read Parquet, Arrow and ROOT through existing libraries (`pyarrow`, `awkward`, `uproot`). A native driver, emitted as MLIR and calling a small C library, may come later. Parsing these formats in emitted MLIR is not planned.
- **Performance.** A checked-in benchmark, then fix or remove the batched kernels. They were mostly slower in an informal timing, and are most of the emitted text (in `rt-test`, 20,300 lines against 2,400 for the body of one analysis), which slows its compilation.
- **Random differential testing**, including values that are not exact in `f64`. Tests now use hand-written analyses and exact inputs.

## Known weaknesses

- **Only tested, not proved:** the printed MLIR, the toolchain, and rounding. That accepted names give unambiguous MLIR is not proved, and kernels do not check the offsets they are given.
- **Rewrites** (`HEP.Transform.*`) are not proved to keep cutflows or the static report, and `compile` does not apply them. Prove that, then apply them.
- **Kernels** always fill the cutflow, redo the binning for variations that change only a weight, and pad every histogram to the widest axis.
- **One LLVM release.** The text and the passes are tested with LLVM/MLIR 23 only, and neither is stable across releases.
- **`HEP.Stats.Model` is a toy**, apart from the rest of `HEP.Stats`: linear interpolation only, no term for finite simulation, and nothing minimises. Its kernels do not link.
- **Not used by the pipeline:** `Category.Selective`, `ScaleFactor`, the dense histograms of `Category.Fold`, `Physics`, `Reals`, `Jet`, `QBS.Adapter`. `HEP.agda` still exports some of them. Connect them or move them out.

## Housekeeping

- **Take the unused modules out of `HEP.agda`** first, and then decide about each: `Variation`, `ScaleFactor`, `Stats.Model` with `MLIR.LowerStats` and `MLIR.StatsAD`, `QBS.Adapter`. Some tests use them.
- **`agda-reals` and `agda-jet`** are only reached through adapters that the pipeline does not use. **Open:** keep them in `make check`, or give them a target of their own, as `qbs` has. `agda-jet` prints many `UnsupportedIndexedMatch` warnings, to be fixed there.
- **Share more with `agda-mlir`.** `HEP.MLIR.Sig` has its own arithmetic, comparisons and constants, and `LowerAnalysis` prints function headers and loops by hand. Before we could use theirs, `agda-mlir` would need decimal literals, ordered comparisons, Boolean operations and `select`, and functions with arguments and loops. Removing the batched kernels comes first, since its operations are scalar.
- **One way to check out the submodules.** `CLAUDE.md` says not recursively; the clone command in `README.md` and CI do it recursively.
- **Emitted text:** a newline is missing between some functions (`}func.func`). It is harmless.

## Submodules

| | Used for |
|---|---|
| [`agda-mlir`](https://github.com/cspollard/agda-mlir) | the kernels (`HEP.MLIR.*`) |
| [`agda-reals`](https://github.com/cspollard/agda-reals), [`agda-jet`](https://github.com/cspollard/agda-jet) | adapters for kinematics and jet clustering, not connected to the language |
| [`qbs`](https://github.com/cspollard/qbs) | the general instance of `HEP.Stats.Measures` and of Poisson processes (`HEP.QBS.Instance`), for [`Model.md`](Model.md) |

The core is `--without-K --safe` and imports no submodule (`make layout`). Proofs are over exact numbers and kernels are `f64`: keep the two claims apart. Each submodule is pinned to a commit of its `main`. `agda-reals` and `agda-mlir` have submodules of their own (`agda-logic`, `agda-nn`), which nothing we import needs.

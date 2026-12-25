# Roadmap

The only plan. What is built is in [`Model.md`](Model.md), §8, and [`Language.md`](Language.md).

**Histograms are a special case**, the one where `Y` is finite, and not the aim. Theory is stated for any `Y` first, and an output of the language is any fold of an event's records, such as a loss or its gradient.

## Now

**One definition of an output.** An analysis turns an event `e` into a finite bag of weighted values, `m(e) ∈ Bag(ℚ × Y)`. An *output* is a commutative monoid `N` and a function `φ : Bag(ℚ × Y) → N`. A *run* is the monoid homomorphism `Bag(Event) → N` with `e ↦ φ(m(e))`. So an output is an integrand, and a run estimates its integral: `E[run] = n · E_P[φ ∘ m]`. The run is a homomorphism over events; `φ` need not be one within an event, as `Σy²` shows. Histograms (`Bins → ℚ³`), losses (`Θ → ℚ`), their gradients (`Θ → ℚᵈ`) and keeping everything (`Bag(Bag(ℚ × Y))`) are instances.

The meaning and the language are built ([`Language.md`](Language.md), “The meaning”). `compile` refuses written outputs. What is left:

1. *Core and kernels.* One accumulation for the syntax of written outputs, and its inputs `Θ` as inputs of a kernel.
2. *A learned density ratio*, from a loss and its gradient. This is item 3 below.

## Next

**1. Points as an input of a run.** Parameters have names, and the meaning and the evaluators work at any point, but `compile` only shifts one parameter at a time.

- `compile` takes a list of points. The default stays nominal and each shift alone. `check` refuses a point given twice; a setting that no expression handles, if the analysis mentions the parameter; and a shift that hides another at a point that is run, as `varied jes up (varied jer up pt smeared) scaled` does where both are shifted. For the last, the side chosen must mention every other shifted parameter that the side not chosen mentions.
- The same list gives the points of the likelihood (`HEP.Stats.Fit`), in place of the glue written by hand in `HEP.Examples.Counting`. That a shift describes nature stays a hypothesis.

**2. General spaces.** `HEP.Stats.Measures` takes spaces to be plain sets, which the `qbs` instance makes discrete. So there are no priors or constraints with a density on real parameters, no continuous observables, and no statement that a likelihood is measurable in `θ`.

- `Measures` gets spaces and morphisms, with products and function spaces. Today's sets are the discrete case. `qbs` is cartesian closed (`QBS.Exponential`), and we do not use it yet.
- The goal is the likelihood as a morphism `Θ × D → W`, and so `D → W^Θ`: random data give a random function of `θ`. Inference that is a morphism `W^Θ → Answer` then has a sampling distribution, which coverage and p-values need. For Poisson data `qbs` has the first (`LK` in `QBS.Inference.PoissonLikelihood`).
- This gives neither the existence of a density nor continuity in `θ`. Integrating over a nuisance parameter is a morphism; a supremum over a continuous one need not be, so profiling needs an argument of its own, such as continuity.

**3. Learned densities.** The likelihood of unbinned data from a learned ratio: losses as folds, then their gradients, as outputs of a run. The error of the learned function is a named hypothesis.

**4. Convergence.** A run of any analysis converges as the sample grows, and then so does the likelihood at each simulated `θ`, given that the estimated density converges at the observed data. For bins that follows from the first part; a learned or smoothed density has an error of its own. `qbs` has the weak law with a rate and the variance of a Poisson sum. `HEP.Stats.Measures` needs an order on its numbers, and second moments.

**5. A first real analysis**, such as the mass peak of `Z → μμ`, from files to a fitted signal strength, unbinned as well as binned. It needs:

- a manifest from `compile` and one runner that reads it, with input from Parquet, Arrow or ROOT through existing Python libraries;
- under- and overflow, and bins of any width;
- arithmetic for masses and angles. **Open:** what division by zero and square roots mean over exact numbers. And NaN: `a > b` is `¬ (b ≥ a)`, so today it passes a cut;
- two objects in scope, which changes the core and the kernels. A leading and a subleading object may be enough at first;
- an export to `pyhf`, which does the binned fit.

## Later

- **HistFactory-like likelihoods:** channels that share parameters, modifiers as values, Gaussian constraints (after general spaces), the standard interpolations.
- **Finite simulation** as a term of the likelihood, with a bound on the error of its approximation, and yields estimated as zero or negative.
- **Typed results:** counts, rates and estimates, and maps between them such as merging bins. Bins that share events need covariances.
- **Collections:** a selection inside an arrow, so that an existing analysis runs on good jets. Integer and category columns.
- **Data and simulation** told apart: a run on data must leave out scale factors and variations. Rows that belong to one event, such as NLO counter-events, must be grouped or refused.
- **Testing:** random analyses against the specification, and a benchmark.

## Weak points and cleaning up

- Batched kernels are mostly slower than scalar ones, by informal timing, and are most of the emitted text. Measure, then fix or remove them.
- Rewrites (`HEP.Transform`) are not proved to keep cutflows, and `compile` does not apply them.
- Not used by the pipeline: `Category.Selective`, `Category.Effect` with `Semantics.Bridge`, `ScaleFactor`, the dense histograms of `Category.Fold`, `Physics`, `Reals`, `Jet`, `QBS.Adapter`, and the toy `Stats.Model` with its lowering. Connect them or remove them.
- Kernels redo the binning when a shift changes only a weight. MLIR text is tested with LLVM 23 only.

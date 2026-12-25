# Roadmap

The only plan. What is built is in [`Model.md`](Model.md), §8, and [`Language.md`](Language.md).

## Next

**1. Named parameters and points.** Today a systematic is a number, so two authors who both pick `1` have made one systematic, and a run shifts one at a time.

- *Being built, on its own branch:* a parameter is its name, and equal names are the same parameter, as in HistFactory. A point gives integer settings to finitely many parameters; nominal is the empty point. Scale-factor slots get names of their own.
- *Then:* the evaluators and `compile` take a list of points. The default stays nominal and each shift alone. `check` refuses a point given twice; a setting that no expression handles, if the analysis mentions the parameter; and a shift that hides another at a point that is run, as `varied jes up (varied jer up pt smeared) scaled` does where both are shifted. For the last, the side chosen must mention every other shifted parameter that the side not chosen mentions.
- *Then:* the same list gives the points of the likelihood (`HEP.Stats.Fit`), in place of the glue written by hand in `HEP.Examples.Counting`. That a shift describes nature stays a hypothesis.

**2. Convergence.** A run of any analysis converges as the sample grows, and then so does the likelihood at each simulated `θ`: first for bins, then for a learned or smoothed density, with its own error. `qbs` has the weak law with a rate and the variance of a Poisson sum. `HEP.Stats.Measures` needs an order on its numbers, and second moments.

**3. A first real analysis**, such as the mass peak of `Z → μμ`, from files to a fitted signal strength. It needs:

- a manifest from `compile` and one runner that reads it, with input from Parquet, Arrow or ROOT through existing Python libraries;
- under- and overflow, and bins of any width;
- arithmetic for masses and angles. **Open:** what division by zero and square roots mean over exact numbers. And NaN: `a > b` is `¬ (b ≥ a)`, so today it passes a cut;
- two objects in scope, which changes the core and the kernels. A leading and a subleading object may be enough at first;
- an export to `pyhf`, which does the fit.

## Under review

**One type for steps, pipelines and analyses:** something that reads a row, records, and may pass rows on. And one definition of an output: a function of an event's records into a commutative monoid, added over events.

## Later

- **HistFactory-like likelihoods:** channels that share parameters, modifiers as values, Gaussian constraints (`Measures` has only discrete spaces), the standard interpolations.
- **Unbinned data:** learned ratios, with losses as folds, then their gradients.
- **Finite simulation** as a term of the likelihood, with a bound on the error of its approximation, and yields estimated as zero or negative.
- **Typed results:** counts, rates and estimates, and maps between them such as merging bins. Bins that share events need covariances.
- **Collections:** a selection inside an arrow, so that an existing analysis runs on good jets. Integer and category columns.
- **Data and simulation** told apart: a run on data must leave out scale factors and variations. Rows that belong to one event, such as NLO counter-events, must be grouped or refused.
- **Testing:** random analyses against the specification, and a benchmark.

## Weak points and cleaning up

- Batched kernels are mostly slower than scalar ones, by informal timing, and are most of the emitted text. Measure, then fix or remove them.
- Rewrites (`HEP.Transform`) are not proved to keep cutflows, and `compile` does not apply them.
- Not used by the pipeline: `Category.Selective`, `Category.Effect` with `Semantics.Bridge`, `ScaleFactor`, the dense histograms of `Category.Fold`, `Physics`, `Reals`, `Jet`, `QBS.Adapter`, and the toy `Stats.Model` with its lowering. Connect them or remove them.
- Kernels redo the binning when a variation changes only a weight. MLIR text is tested with LLVM 23 only.

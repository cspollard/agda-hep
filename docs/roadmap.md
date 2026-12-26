# Roadmap

The plan. The immediate next step, with what is needed to start on it, is in `NEXT.md` at the root, a note that git ignores. What is built is in [`Model.md`](Model.md), §8, and [`Language.md`](Language.md).

**Histograms are a special case**, the one where `Y` is finite, and not the aim. Theory is stated for any `Y` first, and an output of the language is a vector of integrals, such as bins, a loss or its gradient.

## Now

**An output is a vector of integrals, known by a distribution.** An event `e` gives a finite measure `m(e)` on `Y`, and an integrand `f : Y → ℚᵈ` gives the vector `x(e) = ∫ f dm(e) = Σ w·f(y)`. What is wanted is `I = n · E_P[x]`. A finite sample does not give `I` but a distribution on `ℚᵈ`, and *which* one is part of the analysis: an **approximation** is a kernel from bags of vectors to distributions on `ℚᵈ`.

| Approximation | What a run keeps | Distribution |
|---|---|---|
| point | `Σx` | the Dirac measure at `Σx` |
| Gaussian | `n`, `Σx`, `Σ x⊗x` | the multivariate Gaussian with that mean and covariance; from `n` also for a fixed number of events |
| any | what it needs, at most every `x(e)` | any, such as the bootstrap |

A histogram has the indicators of its bins as `f`, a loss and its gradient `f = (ℓ, ∇ℓ)`, and systematics a sum of spaces over the points, which share events and so are correlated. Today a histogram keeps the diagonal of `Σ x⊗x`, which determines the Gaussian only if no event fills two bins.

*Built:* approximations, declarations of integrals in blocks with a family for each ([`Language.md`](Language.md), “Integrals and their covariances”), and single-point declaration kernels on trial (`HEP.MLIR.Trial.Declared`, tested in `make trial` against `run` of `HEP.Stats.Blocks`). `compile` does not use them yet.

*Left:*

1. *One way to write an output.* `Written` goes, with its arbitrary `end`: every `end` we have is linear or a square, so a declaration says the same. What is neither, as a function of one event, is a fold before the value is kept. Leaves then keep values only, and cutflow rows can be declared too.
2. *The kernels* in `compile` take a declaration and support a few families: the point, and the Gaussian of a block of any size (single-point blocks are built and tested in `HEP.MLIR.Trial.Declared`). `compile` runs the problems of a declaration (`HEP.Backend.Declared`) with its own checks, and refuses other families. A block across points needs `x(e)` at all of them at once, and today each point is a traversal of its own.
3. *The likelihood.* A model of the data given the yields is averaged over the distribution of the yields (`averaged`). For the point approximation this is today's `L̂`; for others it includes the size of the simulated sample. A Gaussian gives weight to negative yields, for which there is no Poisson law: **open**, whether to truncate it or to use a family on positive numbers.
4. *The Gaussian itself.* On the `ℝᵈ` of `qbs`, the Gaussian of a run is proved to have mass 1, mean `Σ x` and covariance `Σ x⊗x` (`HEP.QBS.Instance.Gaussian`). It is the law of `A Z + Σ x`, where `Z` is standard normal in one dimension per event and the columns of `A` are the `x(e)`. Left: that this law depends only on `Σ x` and `Σ x⊗x`, which needs the rotation invariance of `N(0, I)`, not in `qbs`; and general spaces (below), so that `Approximation` can use it. Until then the family of `moments` is a parameter.
5. *Proofs:* that the default declaration gives the bins of the specification, which is only tested; and that an integral in two blocks is refused, or never declared by mistake.

**Open:** what makes an approximation a good one. Calibration (its regions cover `I` at the stated rate) or convergence as the sample grows would be hypotheses, or theorems for some families.

**A complete dictionary of kernel operations.** The class to compile: per event, any program built from scalar operations and folds over finite lists, nested or not; across events, any output whose statistics are a fixed-size array of numbers with a monoid on each cell, or a bag of rows (`append`). The goal is a theorem: `compile` refuses an analysis of this class only for static faults, such as bad names or empty axes. Today most operations of `ΣHEP` are whole algorithms (`histAccum`, `eventAccum`, `cutAccum`, `foldOver`, `eachObj`), so each new output needs a new operation, printer and proof. Instead, histograms, cutflows, folds and `each` become derived programs over:

| Group | Operations |
|---|---|
| Scalars | arithmetic, division, min and max, comparison, logic, select, casts, floor, `sqrt exp log sin cos atan2` |
| Input | read a column, or an offset, at an index |
| Control | a loop over a range of indices that carries a state, and a conditional; both nest, and their bodies are terms |
| Accumulation | read a cell, combine into a cell with its monoid (`+`, `max`), reset |
| Tensors | `linalg` maps and contractions, with the gradients of `agda-mlir` |
| Append | add a row to an output that grows |

**Long-term upstreaming to `agda-mlir`.** Almost none of this dictionary is HEP-specific: scalars, structured control (`scf.for`, `scf.if`), indexed buffer reads/accumulations (`memref`), tensors (`linalg`), and append are general MLIR primitives. As the dictionary settles, push these operations, their reference semantics, and their printers upstream into `agda-mlir` so that `agda-hep` carries very few—ideally zero—bespoke MLIR operations of its own, and inherits `agda-mlir`'s scalar models, CSE, and AD directly.

The stages, each ending with `rt-test` agreeing with the specification:

1. *Loops and cells.* General loops, whose meaning in `HEP.MLIR.Model` is a fold of the meaning of their body, and cell accumulation. An event is traversed once for each point.
   - Every collection has a maximum ([`Language.md`](Language.md)), so the number of values an analysis keeps for one event has a bound that the syntax gives: 1 at a leaf, the sum over `∥`, the product with `m` for a loop (bags graded by their size).
   - `Σ x⊗x` is quadratic within an event, so an event's values cannot be added to it each on its own. *On trial:* `HEP.MLIR.Trial` (`make trial`, 141 checks) uses three ways (`HEP.Backend.Accumulation.Way`): `direct` (at most one value per event), `carried` (one cell / dense `inOne` vectors carried in loop state and squared at event end), and `paired` (`x⊗x = Σ_{p,q} w_p w_q · f(y_p)⊗f(y_q)` over a per-event list of values, with no scratch, no clearing, and no event-end work). The earlier `scanned` and `slotted` scratch paths were timed against `paired` (on trial histograms and on 20- and 100-bin full covariance blocks) and removed for simplicity: `paired` wins on 20-bin histograms and on all sparse full blocks, while `carried` wins on dense vectors.
   - The accumulations are proved right (`HEP.Semantics.Accumulate`, `HEP.Semantics.Bounded`); that the lowered expressions, folds, scopes, ranges and cells have their values is proved too (`HEP.MLIR.Trial.Scopes`). Single-point declaration kernels (`HEP.MLIR.Trial.Declared`) are built and tested against `run` of `HEP.Stats.Blocks`. That the rest of the lowered terms are these accumulations is stated (`HEP.MLIR.Trial.Statement`) and being proved.
   - *Left, in this order:*
     1. Prove `HEP.MLIR.Trial.Statement.Correct` (in progress on `dev/prove-trial`), replacing the placeholder `Checked` with a check that one name has one output, on one type of values, and that no axis is empty; then prove `HEP.MLIR.Trial.Declared` as well.
     2. Rebuild `compile` on this lowering, and delete the old monolithic `ΣHEP` operations and `Written`.
2. *Nested loops and functions.* Two objects in scope, which changes the core too, and the scalar functions for masses and angles. These do not exist over `ℚ`, so the meaning is over an abstract ordered field that has them, as in `agda-mlir`. **Open:** what division by zero and square roots of negative numbers mean. And NaN: `a > b` is `¬ (b ≥ a)`, so today it passes a cut.
3. *Tensors and `append`.* Networks in an output, for learned ratios (item 3 below). `append` may run twice, to count rows and then to write them; in the layout of the input, one analysis can read what another wrote.

Outside the class: unbounded iteration within an event, such as clustering jets, which is a named external function whose meaning is a hypothesis; what is not a sum over independent events, such as mixing events or removing duplicates; and what is done after a run, such as fits, quantiles and the steps of a training.

## Next

**1. Points as an input of a run.** Parameters have names, and the meaning and the evaluators work at any point, but `compile` only shifts one parameter at a time.

- `compile` takes a list of points. The default stays nominal and each shift alone. `check` refuses a point given twice; a setting that no expression handles, if the analysis mentions the parameter; and a shift that hides another at a point that is run, as `varied jes up (varied jer up pt smeared) scaled` does where both are shifted. For the last, the side chosen must mention every other shifted parameter that the side not chosen mentions.
- The same list gives the points of the likelihood (`HEP.Stats.Fit`), in place of the glue written by hand in `HEP.Examples.Counting`. That a shift describes nature stays a hypothesis.

**2. General spaces.** `HEP.Stats.Measures` takes spaces to be plain sets, which the `qbs` instance makes discrete. So `Approximation` cannot use the Gaussian of a run that we have on the `ℝᵈ` of `qbs`, and there are no priors or constraints with a density on real parameters, no continuous observables, and no statement that a likelihood is measurable in `θ`.

- `Measures` gets spaces and morphisms, with products and function spaces. Today's sets are the discrete case. `qbs` is cartesian closed (`QBS.Exponential`), and we do not use it yet.
- The goal is the likelihood as a morphism `Θ × D → W`, and so `D → W^Θ`: random data give a random function of `θ`. Inference that is a morphism `W^Θ → Answer` then has a sampling distribution, which coverage and p-values need. For Poisson data `qbs` has the first (`LK` in `QBS.Inference.PoissonLikelihood`).
- This gives neither the existence of a density nor continuity in `θ`. Integrating over a nuisance parameter is a morphism; a supremum over a continuous one need not be, so profiling needs an argument of its own, such as continuity.

**3. Learned densities.** The likelihood of unbinned data from a learned ratio: losses as folds, then their gradients, as outputs of a run. The error of the learned function is a named hypothesis.

**4. Convergence.** A run of any analysis converges as the sample grows, and then so does the likelihood at each simulated `θ`, given that the estimated density converges at the observed data. For bins that follows from the first part; a learned or smoothed density has an error of its own. `qbs` has the weak law with a rate and the variance of a Poisson sum. `HEP.Stats.Measures` needs an order on its numbers, and second moments.

**5. A first real analysis**, such as the mass peak of `Z → μμ`, from files to a fitted signal strength, unbinned as well as binned. It needs:

- a manifest from `compile` and one runner that reads it, with input from Parquet, Arrow or ROOT through existing Python libraries;
- under- and overflow, and bins of any width;
- masses, angles and pairs of objects (stage 2 above);
- an export to `pyhf`, which does the binned fit.

## Later

- **HistFactory-like likelihoods:** channels that share parameters, modifiers as values, Gaussian constraints (after general spaces), the standard interpolations.
- **Finite simulation:** a bound on the error of an approximation, and yields estimated as zero or negative.
- **Typed results:** counts, rates and estimates, and maps between them such as merging bins.
- **Batched kernels**, several events per iteration. We had them and removed them, as they duplicated most operations. With 8 events, on an M2 Pro, they were 14–26% faster on four analyses that read only event columns, and took 50–60% more time on the two heaviest jet analyses. If they come back, better as a pass that vectorises the finished kernel than as operations of their own.
- **Collections:** a selection inside an arrow, so that an existing analysis runs on good jets. Integer and category columns.
- **Data and simulation** told apart: a run on data must leave out scale factors and variations. Rows that belong to one event, such as NLO counter-events, must be grouped or refused.
- **Testing:** random analyses against the specification, and a benchmark.

## Weak points and cleaning up

- Rewrites (`HEP.Transform`) are not proved to keep cutflows, and `compile` does not apply them.
- Not used by the pipeline: `Category.Selective`, `Category.Effect` with `Semantics.Bridge`, `ScaleFactor`, the dense histograms of `Category.Fold`, `Physics`, `Reals`, `Jet`, `QBS.Adapter`, and the toy `Stats.Model` with its lowering. Connect them or remove them.
- Kernels redo the binning when a shift changes only a weight. MLIR text is tested with LLVM 23 only.

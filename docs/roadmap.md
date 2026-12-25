# Roadmap

The only plan. What is built is in [`Model.md`](Model.md), §8, and [`Language.md`](Language.md).

**Histograms are a special case**, the one where `Y` is finite, and not the aim. Theory is stated for any `Y` first, and an output of the language is any fold of an event's records, such as a loss or its gradient.

## Now

**One definition of an output.** An analysis turns an event `e` into a finite bag of weighted values, `m(e) ∈ Bag(ℚ × Y)`. An *output* is a commutative monoid `N` and a function `φ : Bag(ℚ × Y) → N`. A *run* is the monoid homomorphism `Bag(Event) → N` with `e ↦ φ(m(e))`. So an output is an integrand, and a run estimates its integral: `E[run] = n · E_P[φ ∘ m]`. The run is a homomorphism over events; `φ` need not be one within an event, as `Σy²` shows. Histograms (`Bins → ℚ³`), losses (`Θ → ℚ`), their gradients (`Θ → ℚᵈ`) and keeping everything (`Bag(Bag(ℚ × Y))`) are instances.

The meaning and the language are built ([`Language.md`](Language.md), “The meaning”). `compile` refuses written outputs.

**A complete dictionary of kernel operations.** The class to compile: per event, any program built from scalar operations and folds over finite lists, nested or not; across events, any output whose `N` is a fixed-size array of numbers with a monoid on each cell, or a bag of rows (`append`). The goal is a theorem: `compile` refuses an analysis of this class only for static faults, such as bad names or empty axes. Today most operations of `ΣHEP` are whole algorithms (`histAccum`, `eventAccum`, `cutAccum`, `foldOver`, `eachObj`), so each new output needs a new operation, printer and proof. Instead, histograms, cutflows, folds and `each` become derived programs over:

| Group | Operations |
|---|---|
| Scalars | arithmetic, division, min and max, comparison, logic, select, casts, floor, `sqrt exp log sin cos atan2` |
| Input | read a column, or an offset, at an index |
| Control | a loop over a range of indices that carries a state, and a conditional; both nest, and their bodies are terms |
| Accumulation | read a cell, combine into a cell with its monoid (`+`, `max`), reset |
| Tensors | `linalg` maps and contractions, with the gradients of `agda-mlir` |
| Append | add a row to an output that grows |

The stages, each ending with `rt-test` agreeing with the specification:

1. *Loops and cells.* General loops, whose meaning in `HEP.MLIR.Model` is a fold of the meaning of their body, and cell accumulation. An event is traversed once for each point.
   - *A maximum for each collection*, required, given by the user: of an event with more than `m` objects, the first `m` in the order of the input are its objects. That is part of the meaning, not only of the kernel. The number of values an analysis keeps for one event then has a bound that the syntax gives: 1 at a leaf, the sum over `∥`, the product with `m` for a loop (bags graded by their size).
   - So how each output is accumulated is chosen when the kernel is generated. With at most one value for each event, `end` of it goes to the output. With one cell, as for a loss or a cutflow row, the sums are carried as numbers. Otherwise they are kept in a scratch, each site has a slot for the cell of every value it may keep, and when the event ends the cells in the slots (all cells, if there are at most four) are visited: `end` of the sums is added to the output and the sums are reset. `end` sends 0 to 0, so a cell visited twice does no harm.
   - *On trial:* `HEP.MLIR.Trial` lowers any analysis this way, written outputs with their inputs `Θ` too, with one bound for all collections as a module parameter; `make trial` tests it. The accumulations are proved right (`HEP.Semantics.Accumulate`, `HEP.Semantics.Bounded`); that the lowered terms are these accumulations is stated (`HEP.MLIR.Trial.Statement`) and not proved.
   - *Left, in this order:*
     1. The maximum is declared with the collection in the schema, `"jets" ∶* JetFields atMost 20`, and is required. A collection is then a list of at most that many objects, and the input is cut once, where rows are read, so `meaning` has no new clause. An arrow or a renaming may pass a collection on at the same bound or a larger one. Kernels loop to the bound and count, for each collection, the events that were cut, so that a runner can report them.
     2. The proof of `Trial.Statement`, for the bounds of the schema. Its hypothesis `Checked` is a placeholder: it has to become a check that one name has one written output, on one type of values, and that no axis is empty.
     3. `compile` is rebuilt on this lowering, the old operations go, and it accepts written outputs.
     4. The speed of the slots. On an M2 Pro, `good` and `moved` take 19–24% longer than with the old kernels and `jets` 6–10%, probably in visiting the slots; most others are faster. This was accepted for having one general scheme.
2. *Nested loops and functions.* Two objects in scope, which changes the core too, and the scalar functions for masses and angles. These do not exist over `ℚ`, so the meaning is over an abstract ordered field that has them, as in `agda-mlir`. **Open:** what division by zero and square roots of negative numbers mean. And NaN: `a > b` is `¬ (b ≥ a)`, so today it passes a cut.
3. *Tensors and `append`.* Networks in an output, for learned ratios (item 3 below). `append` may run twice, to count rows and then to write them; in the layout of the input, one analysis can read what another wrote.

Outside the class: unbounded iteration within an event, such as clustering jets, which is a named external function whose meaning is a hypothesis; what is not a sum over independent events, such as mixing events or removing duplicates; and what is done after a run, such as fits, quantiles and the steps of a training.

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
- masses, angles and pairs of objects (stage 2 above);
- an export to `pyhf`, which does the binned fit.

## Later

- **HistFactory-like likelihoods:** channels that share parameters, modifiers as values, Gaussian constraints (after general spaces), the standard interpolations.
- **Finite simulation** as a term of the likelihood, with a bound on the error of its approximation, and yields estimated as zero or negative.
- **Typed results:** counts, rates and estimates, and maps between them such as merging bins. Bins that share events need covariances.
- **Batched kernels**, several events per iteration. We had them and removed them, as they duplicated most operations. With 8 events, on an M2 Pro, they were 14–26% faster on four analyses that read only event columns, and took 50–60% more time on the two heaviest jet analyses. If they come back, better as a pass that vectorises the finished kernel than as operations of their own.
- **Collections:** a selection inside an arrow, so that an existing analysis runs on good jets. Integer and category columns.
- **Data and simulation** told apart: a run on data must leave out scale factors and variations. Rows that belong to one event, such as NLO counter-events, must be grouped or refused.
- **Testing:** random analyses against the specification, and a benchmark.

## Weak points and cleaning up

- Rewrites (`HEP.Transform`) are not proved to keep cutflows, and `compile` does not apply them.
- Not used by the pipeline: `Category.Selective`, `Category.Effect` with `Semantics.Bridge`, `ScaleFactor`, the dense histograms of `Category.Fold`, `Physics`, `Reals`, `Jet`, `QBS.Adapter`, and the toy `Stats.Model` with its lowering. Connect them or remove them.
- Kernels redo the binning when a shift changes only a weight. MLIR text is tested with LLVM 23 only.

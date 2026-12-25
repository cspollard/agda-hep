# Semantics and equational theory

What each construct means, which laws hold, and where they are proved. The design is in [`Categories.md`](Categories.md). The specification is [`HEP.Semantics.Specification`](../src/HEP/Semantics/Specification.agda).

## One meaning

`meaning u a` ([`HEP.Semantics.Meaning`](../src/HEP/Semantics/Meaning.agda)) is the bag of records of one event at the point `u` of parameter space. A record is a fill (channel path, histogram name, axis, value, weight) or a tick of a cutflow row (path, name, passed or not, weight). It is a natural transformation out of the free presheaf of commutative monoids on the leaves, so it commutes with every step (`transport`). Every output is an image of it:

| Output | Definition | Name |
|---|---|---|
| Fills of an event, of a stream | the fill records, nominal and then each shift the analysis mentions, alone | `eventFills`, `streamFills` |
| A histogram bin | reduce each event's bag to the bin, square the event's total for `Σw²`, add over events | `binContent` |
| The cutflow | the rows the analysis declares (`cutSites`, in order), each counting the ticks with its key | `streamCutflow` |

The rows are read off the syntax, so the cutflow of no events is the declared rows, all zero.

The evaluators, the core and the kernels are algorithms for the specification:

| Claim | Status | Name |
|---|---|---|
| `HEP.Backend.Eval` gives the specification's fills, in the same order | proved | `embeds-event`, `embeds-stream` |
| `HEP.Backend.Cutflow` gives its cutflow, if row keys are distinct (`compile` checks) | proved | `cutflow-event`, `cutflow-stream` |
| The core emits the records of `meaning`, if keys are distinct | proved | `core-meaning` |
| The core's bins and cutflow cells agree | proved | `binState-content`, `cutState-content` |
| Kernel buffers hold them, for an analysis that compiles, in a model of the MLIR operations | proved | `kernel-bin-spec`, `kernel-cut-spec` |
| The printed MLIR and the compiled code give the same | **tested** | `make rt-test` |

These are in `HEP.Semantics.Meaning.{Eval,Cutflow,Core}` and `HEP.MLIR.KernelSpec`. `meaning` is opaque: reason by its equations (`meaning-keep`, `meaning-arr`, …).

**Which functions on analyses are interpretations.** A function is an interpretation (`interpret`), and so respects `≈ᵗ`, when `empty` goes to a unit, `∥` to a commutative operation and each generator to a homomorphism. `meaning`, and `cutSites`, `fills` and `paths` ([`HEP.DSL.PathFold`](../src/HEP/DSL/PathFold.agda)), are defined that way. The rest are not:

| Function | Why not |
|---|---|
| `selects`, `variations`, `slots` | a generator that reads or applies something gives a value even on `empty` |
| `leaves`, `loops`, `showAnalysis` | they see how the text is arranged |
| `elaborate` | numbers cutflow rows by position |
| `fuseCuts`, `share`, `deadBranchElim` | look at the syntax under a generator |
| the two evaluators | kept as algorithms, proved to be images of `meaning` |

## Constructs

An `Analysis` is a term of the free presheaf; the names below are notation for its leaves and generators ([`HEP.DSL.Generators`](../src/HEP/DSL/Generators.agda), [`HEP.DSL.Analysis`](../src/HEP/DSL/Analysis.agda)).

| Construct | Meaning |
|---|---|
| `empty` | no records |
| `a ∥ b` | the records of `a` and of `b`, on the same event |
| `channel s a` | `a`, with `s` appended to the channel path |
| `guard p a` | `a` if `p` holds, otherwise nothing |
| `when p a`, `branch p a b` | the same with a cutflow row; `branch` runs `b` if `p` fails |
| `withSF k w a` | `a`, with the weight multiplied by `w`, in the slot named `k` |
| `hist1D n x e` | one fill of `e` on axis `x` |
| `tally n c` | one tick of row `n`, passed if `c` holds |
| `each c es a` | evaluate `es` on the event, then `a` for each object of `c`, reading the object, those values and the event's scalars |
| `bind es a` | compute `es` once and run `a` with those columns in front |
| `along f a` | run `a` on the row that the arrow `f` computes |
| `varied p s x y` (an expression) | `y` at a point where the parameter `p` is at the setting `s ≠ 0`, `x` otherwise; anywhere, including inside a `fold`. `varied± p x u d` is the up/down pair |

A parameter is its name ([`HEP.DSL.Param`](../src/HEP/DSL/Param.agda)): equal names are the same parameter. A point ([`HEP.DSL.Point`](../src/HEP/DSL/Point.agda)) gives integer settings to finitely many parameters, what it does not list is at 0, and nominal is the empty point. An up/down pair is two settings, `±1`, of one parameter. A scale-factor slot has a name of its own, and is not a parameter.

## Laws

`a ≋ b` ([`HEP.Semantics`](../src/HEP/Semantics.agda)) means that in every context the two fill lists are permutations of each other. So every sum over fills agrees, in every histogram and variation (`≋-observe`), and so does `Σy²` per event (`≋-bin`). Every constructor respects `≋`, so a law applies anywhere inside an analysis.

**`≋` does not preserve cutflows** (their equality is `≋ᶠ`, [`HEP.Semantics.Cutflow`](../src/HEP/Semantics/Cutflow.agda)), or the order of histogram slots in a `Plan`.

| Group | Laws ([`HEP.Semantics.Laws`](../src/HEP/Semantics/Laws.agda)) |
|---|---|
| Commutative monoid | `∥-assoc`, `∥-identityˡ`, `∥-identityʳ`, `∥-comm` |
| Cuts | `when-∥`, `when-when`, `when-empty`, `when-true`, `when-false`, `branch-when` |
| Channels | `channel-∥`, `channel-empty`, `channel-when`, `channel-withSF` |
| Scale factors | `withSF-∥`, `withSF-when`, `withSF-comm` |
| Bindings and loops | `bind-empty`, `bind-∥`, `each-bind`, `each-empty`, `each-∥` |
| Variations | `when-varied-same`, `withSF-varied-same`, `evalExpr-nominal` |

The laws of steps (`via`) are tabled in [`Categories.md`](Categories.md#laws). `a ≈ᵗ b` is equality by the laws every meaning has (`∥` is a commutative monoid, every generator keeps `empty` and `∥`); it gives the same outputs up to the order of cutflow rows ([`HEP.Semantics.Meaning.Equal`](../src/HEP/Semantics/Meaning/Equal.agda)). The variations mentioned are not preserved (`guard c empty` is `empty`), so the points to run are a parameter.

**Rewrites** ([`HEP.Transform.Rewrite`](../src/HEP/Transform/Rewrite.agda)) return a result, a proof of `≋` and a trace: `fuseCuts`, `share`, and `optimise` (both). Expressions are compared syntactically. `deadBranchElim` (`HEP.Transform.Optimize`) has its own exact proof.

## Histogram bins

A bin holds `(Σy, Σy², Σwx)`, with `y` the total weight **one event** puts in it, and one input row is one event. That is `binContent`, and on the core's emissions `binState` ([`HEP.Core.Program`](../src/HEP/Core/Program.agda)). Squaring per fill (`histState`) is wrong when an event fills a bin twice. Kernels compute `binState` (`kernel-bin`), with a per-event scratch for the histograms `needScratch` lists.

| Proved | Where |
|---|---|
| Per-fill and per-event sums agree where no event fills a bin twice (`binState-checked`); the static check for that is sound and conservative | `HEP.Semantics.PerEvent`, `HEP.Backend.FillsOnce` |
| `binState` adds over chunks, ignores event order, and scales by `(v, v², v)` with the event weights | `HEP.Semantics.PerEvent` |
| Covariances `Σ y_b y_b′` between bins: where the check passes they vanish (`checked-uncorrelated`), so the `Σy²` per bin are enough to merge bins (`uncorrelated-merged`) | `HEP.Semantics.Counters` |

No output keeps covariances and no operation merges bins yet. That `Σ y y′` estimates the covariance of the counts is argued, not proved ([`Model.md`](Model.md)).

## Cutflows

A row is a channel path and a name, carried by `tally`. Renaming and arrows keep the name, and `compile` refuses a repeat (`repeatedRow`). The rows of `HEP.Backend.Cutflow` are `cutSites`, read off the syntax (`cutflow-sites`), so chunks merge entry by entry and a kernel can use a row's position.

## Collections as values

A `Coll Γ gs` ([`HEP.DSL.Collection`](../src/HEP/DSL/Collection.agda)) is the objects of a source collection that pass one cut, each with computed fields: `select`, `from` (the source itself), `refine`. It is a pure map, with no weights and no records; `elems` is its value on a row. Folds and loops over it are **derived forms**, with no new generator, so the core and kernels are unchanged: `foldᶜ`, `countIn`, `sumIn`, `leadingIn`, `forEachIn`, `countObjects` (one cutflow row counting objects) and `weighAll`. A fold's step is guarded, not its items set to zero, which would be wrong for `count` and `leading`.

The laws are in [`HEP.Semantics.Collection`](../src/HEP/Semantics/Collection.agda): `select-id`, `select-fuse`, `foldᶜ-eval`, `forEachIn-meaning`, `elems-rename`, `weighAll-factor`.

**`weighAll` over a selection leaves out the objects that failed**, so an inefficiency factor needs the product over the source: `weighAll s (from "jets") (ite keep sf ineff)`. Its slot counts once per application, not once per object.

**Tested, not proved:** that `countObjects` counts as said, and that compiled kernels of these forms agree with the specification of the expanded syntax ([`CollectionTests`](../test/CollectionTests.agda), `rt-test`).

## Variations

The meaning, the specification and the evaluators are defined at any point. By default an event is evaluated nominally and at one point for each shift the analysis mentions (`HEP.DSL.Variations.defaultPoints`): no point that shifts two parameters is run unless the list of points is given to `evalUnder` or `eventFillsUnder`, and kernels run the default ones only. An analysis reads an event only through its generators and leaves, so what a point can change is read off the syntax (`selects`, `observes`, `mentions` in [`HEP.DSL.Dependence`](../src/HEP/DSL/Dependence.agda)):

| Theorem of `meaning` (`HEP.Semantics.Meaning.Nominal`) | If | Then |
|---|---|---|
| `meaning-agree` | `π` and `π′` agree on every parameter in `variations a` | the same at `π` and `π′` |
| `meaning-unmentioned` | `mentions π a` is false | nominal |
| `meaning-unselected` | `selects π a` is false | nominal up to the values observed |
| `meaning-unlisted` | no shift in `variations a` is active at `π` | nominal: no shift is missed |

Bins and rows follow (`binContent-unreached`, `rowContent-unselected`, `binContent-unlisted`, `rowContent-unlisted`). For the evaluators, `HEP.Semantics.Dependence` has `eval-unmentioned`, `unreached-is-nominal` (per histogram, with `reaches`) and `cutflow-unselected`. The tests are sufficient, not necessary. Kernels use `reaches` to skip work ([`backends.md`](backends.md)).

**A shift can hide another** at a point that shifts both: in `varied jes up (varied jer up pt smeared) scaled`, `jer` has no effect where `jes` is shifted. Nothing refuses this yet ([`Parameters.md`](Parameters.md), stage 3).

## The core

`HEP.Core.Elaborate` turns an `Analysis` into guarded, weighted emissions into reducers, from which kernels are lowered. [`HEP.Semantics.Core`](../src/HEP/Semantics/Core.agda) also proves `core-fills`, `core-rows`, `stream-++`, `stream-↭` and `≋-core`. Evaluation is event by event, so splitting the input splits the output (`evalStream-++`).

## Numbers and open points

- Proofs are over exact `ℚ`. Kernels use `f64` without fast-math, so equivalent analyses agree only up to rounding, and a value near a cut or bin edge may fall on the other side.
- Every predicate is a decidable `bool`, so the `agda-reals` internal logic is not used. It would matter for cuts on constructive reals.
- Not proved: that `share` and `fuseCuts` keep the set of variations, the static report, or freedom from nested scale factors. The laws are sound, with no completeness claim.

# What an analysis is, categorically

For an introduction, read [`Introduction.lagda.md`](Introduction.lagda.md) first. This is the full design the project is building towards. Rewritten 2026-12-22. [`Semantics.md`](Semantics.md) describes the code as it is now, which differs (§6). §7 says what is proved and where, and §8 what must be settled before code is written.

The first version of this document said that an analysis is a Kleisli arrow of weighted bags followed by an observation. That was wrong in three ways: it forgot which event a fill came from, so `Σw²` was wrong; it had no way for the weights of several objects to multiply into one event; and it lost the weights of whatever failed a cut.

## 1. The answer

There are three kinds of thing, and one way for each to meet the next:

```
Γ ──step──▶ Δ   ══fold══▶   R ──function──▶ B
  one event        a sample       results
```

- A **step** `Γ → P Δ` works on one event. It selects, reconstructs and reweights. Steps compose.
- A **fold** consumes many independent things of one kind and gives a result. Folds do not compose end to end. They run side by side, and they nest.
- A **function** on results computes efficiencies, ratios and limits after the run.

A fold after a step is a fold (`via`), and a function after a fold is a fold (`map`). An analysis pass is a fold over events, built this way. A pass whose result feeds a second pass is ordinary function application between two folds. It is outside any single fold.

**What varies.** The structure has four parameters, and a use of it is a choice of them. Nothing in §2 may assume more than the table says.

| Parameter | Must be | Examples |
|---|---|---|
| the effect `N` of a step (§2.2) | a monad, with a way to read it into results (§2.5); commutative for laws 3 and 6 | none (data); weights and variations (simulation) |
| the collection (§2.3) | traversable, and able to drop elements | `List` |
| the sample `T` (§2.4) | a functor | `List` within an event, bags across events |
| what an event contributes, and what is kept of it (§2.5) | a function into a commutative monoid | yields, variances, covariances, replicas |

**Scope.** This describes passes over events. Fits, background estimates and iterated calibrations are functions on results, or several passes.

## 2. The structure

### 2.1 Values: the category `𝔼`

Objects are types of event data. Arrows are total functions that can be written as syntax. `𝔼` needs products (records), coproducts (`Bool`, options), lists, and an abstract number object: `ℚ` in the specification, `f64` in kernels.

Lists are ordinary objects of `𝔼`. "The good jets" is a value of type `List Jet`, not an effect.

### 2.2 Steps: the Kleisli category of `P`

```
P X = N (1 + X)
```

`1 + X` is a failure or a value. `N` is any monad, and holds every effect other than failure. Because `N` is outside, a failed event keeps its effects, such as the weight it had. `P` is then a monad, and steps form its Kleisli category `Kl(P)`.

| Use | `N X` | `P X` |
|---|---|---|
| Data | `X` | `1 + X` |
| Weights only | `K × X` | `K × (1 + X)` |
| Simulation | `V → K × X` | `V → K × (1 + X)` |

`V` is the set of variations, with the nominal as a chosen point, and `K` is a monoid of weights: `ℚ` under multiplication. The last row is `PhysObj` from `haskell-atlas`, `MaybeT (WriterT SF Vars)`. The identity functor alone gives steps that cannot cut, so data needs `N = Id`, not `P = Id`.

**What each primitive asks of `N`:** composition, `via`, `where` and `select` ask only that it is a monad; `weigh` needs weights; `varied` needs variations. Fusing and reordering also need `N` to be commutative. Weights and variations are, if `K` is.

**Changing the effect.** A monad map `N → N′` carries steps, their composition and `select` from one effect to the other. Two matter:

- `Data → Simulation` (weight 1, no variation): a selection written for data runs on simulation unchanged.
- `Simulation → Data` (take the nominal, drop the weights): an analysis written for simulation runs on data, and `weigh` does nothing there.

So data is not a special case inside an analysis, and one selection serves both.

`P` gives **at most one** result. Multiplicity lives in lists (§2.3), never in the monad.

`P` need **not** be commutative when `N` is. For data it is. With weights it is not: "weigh, then fail" keeps the weight and "fail, then weigh" does not. Once the effects of failures are forgotten, independent steps commute. So cuts may be reordered for histograms, but not for anything that reads failures, such as a cutflow.

### 2.3 Collections: two ways out of a list

A list of objects can act on an event in two ways, and an analyst must say which.

**Jointly.** `select` lifts a step on one object to a step on the collection:

```
select : (X → P Y) → (List X → P (List Y))
select k = map catMaybes ∘ traverse k        traversing in N, not in P
```

Read as an arrow `X → N (1 + Y)`, `k` never fails, so an object that fails is dropped and the event survives. (This is `wither`, and any collection that has it will do.) The weights of all the objects multiply into the event, **including those that failed**: b-tagging needs the weights of untagged jets. An event-level cut on the result, such as "at least two", is a separate step.

Traversing in `P` is not a substitute. There a failing object fails the event, and two passes do not fuse into one.

**A selection as a value.** Without weights, `select k` needs no effect but failure, so it is a **pure map** `List X → List Y` of `𝔼`: keep by one cut, then compute fields. This is `Coll` (`HEP.DSL.Collection`). It is not a new primitive: folds and loops over it are derived from `fold`, `each`, `where` and `let`, by laws 6 and 7 without weights (`select-fuse`, `forEachIn-meaning`, `foldᶜ-eval` in `HEP.Semantics.Collection`). The weights of the objects are fields, and multiplying them into the event is a step written apart (`weighAll`), which takes its product over the value and so not over the objects that failed.

**Apart.** Each object contributes on its own, carrying the event's weight. This is `each`, and it belongs to folds: from a contribution `f : X → Y` it makes `List X → Y` by adding over the list, before the effect is read (§2.5). It is used only at the end, to fill once per object.

At a single variation this is the same as `split : P (List X) → List (P X)` followed by adding, and `split` is `collapsePO`. For a general `N` there is no `split`: the length of the list may depend on the effect, as it does on the variation.

The two interact in one way that matters. Selecting and then looping gives the same entries as looping and then cutting **when the selection applies no weights**. With weights they differ: after `select`, every object carries the product of all the objects' weights. That is right when the weights describe the event.

### 2.4 Folds: functions out of a sample

Write `T X` for a sample: a list when order matters, a bag when it does not. A fold is a monoid of states `R` with a way in and a way out:

```
Fold X B  =  R,  X → R,  R → B        run : T X → B
```

Identify folds related by a homomorphism of states that respects both ends. What is left is exactly the function `T X → B`. Three facts follow.

- **It is a profunctor, not a category.** `T X → B` and `T B → C` do not compose, because `T` is a monad and not a comonad. Steps act on the input side, functions on the output side, and folds over the same input combine in parallel (applicative).
- **Folds nest, and levels add.** From `f : T X → Y` and `g : T Y → Z` comes `g ∘ T f : T (T X) → Z`. Each `T` is a level of sampling: objects in an event, events in a sample.
- **Levels are not to be flattened.** `join : T (T X) → T X` erases the boundary between events. It is harmless when the inner fold is a homomorphism into the outer state.

The same `Fold` serves at both levels:

| | Sample | Order | Use |
|---|---|---|---|
| Within an event | a `List` of objects | may matter (`leading`) | running it gives an arrow of `𝔼`: `HT`, a count, a value to cut on |
| Across events | a bag of events | must not matter | the analysis; `hadd`, chunks and threads |

Folds over events take `P Γ`, not `Γ`, so that they can see failures. `via k` precomposes with the extension of `k` to `P Γ → P Δ`.

### 2.5 Ending an event

An **event** is the unit of statistical independence. If weighted entries are correlated, such as the counter-events of an NLO generator, together they are one event.

A fold over events has two stages, with the event boundary between them:

```
P Γ ──contribute──▶ Y ──end──▶ R        then add in R over events
```

- `Y` is a commutative monoid. `contribute` adds up everything one event does, over all its objects. For histograms, `y_b` is the total weight the event puts in bin `b`.
- To contribute, the effect must be **read**: `N Y → Y′`. For data this is the identity. For simulation it scales `y` by the weight, at each variation. An effect with no reading can be used in steps but not observed. A failed event contributes nothing, unless the output asks for failures.
- `end` is **any function** into a commutative monoid `R`. It runs once per event and says what is kept.

That is all the structure asks, so what is kept is the analyst's choice:

| Kept | `end y` |
|---|---|
| yields | `y` |
| variance of each bin | `(y, y²)` |
| covariances of chosen bins or histograms | `(y, y ⊗ y)`, or some blocks of it |
| covariances between variations | the same, with `y` indexed by variation too |
| bootstrap replicas | `y ⊗ p`, with `p` random weights fixed by the event's identity |
| features for training | the one-element bag of `y` |

An output also needs to know **where it is**: the channel path of a histogram, and the key of a cutflow row. These are passed down to the leaves and are not part of the event.

The fourth row needs a fold that sees all variations at once. Folds take the whole of `P Γ`, so it can be written, but it is not a fold per variation. `meaning` (§7) is a fold per variation, which is all that today's analyses contain.

**Fills, and why squares are taken per event.** A *fill* is one execution of a `hist` leaf: one weight added to one bin. An event may fill a bin several times. What is Poisson distributed is the number of independent **events**, not of fills. For `S = Σ y` over a Poisson number of independent events with mean `λ`,

```
Var S = λ E[y²]        estimated without bias by Σ y², one term per event
```

- **Counting events**, `y` is 0 or 1, so `Σ y² = N`: the usual `√N`.
- **Counting objects**, `y` is the number in the bin. A Poisson process of `N` events with two jets each in the bin has `2N` entries and estimated variance `4N`. `Σ y²` gives `4N`. Summing squares over fills gives `2N`, which is wrong.

So squares are taken per event. This is a matter of correctness and not a convention. Squaring per fill is a valid optimisation when no two fills of an event share a bin (law 10). Otherwise it is too small for positive weights, and can be wrong in either direction for weights of mixed sign. For a sample generated with a fixed number of events, the Poisson formula is itself an approximation, good when a bin holds a small part of the sample.

**Linear maps of the result.** Merging bins, projecting, adding channels and subtracting are linear in `y`. On yields they act directly. On second moments they act through the covariances:

```
Σ (a·y)(b·y)  =  Σᵢⱼ aᵢ bⱼ Cᵢⱼ        where Cᵢⱼ = Σ yᵢ yⱼ
```

Per-bin variances alone cannot be merged, unless no event contributes to both bins. So the operations a result offers depend on what was kept. Adding independent samples (`hadd`) is always allowed.

**A histogram is a family of counters.** A *counter* is a histogram path and a bin. With `y_b(e)` the total weight event `e` puts in bin `b`, a histogram means

```
N_b  = Σ_e y_b(e)               the counts
C_bb′ = Σ_e y_b(e) · y_b′(e)     their covariances, one term per event
```

The diagonal of `C` is the `Σy²` of the bins. A histogram is **uncorrelated** in an analysis if `C_bb′ = 0` for every sample and any `b ≠ b′`. It is a property of the analysis and not of a filled result: with weights of mixed sign, an entry can cancel in one sample by accident. It holds exactly when no event puts a non-zero total in two bins (`uncorrelated⇔oneBin`). The static check of law 10 implies it (`checked-uncorrelated`).

Then merging bins needs only the diagonal: the variance of the merged bin is the sum of the bins' `Σy²` (`uncorrelated-merged`). So keeping `(Σy, Σy², Σwx)` per bin loses nothing. Otherwise the merged variance is the sum of the whole block of `C` (`merged-bins-cov`).

Zero covariance is not law 10. Two fills of one event in the **same** bin leave `C` diagonal, and squaring per fill is still wrong (too small, for positive weights). The check rules out both, because it allows one fill of a histogram per event.

`C` is **statistical** covariance only. Systematic variations move bins together whatever `C` says. Two histograms filled from the same events are correlated in general, though each may be uncorrelated. `C` estimates the covariances for a Poisson number of events. For a sample of fixed size the counts of different bins are weakly anticorrelated.

**Weights after the run.** A cross section can be applied to the result when `R` has an action with `end (w · y) = w · end y`: `(w, w²)` for the second moments.

### 2.6 Counted steps

A cutflow records something on the way through, so a counted cut is not a step. It is a pair: what it records, and the step. The same holds of anything else recorded on the way, a histogram say.

```
(o , k) ⨾ (p , l)  =  (o ∥ via k p ,  k ⨾ l)
apply (o , k) a    =  o ∥ via k a
```

Such pairs form a category, and `apply` respects composition. Each record is made where it stands, with the weight at that point, so both the pass and the fail columns of a cut come out right. A plain step is one that records nothing.

Applying a counted step to `a ∥ b` records once. Distributing it over `∥` records twice, so that law holds only for plain steps.

In the DSL these are the **pipelines** (`Pipeline`, `HEP.DSL.Step`). The syntax is a chain of generators and records, which composes by concatenation; the pair is what it means. Kept as a chain, a cut in front of several records is written once. For a generator that repeats rows, a loop, the equations above hold up to the order of records.

## 3. The primitives

| Primitive | Meaning | Use | Today |
|---|---|---|---|
| **In `𝔼`** | | | |
| operations, `let` | composition | observables, derived quantities | expressions; `bind` |
| renaming, projection | a column for each column | run an analysis on another schema | `renameᵃ` with `byName`, `byNameWith` (§9.3) |
| `over f` | a fold run on a list | `HT`, counts, `leading` | `fold`, `HEP.DSL.Fold` |
| selections of a list | filter, then compute fields | good jets, defined once | derived: `Coll`, `foldᶜ`, `forEachIn` (`HEP.DSL.Collection`) |
| records, options, pairs | products, coproducts, lists | candidates, overlap removal | missing |
| **Steps, `Kl(P)`** | | | |
| `let`, `arr f` | a pure arrow | calibrate, define, project | `letˢ`, `arrˢ` (§9) |
| `where p` | succeed or fail | a cut, a trigger | `whereˢ` |
| `weigh s w` | a weight, in slot `s` | a scale factor | `weighˢ` |
| `select k` | §2.3, joint | object definitions, with their scale factors | missing as a step; `weighAll` over a `Coll` gives the weights |
| `⨾` | Kleisli composition | chain, name and reuse steps | `⨾`, on `Step`; `⨾ᶜ`, on `Pipeline` |
| **Folds** | | | |
| `hist`, `tally` | a leaf | histograms, cutflow rows | `hist1D`, `tally` |
| `∅`, `∥`, `channel` | parallel folds, keys | many outputs in one pass | as named |
| `each` | add over a list (§2.3) | fill once per object | `each` |
| `via k` | precomposition | apply a step to an analysis | `via`, the action on the free presheaf |
| `map g` | postcomposition | ratios, efficiencies | missing for analyses |
| **Counted** | | | |
| `cut p` | `(tally p , where p)` | a cut with a cutflow row | `cut`, a `Pipeline`, applied by `applyᶜ`; `require` in `do`-notation |

`varied` writes an element of `V → X`. For folds that treat each variation alone, everything above holds at each one separately.

`end` is not an operation inside an analysis. It is a property of each output, chosen where the output is declared.

## 4. Laws

Rewrites and compilation may use these. `=` means equality of effects in `N`: for simulation, at every variation.

1. `⨾` is associative with identities; `via (k ⨾ l) a = via k (via l a)`; `via id a = a`.
2. For plain steps, `via k` preserves `∅` and `∥`. `∥` is a commutative monoid, if outputs are keyed by name. A cutflow row is a channel path and a name (§8, item 11), but `Cutflow` lists rows in the order written, so swapping the sides of `∥` reorders the list.
3. Independent steps commute, for folds that ignore failures, if `N` is commutative.
4. `where p ⨾ where q = where (p ∧ q)`, for folds that ignore failures. Weights multiply.
5. `via k a ∥ via k b = via k (a ∥ b)` for plain `k`: one loop, not two.
6. `select id = id`. If `N` is commutative, `select k ⨾ select l = select (k ⨾ l)`: one pass over the objects.
7. If `k` has no effect but failure, looping over `select k xs` is looping over `xs` and then applying `k`. So a selection need not build a list.
8. A fold whose state is a commutative monoid does not depend on the order of events, and the states of the parts of a sample add up to the state of the whole.
9. An inner fold may be flattened into an outer one when it is a homomorphism into the outer state. This covers yields and not `Σy²`.
10. If the fills of an event are pairwise disjoint in bins, squaring per fill equals squaring per event.
11. A monad map `N → N′` preserves `⨾` and `select`.

## 5. What is not in the category

- **"A scale factor is applied once."** `w²` is a fine weight. This is a grade: a function on syntax that must combine under `⨾`, `∥` and `select`. Under `select` a slot is used once per object, so its key is the slot **and** the object. A left-biased join is also not a commutative `K`: the `HashMap` of `haskell-atlas` would silently drop the second muon's factor.
- **Which variations matter** is also a grade.
- **Names, axes and schemas** are types, checked and not part of the meaning.
- **Weighted bags.** Forgetting failures maps `P` to bags of weighted values and respects composition. This view, in `HEP.Category.Bag`, is enough for yields. It is derived, not primary.
- **Smearing and generation** fit `N` as a probability monad, which is commutative, so steps and `select` keep their laws. How to read a distribution is open: averaging before `end` and after it give different variances. Nothing here depends on it.
- **IRC safety** says that an observable respects an equivalence of inputs. Nothing here depends on it.
- **Floating point.** The laws are over exact numbers.

## 6. Where the current code differs

- **`Σy²` has two forms in the code.** The specification of a bin is per event (`binState`, §2.5), and the kernels compute it for every analysis (`kernel-bin`). `HEP.Core.Program` still gives each emission `(w, w²)`, whose sum over fills, `histState`, is a bin's only if no event fills it twice. `HEP.Backend.FillsOnce` finds the histograms where that is certain. Kernels add `w²` per fill there, by law 10, and end each event in the others (`needScratch` lists them).
- **The effect is fixed.** Weights and variations are built in, and data is simulation with weight 1. `DataKind` exists but restricts nothing.
- **A failed cut is an empty bag** in `stepM`, so its weight is lost there. `HEP.Backend.Cutflow` keeps it separately.
- **No expression has a collection as its value**, and `inner` drops collections inside loops, so pairs and overlap removal cannot be written. A selection of one collection is a value outside the expressions (`Coll`, [`Collections.md`](Collections.md)), used by folds and loops directly and not yet by arrows.
- **Arrows change only scalar columns.** A collection is passed on whole (§9), so a jet calibration cannot be written as a step.

## 7. What is checked

**In the repository:**

| Claim | Where |
|---|---|
| Laws 1 to 5 of §4 for the DSL, below | `HEP.DSL.Step`, `HEP.Semantics.Step` |
| Laws 6 and 7 of §4 without weights, for selections as values (`Coll`) | `HEP.Semantics.Collection` |
| Weighted bags are a monad, commutative up to order | `HEP.Category.Bag` |
| Commutative reducers: chunks, order, homomorphisms | `HEP.Core.Reducer` |
| Folds over objects: `map`, `zipWith`, `premap`, `prefilter` | `HEP.Semantics.Fold` |
| For any `N`: `P` is a monad, `via` and counted steps respect composition; `select` fuses if `N` is commutative; monad maps preserve both; data and simulation are instances | `HEP.Category.Effect` |
| **The bridge**, below: plain steps as arrows of `Sim` | `HEP.Semantics.Bridge` |
| Analyses up to the monoid laws are the free presheaf of commutative monoids on their leaves; the specification of fills, cutflows and histogram bins is made of images of its interpretation `meaning`, and the evaluators and the core agree with it ([`Meaning.md`](Meaning.md)) | `HEP.Category.FreePresheaf`, `HEP.Semantics.Meaning`, `HEP.Semantics.Specification` and `HEP.Semantics.Meaning.*` |

**The laws of §4 for the DSL.** `Step` is the chains of generators (`HEP.DSL.Generators`). A *plain* step is a chain of `keep`, `weigh` and `arr`; a `Pipeline` is a chain of any generators and records (`genᶜ`, `recordᶜ`; `countᶜ` records a `tally`). `guard`, `withSF` and `when` are steps applied to an analysis, by `refl` (`guard-via`, `withSF-via`, `when-apply`).

| Law | Claim | Name |
|---|---|---|
| 1 | `⨾` and `⨾ᶜ` are associative with identities; `via` and `applyᶜ` respect them; a step is a pipeline that records nothing (`plain`). Equalities of syntax | `⨾-assoc`, `via-⨾`, `via-id`, `⨾ᶜ-assoc`, `applyᶜ-⨾`, `applyᶜ-id`, `plain-⨾`, `applyᶜ-plain` |
| 2 | `via k` preserves equivalence, `∅` and `∥`, for fills | `via-cong`, `via-empty`, `via-∥` |
| 2 | The same for cutflows: the same rows in the same order in every universe (`≋ᶠ`, `HEP.Semantics.Cutflow`), for plain steps. `via-cong-rows` needs only equal counts | `via-congᶠ`, `via-emptyᶠ`, `via-∥ᶠ`, `cutSites-via`; `via-cong-rows` |
| 3 | Any two steps `Γ → Γ` of cuts and weights commute, for fills and for the cutflow rows of what follows. An arrow passes a cut or a weight that reads the same after it | `via-comm`, `via-commᶠ`; `arr-where`, `arr-weigh` |
| 4 | Two cuts are one cut on `andB`; two weights are their product, in any one slot. For the same | `where-where`, `weigh-weigh`, `where-whereᶠ`, `weigh-weighᶠ` |
| 5 | `via k a ∥ via k b` is `via k (a ∥ b)`, fills and cutflows | `via-fuse`, `via-fuseᶠ` |

`∥` is commutative for cutflows only up to the order of the rows (`∥-comm-rows`, item 11). The cutflow laws are for plain steps, which record nothing. Laws 2 and 5 are false of pipelines: applied to `a ∥ b`, a count records once, and distributed it records twice (`test/StepTests.agda`). Reordering counted cuts changes their rows.

**The bridge.** What an analysis means is `meaning` and nothing else. What remains of the translation into §2 is that the steps of the DSL are arrows of `Kl(P)` for simulation (`Sim`), and agree with `𝕄`.

| Claim | Name |
|---|---|
| The rows of `𝕄 u k` are the row of the arrow of the plain step `k`, with its weight, if the event passes | `𝕄-sim` |
| A pipeline means a pair (§2.6): `applyᶜ k a` records what `k` records and what `a` records after the step of `k`; `⨾ᶜ` composes the pairs, a record only records, and a step records nothing. Up to order for any pipeline, and in that order if no generator repeats a row (`Once`) | `meaning-applyᶜ-↭`, `meaning-applyᶜ`, `recorded-⨾-↭`, `recorded-⨾`, `recorded-record`, `recorded-plain` (`HEP.Semantics.Step`) |
| The conditional scale factor of `HEP.DSL.Surface`, one weight `ite c t e` after a count of `c`, means what `condSF` means | `meaning-condSF`, `condSF-≋` |
| `Σw²` in the core is per fill, and equals `Σy²` per event if each event fills the bin at most once | `sumw2-perFill`, `variance-one-fill` (`HEP.Semantics.Yields`) |

**The specification of a bin**, `binState` (`HEP.Core.Program`), ends each event and then adds.

| Claim | Name |
|---|---|
| `Σy` and `Σwx` are those of the sum over fills | `binState-sumw`, `binState-sumwx` |
| `Σy²` is `perEvent` of `HEP.Semantics.Yields` | `binState-sumw2` |
| It adds over chunks and ignores event order; scaling event weights by `v` scales it by `(v, v², v)` | `bin-stream-++`, `bin-stream-↭`, `binState-reweight` |
| Equivalent analyses give equal bins; a variation that does not reach a histogram leaves it nominal | `≋-bin`, `bin-unreached` |
| The check `fillsOnceAt` is sound: if it passes, no event puts two fills in a bin, in any universe | `fillsOnceAt-sound` |
| Then `binState` is the sum over fills | `binState-checked` |
| The finalized kernel buffer holds `binState`, for every analysis, variation and width, over any iterations | `kernel-bin` |
| So does a buffer filled by two kernels in turn, with the bins of all their events | `kernel-bin-split` |

These are in `HEP.Semantics.PerEvent`, the last two in `HEP.MLIR.Kernel` and `HEP.MLIR.KernelEvents`. The kernel claims are about the model of the operations ([`backends.md`](backends.md)). `test/PerEventTests.agda` has the examples, and `make rt-test` compares the compiled kernels with `binState`.

**Covariances between counters**, `C` of §2.5, for the DSL.

| Claim | Name |
|---|---|
| `Σ yᵢyⱼ` transforms correctly under any two linear maps | `cov-lin` |
| The diagonal is the `Σy²` of `binState`; `yieldOf` is `yield` of `HEP.Semantics.Yields` | `cov-diagonal`, `yieldOf-yield` |
| `C` is symmetric, adds over chunks, ignores event order, and scales by `v²` | `cov-sym`, `cov-stream-++`, `cov-stream-↭`, `cov-reweight` |
| Equivalent analyses have equal `C`; a variation that reaches neither histogram leaves it nominal | `≋-cov`, `cov-unreached` |
| Uncorrelated, if and only if no event puts a non-zero total in two bins | `uncorrelated⇔oneBin` |
| If `fillsOnceAt` passes, one fill of the histogram per event, and uncorrelated | `fillsOnceAt-once`, `checked-uncorrelated` |
| Merged bins: the variance is the block sum of `C`; the sum of `Σy²` if uncorrelated | `merged-bins-cov`, `uncorrelated-merged` |
| Where the check passes, the finalized kernel buffer determines `C`, and the variance of merged bins | `kernel-cov`, `kernel-merged` |

These are in `HEP.Semantics.Counters`, with `fillsOnceAt-once` in `PerEvent` and the last row in `HEP.MLIR.KernelEvents`. `test/CountersTests.agda` has the examples. That `C` estimates the covariances of the counts is argued, not proved.

`test/SpecificationTests.agda` has an event with two jets in one bin: `Σy² = 4`, and the core gives 2. `meaning` ignores scale-factor slots and takes the list of variations from the syntax; both are grades (§5).

**Renamings and arrows** (§9), for every analysis. `Reads ρ r r′` says that `r` holds, at the column `ρ` gives, what `r′` holds at each column, and `pull ρ r` is the row that `r` reads through `ρ`.

| Claim | Name |
|---|---|
| Expressions and tuples have the same values on related rows, in every universe | `rename-eval`, `renames-eval` |
| Relatedness holds of `r` and `pull ρ r`, which is the only such row, and is kept under an object and under bound values | `pull-reads`, `reads-pull`, `inner-reads`, `under-reads` |
| Fills are equal, in the same order, for events and streams | `rename-fills`, `rename-evalUnder`, `rename-evalStreamUnder`, `rename-evalStream` |
| Histogram bins (`binState`) are equal | `rename-binState` |
| Cutflow entries are equal, names included, for events and streams | `rename-cutflow`, `rename-evalCutflow`, `rename-cutflowStream` |
| Equivalent analyses stay equivalent, for fills and for cutflows | `rename-≋`, `rename-≋ᶠ` |
| The converse, if every row of `Δ` is read from one of `Γ` | `rename-≋-reflects` |
| Identity and composite renamings act as such, on syntax; the variations do not change | `renameᵃ-id`, `renameᵃ-∘`, `variations-rename` |
| An arrow holds, at each column, its expression or collection; the arrow of a renaming is `pull`; the identity arrow is the identity | `lookup-val`, `lookup-coll`, `arrow-fromRen`, `arrow-id` |

A core program and its renaming emit the same (`run-rename`). Moving along an arrow preserves fills, bins and cutflow counts (`transport-fills`, `transport-binState`, `transport-cutflow`, `HEP.Semantics.Transport`), and `bind` respects `≋`, `∅` and `∥` (`bind-cong`, `bind-empty`, `bind-∥`).

These are in `HEP.DSL.Rename`, `HEP.Semantics.Rename` and `HEP.Semantics.Arrow`. `test/RenameTests.agda` and `test/TransportTests.agda` have the examples, with one showing that the converse of `rename-≋` fails when two columns are renamed to one. Kernels are covered by what holds of every analysis.

**In self-contained test modules**, for simplified settings rather than the DSL: `PhysObjTests` (weights only, `P X = K × (1 + X)`) and `EventTests` (folds and the end of an event).

| Claim | Name |
|---|---|
| **For `N X = K × X`, or as named:** `P` is not commutative | `not-commutative` |
| Steps act on folds, at each variation | `prebind-⨾`, `prebind-at` |
| Forgetting failures respects composition; independent steps then commute | `α-bind`, `α-comm` |
| `split` becomes "for each object" in the bag | `split-bag` |
| `select` is the obvious loop, preserves the identity, and fuses when `K` is commutative | `select-sel`, `select-η`, `select-⨾` |
| Plain `traverse` does not fuse | `traverse-no-fusion` |
| Law 7, and its failure with weights | `select-split`, `select-then-loop` |
| A fold is a function on lists; a commutative fold is a function on bags | `canonical`, `run-free` |
| A homomorphic inner fold may be flattened | `flat` |
| Per-fill and per-event squares differ; law 10 | `per-event`, `one-fill` |
| `end` commutes with weights | `end-act` |
| Per-bin `(y, y²)` cannot be rebinned; with `Σ y₁y₂`, two bins can | `no-rebinning`, `merge` |
| Counted steps are associative | `⊙-ass` |

**Argued, not proved:** the statistical statements in §2.5, which are standard but not formalised; that a probability monad is an instance; every statement about syntax in §3 that is marked missing.

## 8. Before code

**Settled:** squares are taken per event (§2.5), and what is kept per event is chosen per output. The new design accounts for today's language (item 4).

**To decide** (the recommendation comes first):

1. **What is kept by default?** Settled: the diagonal, `(y, y²)` per bin. Merging bins for variances is allowed when the check passes (`uncorrelated-merged`). Otherwise it needs covariances or is refused. No merge operation exists yet, and no output keeps covariances.
2. **What is an event in the input?** One row. Samples with correlated rows need a group column, or are refused.
3. **What does `weigh` do on data?** Nothing, by the map from simulation to data. The alternative is to make it a type error, by recording in a step's type which effects it uses.

**To prove**, on paper or in a sketch, since a failure would change the design:

4. **The bridge.** Done (§7).
5. **Readings.** State what a reading of `N` must satisfy, and show that `via`, `each` and the map from simulation to data respect it. Only the case of weights is proved (`split-bag`).
6. **Counted `select`.** Cuts on objects are counted too. Give the counted form of `select` and show that it fuses.
7. **The grade.** Define "slot used once" for `⨾`, `∥`, `select` and `each`, and prove what it guarantees, as `HEP.Backend.CheckProofs` does today. If effects appear in types (item 3), it is the same mechanism.
8. **Syntax.** `𝔼` with lists, records and options, and a meaning that takes syntactic composition to composition. Composition must bind, never substitute into a fold body. §9 does this for scalar columns.
9. **When law 10 applies.** Done (§7), and the kernels use it. `HEP.Backend.FillsOnce` asks, per histogram, that no `each` fills it and that any two leaves that do are under syntactically complementary cuts, `c` and `notB c`. It is sound and not complete: it refuses cuts that exclude each other in other ways, and two fills that can never share a bin.

**To find out**, by experiment:

10. **The cost of ending an event in a kernel.** Done. A scratch holds, for each lane and bin, the event's total so far and the iteration it belongs to. A fill of weight `w` on a total `y` adds `w(w + 2y)`, so nothing runs when an event ends. For the jets analysis it costs about 20% more time per event scalar and 10% batched, up to 2.6 times for the test analysis that fills little else, and nothing where no histogram needs it ([`backends.md`](backends.md)). Covariances would need the list of bins an event touches, and have not been tried.

**Raised by the translation into §2**, to decide:

11. **What identifies a cutflow row?** Decided: the channel path and a name, carried by `tally`. `compile` refuses a repeat (`repeatedRow`, `HEP.Backend.Check`), and `checked-rows` proves that what compiles has distinct keys. The cutflow is then a count by key (`HEP.Semantics.Meaning.Cutflow`); it is still listed, and laid out in kernels, in the order written.

The specification of `Σw²`, its proofs and the kernels are changed, `Step` is the chains of generators, and what also records is a `Pipeline`. Renamings, arrows, `bind` and `let` are built (§9), and so is one meaning ([`Meaning.md`](Meaning.md)). Next: collections as values and `select`. That is step 4 of [`roadmap.md`](roadmap.md), and merging bins and keeping covariances are in its step 5.

## 9. Arrows between schemas

Step 3 of the [roadmap](roadmap.md). Stages 3a to 3c of §9.6 are built: renamings, arrows, bindings, `arr` steps and their kernels.

### 9.1 What an arrow is

A schema is a list of typed columns, and `Row Γ` is their product. So a pure arrow `Γ ⇒ Δ` says, for each column of `Δ`, how to get it from `Γ`:

```
data _⇒_ (Γ : Schema) : Schema → Set
  []                                                    : Γ ⇒ []
  a scalar  n : τ      from  Expr Γ τ         and Γ ⇒ Δ : Γ ⇒ (n ∶ τ ∷ Δ)
  a collection n : fs  from  Ref Γ (objs fs)  and Γ ⇒ Δ : Γ ⇒ (n ∶* fs ∷ Δ)

⟦ f ⟧ : Universe → Row Γ → Row Δ
```

It means a function on rows, one per universe because an expression may contain `varied`. Projection, renaming, calibration and `let` are all arrows:

| | The arrow |
|---|---|
| identity, projection | each column is itself; leave out the others |
| renaming | each column is a reference to another |
| calibration | `"pt"` is `mul (# "pt") (# "scale")`, the rest are themselves |
| `let x = e` | one more column, `x` from `e` |

A collection is only passed on, whole. No expression has a collection as its value, so calibrating every jet is step 4.

Built: `_⇒_` (`HEP.DSL.Arrow`), with constructors `[]`, `_∷ᵉ_` for a scalar and `_∷ᶜ_` for a collection, and `⟦_⟧⇒` (`HEP.Backend.Eval`; what is proved about it is in `HEP.Semantics.Arrow`).

**Being generic in the schema adds nothing.** An analysis for every `Γ` with an arrow to `Δ`, natural in `Γ`, is an analysis on `Δ` (Yoneda). So write an analysis on the smallest schema it needs and move it with `via`. It stays syntax that can be inspected, which an Agda function of `Γ` is not. This is argued, not proved.

### 9.2 Arrows compose as steps, not as arrows

`g : Δ ⇒ Θ` after `f : Γ ⇒ Δ` is a function on rows, but it need not be one arrow `Γ ⇒ Θ`. If `f` computes `HT` by a fold over jets, and `g` counts the jets above `HT / 2`, then `g` reads `HT` inside a fold. Expressions have no `let`, and there are no collections inside a fold, so `HT` cannot be substituted there.

So an arrow is one **generator** of `Step`, `arr f`, beside `keep` and `weigh`. The composite is the sequence `arr f ⨾ arr g`, whose meaning is `⟦ g ⟧ u ∘ ⟦ f ⟧ u`. Law 1 still holds of the syntax. Two sequences of arrows are the same arrow when they have the same meaning.

### 9.3 In the core, an arrow is a binding and a renaming

A **renaming** `ρ` from `Δ` to `Γ` gives a reference into `Γ` for each column of `Δ`, scalar or collection. It acts on expressions and analyses by replacing references, including inside `fold` and `each`, and copies nothing. It needs no new constructor.

`Ren Γ Δ` (`HEP.DSL.Rename`) is the renaming from `Δ` into `Γ`, a list of references; `rename`, `renames` and `renameᵃ` are the action, and `renameᵖ` (`HEP.Core.Rename`) the action on core programs. `innerʳ` and `underʳ` take it into fold items and `each` bodies. `byName` matches columns by name, and `byNameWith` takes pairs `(name in Δ , name in Γ)` for the columns named differently; a missing column, a type mismatch or a pair that names no column of `Δ` is a type error. There is no action on `Step` or `Pipeline`: rename the analysis after the step.

A **binding** is a generator of steps (`bindᵍ`), written `bind` in front of an analysis. In the core it is the constructor `define`:

```
bind : Exprs Γ vs → Analysis (vars vs ++ Γ) → Analysis Γ
```

It computes the values `vs` once and puts them in front of the columns. An arrow is a generator too, so `along f a` is `a` behind it, and transport along `f` holds by definition. The core has no arrows: `elaborate` turns one into a binding and a renaming. With `valuesOf f` the scalar columns of `Δ`, and `columnsOf f` sending those to the bound values and each collection to its source in `Γ` (`HEP.DSL.Arrow`):

```
elaborate (along f a)  =  define (valuesOf f) (renameᵖ (columnsOf f) (elaborate a))
```

A renaming of `along f a` renames `f` and leaves `a` alone.

`arrˢ f` is one arrow, and `letˢ n e` the arrow with one more column, `n`, which may hide an old one. `each r es a` already binds: it has the fills of `bind es (each r′ done a)` (`each-bind`). Removing the values from `each` is a later clean-up.

**Why not substitute.** §9.2 shows that substitution is not always possible. Where it is, it copies the expression to every use. Binding always works, and keeps a computed value computed once.

### 9.4 What is proved

1. **Renaming** (§7). If `ρ` relates two rows, meaning that it reads from one what the other holds (`Reads`), then an expression, an analysis and a core program do on one what their renamings do on the other. Relating rows column by column avoids function extensionality.
2. **Transport** (`HEP.Semantics.Transport`). The fills of `along f a` on a row are those of `a` on `⟦ f ⟧⇒ u` of the row, in the same order; and the same for `binState` and the cutflow counts (`transport-fills`, `transport-binState`, `transport-cutflow`, the last on whole entries).
3. **Laws 1, 2 and 5** of §4 hold with `arr`. For cutflows, `via-congᶠ`, `via-normalᶠ`, `via-emptyᶠ` and `via-∥ᶠ` are on whole entries, for plain steps. Laws 2 and 5 for fills (`via-cong`, `via-empty`, `via-∥`) hold for every step.
4. **Law 3, restated.** Scaling `pt` and cutting on `pt` do not commute (`test/TransportTests.agda`). `via-comm` and `via-commᶠ` are about steps made of cuts and weights (`ArrowFree`). For arrows: `arr f ⨾ where c` and `where c′ ⨾ arr f` have the same fills if `c′` on a row has the value of `c` on the row after `f`, in every universe (`arr-where`), and the same for weights (`arr-weigh`).
5. **The kernel.** `kernel-bin` and its companions have their former statements, and hold for every analysis, with `bind`.

**In `meaning`.** `along f a` means precomposition with the arrow (`meaning-arr`), by the equations of the free presheaf.

**Names.** A cutflow row is named when the analysis is written: `tally` takes a name, and `cut c` and `when c` supply `showExpr c`. Renaming and arrows leave it alone, so the cutflow theorems are on whole entries with no condition. A row renamed onto other columns still prints the cut as it was first written.

### 9.5 The kernel

The lowering (`lowerIn`, `HEP.MLIR.Update`) works in a `Scope`: how the columns of a schema are read from the values a term has, and what a loop is there. `define`, the core's `bind`, computes its values once, adds them to those values, and lowers its body in the extended scope. Nothing is substituted, and no operation is added for `define` itself.

- **At the root** (`RootSc`, `HEP.MLIR.LowerAnalysis`) a schema is the input schema with a list of bound values `ws` ahead of it, and a renaming into that. An expression is renamed, then lowered to loads and to projections of the bound values. Nested bindings extend the one list.
- **Loops.** A bound value has no input buffer, and may have the name of one: a calibrated `pt` hides the input `pt`. So the bound values are operands of the loops, told apart by position. `foldOver` takes them, and a batched loop takes each lane's out of the vectors. `eachObj` takes them with the values of the `each`, and its body is renamed (`renameᵖ`).
- **In the body of a loop** (`bodyScope`, `HEP.MLIR.Body`) a `bind` adds its values to those of the object.
- **Without bindings** the kernels print as they did before.
- **Checks.** Column names are checked for the input schema only. A bound name never becomes an MLIR name.
- **Variations.** A variation in a bound value counts as reaching everything inside the binding. That is sound. With a calibrated column bound at the root it reaches everything, and the kernel fills slots it could have copied. A better rule would follow which bound values are read. This has not been measured.

**The proof** (`HEP.MLIR.Correct`). `Sound` says what a scope needs: a relation between the values at a point and the row of each lane, under which expressions and loops are right, kept by extending the scope. `lowerIn-correct` holds in every sound scope, and the kernel's and the body's are sound.

### 9.6 Order of work

| Stage | Deliverable | Touches |
|---|---|---|
| 3a (done) | Renamings with their action and theorems (§9.4, item 1); `Γ ⇒ Δ` and its meaning | new modules |
| 3b (done) | `bind` in `Analysis` and the core, with its meaning in every evaluator; `arr` in `Step`; items 2 to 4 | the DSL, `HEP.Core`, `HEP.Semantics` |
| 3c (done) | The lowering of `bind`, its proof (item 5), and analyses with bound values in `rt-test` | `HEP.MLIR`, `runtime`, `exe` |
| 3d | The better rule for variations, if it is worth it; `each` without values; renaming or dropping the fields of a collection | as needed |

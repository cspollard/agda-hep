# What an analysis is, categorically

This is the design. Read it before adding a construct. For a first look read [`Introduction.lagda.md`](Introduction.lagda.md), for what each construct means [`Semantics.md`](Semantics.md).

[`Model.md`](Model.md) says what all this is for: simulation-based inference. Seen from there a step is a kernel, an analysis is an integrand, and **running an analysis on a sample is an integral against the sample**. It is the sample and not the measure it stands for, since `Σw²` and cutflow counts are not additive in the weights ([`Model.md`](Model.md)).

## The three kinds of thing

```text
        pure map             step                    observation
 row ──────────▶ row     row ──▶ weighted rows     analysis : a bag of records
```

| Kind | What it is | Code |
|---|---|---|
| **Pure map** | a function of one row, written as syntax: an expression, a fold over a collection, an arrow `Γ ⇒ Δ` between schemas | [`HEP.DSL.Expr`](../src/HEP/DSL/Expr.agda), [`HEP.DSL.Arrow`](../src/HEP/DSL/Arrow.agda), [`HEP.DSL.Collection`](../src/HEP/DSL/Collection.agda) |
| **Step** | a row to a list of rows, each with a channel path and a weight. Steps compose: they are the free category `𝕊` on the generators `Gen`, and `𝕄 u : 𝕊 → 𝕂` gives their meaning at the point `u` of parameter space | [`HEP.DSL.Generators`](../src/HEP/DSL/Generators.agda), [`HEP.DSL.Step`](../src/HEP/DSL/Step.agda), [`HEP.Semantics.Generators`](../src/HEP/Semantics/Generators.agda) |
| **Observation** | what is recorded. `Analysis` is the free presheaf of commutative monoids on the leaves, over `𝕊`: a leaf, `empty`, `a ∥ b`, or a generator in front of an analysis | [`HEP.DSL.Analysis`](../src/HEP/DSL/Analysis.agda), [`HEP.Category.FreePresheaf`](../src/HEP/Category/FreePresheaf.agda) |

Because analyses are free, choosing what each leaf means fixes the meaning of all of them. That is `meaning`, a natural transformation into bags of records ([`HEP.Semantics.Meaning`](../src/HEP/Semantics/Meaning.agda)). Every output is computed from it.

**Levels.** Objects are sampled within an event, and events within a sample. The boundary between events matters: an event is the unit of statistical independence. So a histogram bin adds up one event's fills to `y`, keeps `(y, y²)`, and only then adds over events. Ending an event is not a homomorphism, and the levels must not be flattened. Entries that are correlated, such as NLO counter-events, together are one event.

## Which kind is a new construct?

Ask in this order.

1. Can it be written with what exists? Then make it a **derived form** with its laws, not a new primitive. `Coll` is one: folds and loops over it expand to `fold`, `each`, `guard` and `bind`.
2. Does it compute values from a row, without dropping it or weighing it? It is a **pure map**.
3. Does it change which rows there are, their weights, their channel or their schema? It is a **step**.
4. Does it record something? It is an **observation**: a leaf.
5. Does it combine results after the run (efficiencies, ratios, limits)? It is a function on results, outside an analysis.

## Primitives

| Primitive | Meaning | Kind | In the DSL |
|---|---|---|---|
| operations, `fold` | composition; a fold run on a list | pure map | expressions, [`HEP.DSL.Fold`](../src/HEP/DSL/Fold.agda) |
| renaming | a column for each column | pure map | `renameᵃ`, `byName`, `byNameWith` |
| `Coll` | filter a collection, then compute fields | pure map | `select`, `foldᶜ`, `forEachIn` |
| `arr f`, `let` | follow an arrow of schemas | step | `arrˢ`, `letˢ`, `along`, `bind` |
| `where p` | keep or drop: a cut or trigger | step | `whereˢ`, `guard` |
| `weigh s w` | multiply the weight, in slot `s` | step | `weighˢ`, `withSF`, `weighAll` |
| `channel s` | extend the channel path | step | `channel` |
| `each r es` | one row for each object | step | `each`, `forEach` |
| `⨾` | composition | steps | `⨾`; `via` puts a step in front of an analysis |
| `hist`, `tally` | a leaf | observation | `hist1D`, `tally` |
| `∅`, `∥` | the commutative monoid | observation | `empty`, `∥` |

**Objects act on an event in two ways.** *Jointly*: the weights of all of them multiply into the event, including the weights of those that fail (b-tagging needs the untagged jets). *Apart*: `each` makes one row per object, with the event's weight. Jointly, a failing object is dropped and the event survives. Selecting and then looping equals looping and then cutting only if the selection applies no weights.

**Weights multiply and are never merged by addition**, because `Σw²` is not a function of the merged weight.

**Steps that record on the way.** A cutflow row is recorded between steps, so a counted cut is not a step. It is a `Pipeline` (`cut`, `count`; `require` in `do`-notation): a chain of generators and records, which composes by concatenation and means the pair "what it records, and its step". It is kept as a chain so that a cut is written once, however many records follow.

## Laws

A *plain* step is a chain of `keep`, `weigh` and `arr`. "Fills" means equality up to order (`≋`), and cutflows have their own equality (`≋ᶠ`). Module names are under `HEP.`.

| # | Law | Where | Names |
|---|---|---|---|
| 1 | `⨾` is associative with identities; `via` is its action; the same for pipelines. Equalities of syntax | `DSL.Step` | `⨾-assoc`, `via-⨾`, `via-id`, `⨾ᶜ-assoc`, `applyᶜ-⨾`, `applyᶜ-id` |
| 2 | `via k` preserves equivalence, `∅` and `∥` (for cutflows: plain `k`) | `Semantics.Step` | `via-cong`, `via-empty`, `via-∥`; `via-congᶠ`, `via-emptyᶠ`, `via-∥ᶠ` |
| 3 | Cuts and weights commute. An arrow passes a cut or weight that reads the same after it | `Semantics.Step` | `via-comm`, `via-commᶠ`, `arr-where`, `arr-weigh` |
| 4 | Two cuts are one cut on `andB`; two weights in one slot are their product | `Semantics.Step` | `where-where`, `weigh-weigh` |
| 5 | `via k a ∥ via k b = via k (a ∥ b)` for plain `k`: one loop, not two | `Semantics.Step` | `via-fuse`, `via-fuseᶠ` |
| 6 | Selections fuse: two are one pass (without weights) | `Semantics.Collection` | `select-id`, `select-fuse` |
| 7 | Looping over a selection is looping over the source, cutting, and binding the fields | `Semantics.Collection` | `forEachIn-meaning`, `foldᶜ-eval` |
| | Transport: `meaning` of `via k a` is `meaning a` added up over the rows of `k` | `Semantics.Meaning` | `transport`, `transport-exact` |
| | Analyses equal by the free presheaf's laws (`≈ᵗ`) give the same outputs | `Semantics.Meaning.Equal` | `≈ᵗ-binContent`, `≈ᵗ-cutTable`, `≈ᵗ-eventFills` |
| | Renaming and arrows keep fills, bins and cutflows | `Semantics.Rename`, `Semantics.Transport` | `rename-fills`, `rename-binState`, `rename-cutflow`, `transport-fills` |
| | Outputs add over chunks of a sample, in any order | `Core.Reducer`, `Semantics.PerEvent` | `binState-++`, `binState-↭`, `bin-stream-++` |
| | A quantity that adds over records and is linear in the weight is, on a sample, a sum over events of weight times an integrand | `Semantics.Meaning.Integrand` | `run-sum`, `binContent-sum`, `rowContent-passW` |
| | An event that fills a histogram at most once adds to at most one of its bins, the weight of that fill | `Semantics.Meaning.Lands` | `integrand-lands` |

**Laws 2 and 5 are false for pipelines**: applied to `a ∥ b`, a count records once, and distributed it records twice. Reordering counted cuts changes their rows ([`StepTests`](../test/StepTests.agda)). `∥` commutes for cutflows only up to the order of rows (`∥-comm-rows`). Cuts may be reordered for histograms, not for anything that reads failures.

Laws of the effect behind a step are proved for any monad `N`, with `P X = N (1 + X)`, in [`HEP.Category.Effect`](../src/HEP/Category/Effect.agda): data is `N = Id` and simulation is weights and variations, with monad maps between them. A selection of objects (`sel`) fuses when `N` is commutative (`sel-⨾`). Only the plain steps of simulation are connected to the DSL (`𝕄-sim` in [`HEP.Semantics.Bridge`](../src/HEP/Semantics/Bridge.agda)). The DSL itself has the effect built in. The counterexamples that shaped this are in [`PhysObjTests`](../test/PhysObjTests.agda) and [`EventTests`](../test/EventTests.agda).

## Arrows between schemas

An arrow `Γ ⇒ Δ` gives, for each scalar column of `Δ`, an expression on `Γ`, and for each collection of `Δ`, a collection of `Γ` passed on whole. It means a function on rows, one per point (`⟦_⟧⇒`). Identity, projection, renaming, calibrating a scalar column and `let` are all arrows.

- **Arrows compose as steps, not as one arrow.** If `f` computes `HT` by a fold and `g` uses `HT` inside another fold, `g ∘ f` cannot be written as expressions. So never substitute a definition into a fold's body: the composite is `arr f ⨾ arr g`, and in general a new value is bound, once.
- **A renaming** (`Ren`, [`HEP.DSL.Rename`](../src/HEP/DSL/Rename.agda)) replaces references and copies nothing. `byName` matches columns by name.
- **In the core** an arrow is a binding and a renaming (`define` and `renameᵖ`, [`HEP.Core.Elaborate`](../src/HEP/Core/Elaborate.agda)). Only `elaborate` does this.

## What is outside the category

- **Grades.** "A scale factor is applied once", and which variations an analysis mentions, are functions on syntax, not part of the meaning. `w²` is a fine weight. The check is in [`HEP.Backend.Check`](../src/HEP/Backend/Check.agda), with proofs in `CheckProofs`.
- **Names, axes and schemas** are types: checked, not part of the meaning.
- **Weighted bags** without channels ([`HEP.Category.Bag`](../src/HEP/Category/Bag.agda)) are a derived view, enough for yields only.
- **Cost.** Binding a value and copying its expression mean the same. That a kernel computes it once is a property of the lowering.
- **Floating point.** The laws are over exact numbers.

Not yet in the code: a selection as a step or inside an arrow, records and options of objects, calibrating a collection by an arrow, and a `map` on results. See the [roadmap](roadmap.md).

## Adding a generator or a leaf

A new construct comes with its meaning and its laws. Coverage checking asks for most clauses.

**A generator** (a constructor of `Gen`):

| Module | Clauses |
|---|---|
| `HEP.DSL.Generators` | `pathᵍ`, `usesᵍ`, `varsᵍ`, `usesᵍ-unlisted`, `slotsᵍ`, `rescaleᵍ`, `kindᵍ`, `plain?`, `headerᵍ`, `renameᵍ`, `renameᵍ-id`, `renameᵍ-∘`, `renameᵍ-path`, `renameᵍ-vars` |
| `HEP.Semantics.Generators` | `gen`: its meaning |
| `HEP.Core.Elaborate` | `elaborateᵍ` |
| `HEP.Semantics.Constructs` | `gen-path`, `gen-unused`, `gen-kind`, `gen-rename`, `gen-rescale`, `elaborate-gen` |
| `HEP.DSL.Analysis` | a pattern synonym, if wanted |
| `HEP.Transform.Optimize` | `pruned?`, only if an empty body removes it or it has expressions to simplify |

- A **plain** generator also needs a constructor of `Plainly`, and the clauses that `HEP.Semantics.Step` and `HEP.Semantics.Bridge` then ask for.
- **Nothing checks that `slotsᵍ` reports a scale factor.** The meaning ignores slots, so an omitted slot is invisible to the duplicate check. (`usesᵍ-unlisted` does check `varsᵍ`.)
- If the core cannot express the generator, `HEP.Core.Program`, the lowering and its proofs change too.

**A leaf** (a constructor of `Leaf`):

| Module | Clauses |
|---|---|
| `HEP.DSL.Generators` | `histNameˡ`, `rowNamesˡ`, `selectsˡ`, `observesˡ`, `varsˡ`, `selectsˡ-unlisted`, `observesˡ-unlisted`, `showˡ`, `renameˡ`, `renameˡ-id`, `renameˡ-∘`, `renameˡ-rows`, `renameˡ-vars` |
| `HEP.Semantics.Output` | `payloadˡ`: its meaning |
| `HEP.Core.Elaborate` | `elaborateˡ` |
| `HEP.Semantics.Constructs` | `payload-hists`, `payload-rows`, `payload-unused`, `payload-blind`, `payload-rename`, `elaborate-leaf` |
| `HEP.Transform.Optimize` | `simplified?` |

This covers leaves that record fills and ticks. A new kind of record is a new constructor of `Payload`, and everything that reads records changes. A leaf fills at most one histogram.

Transport and the laws of `∥` then hold for the new construct at once. Any change under `HEP/MLIR` needs `make rt-test`.

# One meaning

This is the plan, now built. For what it is about, read [`Introduction.lagda.md`](Introduction.lagda.md) first.

The plan for step 3′ of the [roadmap](roadmap.md), before collections as values. It makes the categorical meaning of [`Categories.md`](Categories.md) §2 the definition, and everything else a consequence. Stages M0 to M4 are built (§3, §5): the syntax is the free presheaf, steps are the free category, the specification is made of images of its meaning, the evaluators are proved equal to it, and a new construct is cheap.

## 1. The problem

Before this step an analysis had several meanings: the fills of `Eval`, the entries of `Cutflow`, the emissions of the core, and the observations of the bridge. Each was its own recursion on syntax, and theorems connected them. So a law had to be proved once per output. The bridge's observations are gone. The evaluators and the core remain as algorithms, but since M4 (§5) they read a generator through its rows, so only the elaboration into the core has a case for each.

The laws of `HEP.Semantics.Step` and `HEP.Semantics.Transport` were also functor laws and naturality, proved one by one. Since M2 they follow from `𝕄` and `meaning`, with the exceptions listed in §3.

## 2. The setting

**Generators.** A step is a chain of generators, and a leaf records something:

```
Gen Γ Δ :   keep c     weigh w     arr f     bind es     within s     each r es
Leaf Γ  :   hist name axis e       tally name c
```

`within` is a channel. `each r es` goes to one object of the collection `r` at a time, with the values `es` computed once. `bind es` is the arrow that puts `es` ahead of the columns. It and the values of `each` are kept as generators of their own: written as an `arr`, they would copy every scalar column, and the kernels would not print as they do. Their meaning is given by the same function as that of the others (`gen`).

**Four pieces**, each a value of an `agda-categories` type:

| | What it is |
|---|---|
| `𝕊` | the free category on the generators: schemas, and chains of steps |
| `𝕂` | maps `Row Γ → List (W × Row Δ)`, where `W` is a channel path and a weight. Composition multiplies weights and joins paths. It is the Kleisli category of weighted lists, on rows |
| `𝕄 u : 𝕊 → 𝕂` | the meaning of steps in the universe `u`: the functor that the generators determine, since `𝕊` is free. Each universe has its own, so no step can look at another one |
| `𝕆 X : 𝕂ᵒᵖ → CMon` | the observations of an event with values in a commutative monoid `X`. A step acts by adding up over the rows it gives |

`𝕂` is larger than the steps of [`Categories.md`](Categories.md) §2.2, which give at most one row. The loop `each` gives many. Steps that count or select jointly stay as they are there.

**Analyses are free.** An analysis is a leaf, a sum `∥` of analyses, or a generator applied to an analysis. Up to the laws every meaning must satisfy, this is the *free presheaf of commutative monoids on the leaves*, over `𝕊`:

> For any presheaf of commutative monoids `P` on `𝕊`, and any choice of what leaves mean in `P`, there is exactly one natural transformation from analyses to `P` that agrees with it on leaves.

This does three jobs:

- **It defines the meaning.** Take `P` to be `𝕆 (Bag Record) ∘ 𝕄 u`, with a leaf giving one record: the path, the name, and the *value* and weight. Call it `meaning`.
- **Naturality is transport.** `meaning` of a chain of generators applied to `a` is `meaning a` after the chain: arrows, cuts, weights, channels and loops at once. There is one proof, and it does not look at the generators.
- **Uniqueness connects the outputs.** Any homomorphism `h` out of bags of records gives an output, and it is the same to apply `h` to `meaning` or to compute with `h` on the leaves. Fills, bin totals, cutflow counts and kernel cells are choices of `h`.

**Why commutative.** `over r (a ∥ b)` interleaves the records of `a` and `b`, and `over r a ∥ over r b` does not. They agree only up to order. So order is not part of the meaning, and `Eval`'s lists are one presentation of it.

**The end of an event is not a homomorphism**, and must not be: squaring is not additive. A sample is a list of events, each a bag of records, and `binState` ends each before adding ([`Categories.md`](Categories.md) §2.5).

**What freeness does not give.** Some equations hold of particular outputs and not of all, such as fusing two cuts into one on `andB`, or commuting two cuts. They are facts about `𝕂`, or about an output, and are proved there.

### What comes from the libraries

Rule: use a library's definition where there is one, and say in the module header what is ours and why.

| Piece | From |
|---|---|
| `𝕊`, chains of generators | `PathCategory` on a `Quiver` (agda-categories) |
| `𝕄 u` | `unwindF` and `⇒toPathF`, the two halves of the adjunction between path categories and quivers (`Categories.Adjoint.Instance.PathsOf`, `Categories.Functor.Construction.PathsOf`) |
| `𝕂` | `Kleisli` of a `KleisliTriple` on `Sets`, cut down to rows by `FullSubCategory` |
| "Exactly one natural transformation" | `FreeObject`, for the functor from presheaves (`Functors`) to families of setoids (`Exp`) |
| Homomorphisms of monoids, with identity and composition | `Algebra.Morphism.Bundles`, `Algebra.Morphism.Construct` (stdlib) |
| Observations as a monoid | `Algebra.Construct.Pointwise` (stdlib) |
| Bags | lists up to `_↭_`, `++-commutativeMonoid` (stdlib) |

Ours, because neither library has them: the category `CMon` of commutative monoids, the free presheaf of them (the type of terms, its congruence, and the proof), the monad of weighted lists, and adding up over a weighted list.

### Names belong to the syntax

A cutflow row is named when the analysis is written: `tally` takes a name, as `hist1D` does, and `cut c` and `when c` supply the printed cut. No rewrite or renaming touches it, so the meaning is natural and the cutflow theorems have no condition on names. A row is a channel path and a name, and `compile` refuses a repeat (`repeatedRow`; `checked-rows` in `HEP.MLIR.CompileProofs`).

## 3. What is built

| Module | Contents |
|---|---|
| `HEP.Category.CMon` | `CMon`, `hom`, `Forget` |
| `HEP.Category.FreePresheaf` | terms over any quiver and leaves, `_≈ᵗ_`, `Terms`; `interpret`, `natural`, `interpretation`, `unique`; `free : FreeObject …` |
| `HEP.Semantics.Weighted` | the monad `weighted` of weighted lists |
| `HEP.DSL.Generators` | `Gen`, `Leaf`, `Gens`, and the syntactic facts about each |
| `HEP.Semantics.Constructs` | the facts about each generator and leaf that are proofs |
| `HEP.DSL.Analysis`, `HEP.DSL.Step` | `Analysis` as `FreeAnalyses.Term`; `Step` as the chains, `via` as the action; `Pipeline`, a chain that also records on the way |
| `HEP.Semantics.Generators` | `𝕂`, `gen`, `𝕄` |
| `HEP.Semantics.Observe` | `𝕆`, and `post` for a homomorphism |
| `HEP.Semantics.Meaning` | `Record`, `Bag`, `meaning`; `transport`; one equation per generator; `Image`, `reducing` |
| `HEP.Semantics.Expr`, `HEP.Semantics.Output`, `HEP.DSL.Sites` | the values of expressions and arrows, binning and output records, the declared rows: what the specification and the evaluators share |
| `HEP.Semantics.Specification` | fills, bins and cutflows, as images of `meaning`. Imports no evaluator |
| `HEP.Semantics.Meaning.Eval`, `…Cutflow`, `…Core` | the evaluators and the core agree with the specification |
| `HEP.DSL.PathFold` | interpretations in the functions of the channel path: `cutSites`, `fills`, `paths` |
| `HEP.Semantics.Meaning.Equal` | analyses equal by the laws of the free presheaf give the same outputs |
| `HEP.Semantics.Meaning.Nominal`, `…Dependence` | what a variation can change in `meaning`, and in bins |
| `HEP.MLIR.KernelSpec` | the kernel theorems against the specification |
| `HEP.Semantics.Meaning.Rename` | what a renaming does to `meaning` |
| `HEP.Semantics.Step` | the laws of steps, from `𝕄` |

`meaning` is opaque. Unfolded it is a large term of the categorical constructions, and the proofs about it then take many times longer to check. `test/MeaningTests.agda` and `test/SpecificationTests.agda` unfold it to evaluate small analyses.

| Claim | Name |
|---|---|
| `meaning` of a chain of generators on `a` is `meaning a` added up over the chain's rows | `transport` |
| If `a ≈ᵗ b` (the laws of the free presheaf), then in every universe: the same bag for each event, the same fills up to order, equal bins, equal counts in each row, and the same cutflow rows up to their order. The variations to run are a parameter, since the laws do not keep those mentioned | `≈ᵗ-bag`, `≈ᵗ-eventFills`, `≈ᵗ-streamFills`, `≈ᵗ-binContent`, `≈ᵗ-rowContent`, `≈ᵗ-cutTable`, `≈ᵗ-streamCutflow` |
| The same for the fills of the evaluator, and for what is read off the syntax | `≈ᵗ-≋`; `cutSites-≈ᵗ`, `fills-≈ᵗ`, `paths-≈ᵗ` |
| Every homomorphism out of bags of records is determined by the leaves | `Image.image` |
| The fills of `Eval` are those of the specification, in the same order, for events and streams | `embeds`, `embeds-event`, `embeds-stream` |
| Each entry of the cutflow counts the ticks with its key, in every universe, reached or not. Needs distinct keys; the stream form holds for every stream, the empty one included | `cutflow-meaning`, `cutflow-event`, `cutflow-stream` |
| The core emits one emission per record, in order. Needs distinct keys, since the core numbers rows by position | `core-meaning`, `core-meaning-stream` |
| A histogram bin of the core is a homomorphism of each event's bag, ended, then added over events: the specification's | `binState-meaning`, `binState-content` |
| Row `j` of the core's cutflow is the specification's row (distinct keys) | `cutState-content` |
| A finalized kernel buffer holds the specification's bins and rows, for an analysis that compiles | `kernel-bin-spec`, `kernel-cut-spec` |
| A pipeline means a pair: what it records (`recordedᶜ`), and the analysis after it transported along its step `stepOf k`. Up to order for any pipeline; records first if no generator of it repeats a row (`Once`) | `meaning-applyᶜ-↭`, `meaning-applyᶜ`; `recorded-⨾-↭`, `recorded-⨾`, `recorded-record`, `recorded-plain` |
| The conditional scale factor of a pipeline means what `condSF` means, record for record | `meaning-condSF`, `condSF-≋` |
| A plain step, composed as arrows of `Sim`, is the map `𝕄` gives | `𝕄-sim` (`HEP.Semantics.Bridge`) |
| Under a variation that reaches nothing, the specification is nominal | `meaning-unmentioned`, `binContent-unreached`, `rowContent-unselected` |
| The same under a variation that `variations` does not list, so no universe is missing | `meaning-unlisted`, `binContent-unlisted`, `rowContent-unlisted` |
| `meaning` on `via k a` is `meaning a` added up over `𝕄 k`, in order | `transport-exact` |
| Renaming: `renameᵃ ρ a` means on `r` what `a` means on the row `r` reads | `meaning-rename` |
| Fills after any step are the fills of `a` over the rows of `𝕄 k` | `via-𝕄` |
| Two plain steps with the same effect have the same map, fills and cutflows | `same-𝕄`, `same-≋`, `same-≋ᶠ` |
| Transport of fills and cutflows along an arrow holds by definition; of bins, from `meaning-arr` | `transport-fills`, `transport-cutflow`, `transport-binState` |

**Renaming is not a step**, since it also changes the expressions under a loop, so it has one induction of its own (`meaning-rename`). Fills and bins follow from it. The cutflow theorem `rename-cutflow` is still proved by induction: the cutflow is an image of `meaning` only when the rows have distinct keys.

**Cutflow laws are for plain steps**, proved by one induction on the chain (`via-normalᶠ`).

**Not covered:** `HEP.Category.Effect` has effects more general than `𝕂` (a general `N`); only its simulation instance `Sim` is connected to `𝕄`, and only for plain steps.

## 4. Do the connectives of agda-reals help?

**What they are.** `Categories.Internal` is the logic of predicates in a category `𝒞` that is regular and extensive: a predicate on `X` is a subobject of `X`, with `∧`, `∨`, `∃`, and `∀`, `⇒` where they exist. Its newest parts are a proof language for the coherent fragment, and theories whose models are carried along functors. We depend on an older commit, from before the logic became its own folder, and use only the real numbers.

**Where they would apply: to values, not to steps.** The logic speaks of predicates on event data. That is the category `𝔼` of [`Categories.md`](Categories.md) §2.1. It says nothing about monoids, presheaves or effects, so it does not help to build §2.

**For exact numbers they add nothing yet.** Comparison of rationals is decidable, so a cut is a map to `Bool`, and the connectives on cuts are `andB`, `orB` and `notB`. For propositions about cuts, `𝒞` is `Setoids`, and there the logic agrees with Agda's own `×`, `⊎`, `Σ` and `Π` (`Internal.Instance.Setoids`). Using Agda directly says the same with less work.

**Three places where they would matter:**

1. **Real-valued data.** On the reals `x ≥ y` is not decidable, so a cut is *not* a map to `Bool`. It is a subobject, and "keep or drop" does not cover the whole space without more assumptions. An analysis of real-valued events needs predicates as subobjects.
2. **Another category of values.** With `𝔼` a parameter, an analysis could be read in quasi-Borel spaces ([`qbs`](../deps/qbs)), where the expected yield is an integral, and compared with what a sample estimates. `qbs` proves finite limits and colimits, but not that they make the category regular and extensive, so the logic cannot be used there today.
3. **Side conditions.** Some optimisations rest on entailments between cuts. Two leaves need no scratch if their cuts exclude each other, `c ∧ d ⊢ ⊥`. The check today is syntactic, and refuses `pt < 50` against `pt ≥ 50` unless one is written as the negation of the other. The coherent proof language is the right shape for such proofs, but a small decision procedure for comparisons with constants would serve analysts better.

**Decision.** Do not depend on the logic for this step. Keep the door open: `HEP.Semantics` should reach expressions only through `evalExpr`, so that `𝔼` can become a parameter. Take up item 1 or 2 when expected yields are wanted, and move the `agda-reals` submodule forward then.

What is worth taking from `agda-reals` now is the method: say what a thing is by a universal property, and let constructions be instances of it. §2 does this for analyses.

## 5. The plan

| Stage | Deliverable | Done when |
|---|---|---|
| **M0. Names** (done) | `tally` carries a name, `cut` supplies the printed cut, and `compile` refuses repeats in a channel | cutflow theorems hold with no condition on names, and `KeepsNames` is gone from them. Kernels print the same text |
| **M1. The setting** (done) | The sketch in the library: `CMon`, the free presheaf, `𝕂`, `𝕄`, `𝕆`, `meaning`. `Eval`, `Cutflow` and the core proved to be its images | the evaluators are connected to `meaning`, and nothing else has changed |
| **M2a. The syntax is the free presheaf** (done) | `Analysis` is defined as the terms of `HEP.Category.FreePresheaf` over the DSL's generators and leaves. `channel`, `guard`, `withSF`, `hist1D`, `tally`, `each` and `bind` become pattern synonyms for them | there is no second datatype of analyses, no proof has changed, and kernels print the same text |
| **M2b. Steps are the free category** (done) | `Step` is the category's chains, `via` is the action, and an arrow is one generator. `bind` with a renaming appears only when elaborating to the core. `embed` goes | transport along an arrow is naturality, with no induction on analyses |
| **M2c. Laws once** (done, with the exceptions of §3) | Transport, renaming and `via` from naturality. Fusing and commuting cuts and weights, from `𝕂`. The old theorems become corollaries, or go | no law of steps has more than one proof by induction on syntax |
| **M3. The definition** (done) | `meaning` is the specification. The bridge shrinks to the general effect `N` | [`Semantics.md`](Semantics.md) and `CLAUDE.md` name one definition; `rt-test` compares kernels with it |
| **M4. Cheap constructs** (done) | What differs between generators is said once for each, and everything else is uniform in them (done). `varsᵍ` proved complete (done); `do`-notation pipelines are syntax with a composition and laws (done); the folds that are left are `interpret` where that pays (done) | a new step needs only the clauses listed below, and none of them can be wrong unnoticed, except `slotsᵍ` (below) |

**M3 as built.**

- `HEP.Semantics.Specification` defines fills, bins and cutflows from `meaning`. What it needs (values of expressions, binning, the declared rows) moved out of the evaluators, so nothing it imports depends on `HEP.Backend.Eval` or `HEP.Backend.Cutflow`.
- **One behaviour changed:** `cutflowStream a []` is now the declared rows with zero counts (it was the empty list), so it agrees with the specification on every stream.
- The second translation (`Translate` and `Bridge.Instances`) is removed. `HEP.Semantics.Bridge` keeps only what relates the arrows of `Sim` to `𝕄`; the yields and variances of fills moved to `HEP.Semantics.Yields`, stated about `meaning`.
- `make rt-test` takes its expected values from the specification. The kernels and the values are byte for byte what they were.

**M4: the cost of a new construct.** A definition or proof that treats all generators alike now has four clauses (`empty`, `∥`, a leaf, a generator on an analysis), and what differs is said once for each generator.

- What the syntax says of a generator is in `HEP.DSL.Generators`: its channel path, the variations it uses and names, its scale-factor slots, how often it repeats a row (`kindᵍ`), its printing and its renaming. A leaf has the same kind of facts.
- What is proved of it is in `HEP.Semantics.Constructs`: each row is on its path; unused variations change nothing; `kindᵍ` is true; renaming commutes with `gen`; rescaling a slot scales weights once or not at all; the core runs its elaboration over the rows of `gen`.
- `Eval`, `Cutflow`, the path and fill analyses, the static audit and the rewrites are uniform in the generator. A cut that fails gives no rows, so `Cutflow` starts from the zero rows of `cutSites` and merges the body over the rows of `gen`.
- The guarantees about variations are proved of `meaning` itself (`HEP.Semantics.Meaning.Nominal`). `ValueAlg` and the theorems through it are gone.
- `varsᵍ` and `varsˡ` are complete: a variation that is not listed is not used (`usesᵍ-unlisted`, `selectsˡ-unlisted`, `observesˡ-unlisted`, on `uses-unlisted` for expressions). So under a variation that `variations a` does not list, the specification is nominal (`meaning-unlisted`, `binContent-unlisted`, `rowContent-unlisted`): no universe left out of `universes` would have given anything different.
- What is left of the folds is `AnalysisAlg`, with four fields, and functions with the same four cases. `HEP.Semantics.Core` still has inductions of its own where its theorems do not assume distinct keys.

**Pipelines (M4, built).** `GStep`, which chained functions `Analysis → Analysis`, is gone. A `do` block of `HEP.DSL.Surface` builds a `Pipeline` (`HEP.DSL.Step`): a chain of generators and records, where a record is an analysis put beside what follows (a cutflow row for `require`, a histogram for `fillHist`). It composes associatively, applies to any body, may change the schema (`letStep`, `alongStep`), and means the pair of §2.6 of [`Categories.md`](Categories.md). It is not normalised to that pair, which would copy the cuts in front of every record.

**Which functions on analyses are interpretations (M4, built).** A function with the four cases is `Extend.interpret` in a presheaf of commutative monoids exactly when `empty` goes to the unit, `∥` to a commutative operation, and each generator to a homomorphism, so that `act g empty` is the unit and `act g (a ∥ b)` is the sum. Over a free category nothing more is asked. An interpretation keeps the laws `≈ᵗ`, up to the equality of its monoid.

| Function | Interpretation? | As built |
|---|---|---|
| `meaning` | yes, bags of records | defined so |
| `cutSites`, `FillsOnce.paths` | yes, lists up to order, at a channel path | defined so (`HEP.DSL.PathFold`) |
| `fills h` | yes, flags under `∨`, at a channel path | defined so |
| the evaluator (`evalAlg`) | yes, fills up to order | kept: it computes, and is the image of `meaning` (`embeds`), which gives `≈ᵗ-≋` |
| the cutflow evaluator (`cutflowAlg`) | only with the declared rows beside the counts, and up to order | kept: an image of `meaning` where the keys are distinct (`cutflow-meaning`) |
| `observes`, `renameᵃ`, `rescale` | yes | kept: the laws of each would not be used (`meaning-rename` covers what a renaming means) |
| `slice` | into analyses up to `≈ᵗ`, argued and not proved | kept: `reaches` needs the syntax with the other steps removed |
| `selects`, `variations`, `slots`, `reapplied`, `labels` | no: `act g empty` is not the unit when `g` reads or applies something | kept |
| `leaves`, `loops` | no: a map of rows makes one leaf of several, and `loops` compares the two sides of `∥` | kept |
| `showAnalysis` | no: the text has an order | kept |
| `elaborate` | no: cutflow rows are numbered by position | kept |
| `fuseCuts`, `share`, `deadBranchElim` and their tests of syntax | no: they look at the syntax under a generator | kept |

### Adding a generator

A generator is a constructor of `Gen`. It needs the following, and coverage checking asks for each but the last two. Checked by adding one that gives a row twice, with two weights.

| Module | Clauses |
|---|---|
| `HEP.DSL.Generators` | `pathᵍ`, `usesᵍ`, `varsᵍ`, `usesᵍ-unlisted`, `slotsᵍ`, `rescaleᵍ`, `kindᵍ`, `plain?`, `headerᵍ`, `renameᵍ`, `renameᵍ-id`, `renameᵍ-∘`, `renameᵍ-path`, `renameᵍ-vars` |
| `HEP.Semantics.Generators` | `gen`: its meaning |
| `HEP.Core.Elaborate` | `elaborateᵍ` |
| `HEP.Semantics.Constructs` | `gen-path`, `gen-unused`, `gen-kind`, `gen-rename`, `gen-rescale`, `elaborate-gen` |
| `HEP.DSL.Analysis` | a pattern synonym, if wanted |
| `HEP.Transform.Optimize` | `pruned?`, only if an empty body removes it or it has expressions to simplify |

- A generator that is **plain** (a cut, weight or arrow) also needs a constructor of `Plainly`, and then the clauses `HEP.Semantics.Step` and `HEP.Semantics.Bridge` ask for.
- `varsᵍ` decides which universes run, and `usesᵍ-unlisted` checks that it lists every variation `usesᵍ` sees; `gen-unused` checks `usesᵍ` against `gen`. **Nothing checks that `slotsᵍ` reports a scale factor**: the meaning ignores slots, so a slot it omits is not one, as far as the duplicate check knows. (`gen-rescale` only checks that `rescaleᵍ` changes no other slot's weight.)
- If the core cannot express the generator, `HEP.Core.Program`, the lowering and its proofs change too.

### Adding a leaf

| Module | Clauses |
|---|---|
| `HEP.DSL.Generators` | `histNameˡ`, `rowNamesˡ`, `selectsˡ`, `observesˡ`, `varsˡ`, `selectsˡ-unlisted`, `observesˡ-unlisted`, `showˡ`, `renameˡ`, `renameˡ-id`, `renameˡ-∘`, `renameˡ-rows`, `renameˡ-vars` |
| `HEP.Semantics.Output` | `payloadˡ`: its meaning |
| `HEP.Core.Elaborate` | `elaborateˡ` |
| `HEP.Semantics.Constructs` | `payload-hists`, `payload-rows`, `payload-unused`, `payload-blind`, `payload-rename`, `elaborate-leaf` |
| `HEP.Transform.Optimize` | `simplified?` |

This is for a leaf that records fills and ticks. A new kind of record is a new constructor of `Payload`, and a new output: everything that reads records changes. A leaf fills at most one histogram (`histNameˡ`).

**Then transport and the laws of `∥` hold for the new construct at once.** `select` is the first to use this: it is an `arr` on collections, with weights.

**The categorical definition comes first, and the DSL is notation for it**, as in `agda-mlir`, where programs are the morphisms of a free category and the surface syntax only builds them. This replaces an earlier decision to keep `Analysis` as its own datatype.

In M2, kernels print the same text as before, byte for byte. Scale-factor slots stay on the generator `weigh`, and the meaning ignores them.

## 6. What to watch

- **The guarantees about variations** are proved of `meaning` (`HEP.Semantics.Meaning.Nominal`), and rest on `gen-unused`; that `universes` misses none rests also on `usesᵍ-unlisted`.
- **`make rt-test` runs the specification**, computing each event's bag once per universe.
- **Checks on syntax stay.** `needScratch`, scale-factor slots and which variation reaches what are about programs, not meanings ([`Categories.md`](Categories.md) §5).
- **Checking cost.** Keep `meaning` opaque, and reason by its equations.
- **Cost is invisible here.** Binding a value and copying its expression have the same meaning. That kernels compute it once is a property of the lowering.
- **The general effect `N`** stays in `HEP.Category.Effect`. `𝕂` fixes simulation: a weight and a universe. Making `𝕂` a parameter would give data and simulation from one definition. The free presheaf already allows it.

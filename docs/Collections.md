# Collections as values: the design

**Status: accepted 2026-12-23; stage 1 is built, stages 2 to 5 are not.** The recommendations of §6 are adopted. It is step 4 of the [roadmap](roadmap.md), and starts with selecting and calibrating one collection. Stage 1 is `HEP.DSL.Collection` and `HEP.Semantics.Collection` ([`Semantics.md`](Semantics.md), "Collections as values"). The marks below are as they were for the design, so **[checked]** and **[tested]** refer to the sketch.

An analyst should define "good jets" once and use them in several analyses: count them, sum over them, loop over them, take the leading one. Today a fold or a `forEach` runs on an input collection only, so each use repeats the cut and the calibration.

**Recommendation.** A good-jets definition is a value `Coll Γ gs`: a source collection, one cut and a tuple of computed fields. It is a pure map. Folds and loops over it are *derived*: they expand to the syntax of today. So the first stage needs no new generator, and no change to the core, the lowering or their proofs. The second stage lets an arrow `Γ ⇒ Δ` hold such a value, so that an existing analysis runs on good jets unchanged.

Claims are marked:

- **[checked]** proved or computed in the sketch (§7), an Agda module over today's library with `--without-K --safe` and no postulates;
- **[tested]** compiled and compared with the specification on the events of `make rt-test`;
- **[argued]** follows from the code or the laws, but not checked;
- **[guess]**.

## 1. What an analyst writes

Over `Jets`: `met`, `jets` (`pt`, `btag`), `pass_trig`. The surface names are proposals; the sketch has the same constructs with plainer ones.

**Define, count, sum, take the leading one, loop.**

```agda
pt′ : Expr (inner JetFields Jets) num
pt′ = varied 1 (# "pt") (mul (# "pt") (lit (dec 125 2)))     -- the calibration, and its shift

goodJets : Coll Jets (("pt" , num) ∷ ("btag" , bool) ∷ ("sf" , num) ∷ [])
goodJets = select "jets" (ge pt′ (litN 40))
             (  "pt"   ≔ pt′
              ⨾ "btag" ≔ # "btag"
              ⨾ "sf"   ≔ ite (# "btag") (lit (dec 5 1)) (litN 2)
              ⨾ done)

nGood = countIn goodJets
htGood = sumIn goodJets (# "pt")

analysis =
    when (ge nGood (litN 2)) (hist1D "ht" htAxis htGood)
  ∥ forEachIn goodJets (hist1D "pt" htAxis (# "pt"))
```

*Meaning:* `goodJets` is the list of jets whose calibrated `pt` is at least 40, with three new fields. In variation 1 it can be a longer list. `"pt"` after the definition is the calibrated one, and the raw one is out of reach.

**A definition from a definition.**

```agda
goodB : Coll Jets (("pt" , num) ∷ [])
goodB = refine goodJets (# "btag") ("pt" ≔ # "pt" ⨾ done)
```

*Meaning:* the tagged ones among the good jets. It is one loop over the input jets with one cut, not two.

**An existing analysis on the good jets** (stage 2).

```agda
onGood : Jets ⇒ Jets
onGood = # "met" ∷ᵉ select "jets" … ∷ᶜ # "pass_trig" ∷ᵉ []

along onGood jetAnalysis
```

*Meaning:* `jetAnalysis` on the event in which `jets` are the good ones. `jetAnalysis` is not edited.

A cut that depends on the event, say `pt > HT / 4`, binds `HT` first (`letˢ`) and defines the collection over the larger schema. This is forced, and is not a new rule: an object expression has the type `Expr (inner fs Γ) τ`, `inner` has no collections, so it cannot contain a fold.

## 2. The construct

### What it is

A selection of a collection is an arrow of the category of records and pure maps (𝔼 of [`Categories.md`](Categories.md)): it reads a row and computes a list. It has no weights and no filter on the event. Of the three kinds of construct (§3 there) it is a **pure map**. It enters an analysis in two ways:

| Use | What it is | New generator? |
|---|---|---|
| Directly, in a fold or a loop | A derived form over today's syntax | No |
| As an entry of `Γ ⇒ Δ`, with `along` and pipelines | A richer arrow under `arrᵍ` | No, `arrᵍ` is already there |

```agda
data Coll (Γ : Schema) : Fields → Set where
  whole  : Ref Γ (objs fs) → Coll Γ fs
  selectRef : Ref Γ (objs fs) → Expr (inner fs Γ) bool → Exprs (inner fs Γ) gs → Coll Γ gs

select : (name : String) → …   -- `selectRef`, by the source's name; `from` is `whole`

refine : Coll Γ fs → Expr (inner fs Γ) bool → Exprs (inner fs Γ) gs → Coll Γ gs
foldᶜ  : Coll Γ gs → Exprs (inner gs Γ) I → Fold I τ → Expr Γ τ
forEachIn : Coll Γ gs → Analysis (inner gs Γ) → Analysis Γ
```

`refine` is a function, not a constructor: selections compose into one, so `selectRef` is a normal form. `whole` is kept apart from `selectRef c (litB true) …`, which means the same, so that existing arrows print the kernels they print now.

`foldᶜ` and `forEachIn` take any fold and any analysis:

- `foldᶜ (selectRef c k es) items f` folds over `c`, with `items` read through `es`, and with the *step* of `f` guarded: `ite keep new old` on each component of the state. `Fold.prefilter` and `Fold.premap` do this today.
- `forEachIn (selectRef c k es) a` is `each c done (guard k (bind es a))`, with `a` moved by a renaming.

### Meaning

```agda
elems : Universe → Row Γ → Coll Γ gs → List (ORow gs)
elems u r (whole c)       = lookupRow r c
elems u r (selectRef c k es) = map (λ o → evalExprs u (innerRow o r) es)
                                (filterᵇ (λ o → evalExpr u (innerRow o r) k) (lookupRow r c))
```

The universe is an argument, so a variation in the cut changes *which* objects there are, and one in a field changes their values.

### "Bind, never substitute"

[`Categories.md`](Categories.md) warns against substituting a definition into a fold's body, because an event-level definition may hold a fold and there is no place for it there. That rule stands. A field of a selection is an *object-level* expression and never holds a fold, so substituting it into another object-level expression is always possible **[checked]** (`sub-eval`). In a loop nothing is substituted: the fields are bound once per object, by the `bind` of today. In a fold they are substituted, since items and steps have nowhere to bind; the common subexpressions are found again when lowering (§3b).

### Laws

| Law | Statement | Status |
|---|---|---|
| Identity | `elems (selectRef c true (all fields)) = elems (whole c)` | new, **[checked]** `select-id` |
| Fusion of selections (law 6, no weights) | `elems (refine C k f) = map f (filter k (elems C))` | new, **[checked]** `select-fuse` |
| Fold | `foldᶜ C items f` = `f` run on `map items (elems C)`: every fold, tuple state and universe | new, **[checked]** `foldᶜ-eval` |
| Loop over a selection = loop, then cut (law 7, no weights) | `meaning u (forEachIn C a) w r ≡ concatMap (λ o → meaning u a w (innerRow o r)) (elems u r C)`, the same list in the same order | new, **[checked]** `forEachIn-meaning` |
| Renaming | `elems` of a renamed collection reads the renamed row | new, **[checked]** `elems-rename` |
| Transport | `along f a` at `r` is `a` at `⟦ f ⟧ r` | `meaning-arr`, once arrows have the new entry |
| Identity and associativity of steps, `via` over `∥` | | from `𝕄` being a functor, unchanged |
| A variation that `f` does not mention does not change it | | new clause of a known lemma, **[argued]** |
| Elaboration removes the construct | §3c | new, **[checked]** `elaborate-arrow` |

## 3. Decisions

### a. Weights of objects

[`Categories.md`](Categories.md) §2.3: the weights of a *joint* selection multiply into the event, and those of a loop do not. Both are wanted. A cut on the number of good jets needs the product of the factors of all jets; a plot of jet `pt` with one entry per jet may want only that jet's.

| Alternative | For | Against |
|---|---|---|
| A weight inside `Coll`, multiplied in when used | Short | Which of the two is meant depends on the use, silently. A fold has nowhere to put a weight |
| **A factor is a plain field; the analyst says where it multiplies** | Nothing is implicit, and it works today | One line more |
| No factors in version 1 | Smallest | They can be written anyway |

**Recommended: the second.** `Coll` carries no weight. `"sf"` is a field like any other, and one of two things is written:

```agda
forEachIn goodJets (withSF 4 (# "sf") …)             -- apart: this jet's own factor
via (weighAll 4 goodJets (# "sf")) …                 -- joint: the product, on the event
```

On an event with good jets of factors 0.5 and 2, the first fills with weights 0.5 and 2, and the second fills everything with 1 **[checked]**. `weighAll s C w` is `weighˢ` of a fold, so it needs nothing new, and its factor is the product over `elems C` **[checked]** (`weighAll-factor`).

Three facts behind this:

- *Joint selection is a weight and then an arrow.* For simulation, `sel` of `HEP.Category.Effect` is exactly the product of the weights over the **source**, with the filtered, mapped list **[checked]** (`sel-weigh-arr`). So a later `selectˢ s w C`, which does both, is `weighˢ` then `arrˢ`, and needs no generator.
- *Objects that fail may have weights* (an inefficiency factor). The product must then run over the source, before the selection hides it. `weighAll` over `goodJets` leaves them out, so it takes the source for that: `weighAll s (from "jets") (ite keep sf ineff)` **[checked]** on an example. The documentation must say this.
- *Weights of two selections in a row fuse* into one product, where a dropped object keeps its first weight and has no second **[checked]** (`weights-fuse`). This needs multiplication to commute.

**Slots.** A slot is counted once per *application*, not once per object: the product is one factor of the event. This keeps today's theorem that rescaling a slot scales a fill once or not at all; counted per object it would scale by the `n`th power. The existing check then works unchanged **[checked]**: joint and then apart with one slot is refused, and side by side is accepted. It has two limits:

- It is strict: one slot on the light jets and then on the tagged jets is refused, though no jet is weighed twice **[checked]**. Use one product with an `ite`, or two slots.
- It does not see the *field* `"sf"` used under two slots **[checked]**. This is true of any column today.

### b. Kernels

| | Virtual (recommended) | Materialised |
|---|---|---|
| What is stored | Nothing: each use loops over the input objects | A filtered list per event and universe |
| Count, sum | Guarded step | Length; plain step |
| Leading, any fold | Guarded step on each state component | Plain step |
| `each` | A mask on the fills, as `guard` does | Loop over the list |
| Batched | One loop per lane, as now | A list per lane, of different lengths |
| Variations | Another mask | Another list, with its own offsets |
| New operations | None | Allocate, append, load; their model and proofs |

**Recommended: virtual.** A test analysis with eleven uses of `goodJets` and `goodB`, with a variation in the cut, compiles with today's compiler and matches the specification in every cell, scalar, batched and in parts **[tested]**.

*Repeated work.* Within one loop, CSE finds the shared parts: counting the good jets loads `pt`, compares once, and selects. The same fold used twice is one loop. In the test, each universe has four fold loops and five `each` loops: the count and the sum are each used twice and computed once, and different loops each compute the cut again. So the cost is one cut and calibration per *loop*, not per use. With a cut and a multiplication that is cheap **[argued]**; whether it still is with `ΔR` or a calibration map is a **[guess]**, and stage 4 measures it.

Two costs to know about:

- Substituting is exponential in the worst case: if each definition in a chain reads the previous field twice, the expression doubles at each step, before CSE **[argued]**. Chains are short, so version 1 accepts it. The cure is binding inside fold bodies, in the core.
- The fields of objects that fail are still computed. That is harmless with today's operations, and stays right with division if a division by zero cannot trap and its result is dropped by the mask. The step that adds division must check this.

Materialising can come later as an optimisation of the lowering, with the same meaning. Nothing here prevents it.

### c. Does the core change?

**No. This was the key question, and it is settled.** The construct can be elaborated away, for every program:

```agda
elaborate-arrow : ∀ u (r : Row Γ) (f : Γ ⇒ᶜ Δ) w (p : Program Δ)
                → run u r w (define (valuesOfᶜ f) (actᵖ (sourcesOf f) p))
                  ≡ run u (⟦ f ⟧ᶜ⇒ u r) w p
```

**[checked]** It says: moving a core program along an arrow with selections gives a program of today's `Program`, which emits the same records in the same order. The other questions follow:

| Question | Answer |
|---|---|
| A fold step guarded by `ite`, in today's `Expr`? | Yes: `ite` exists at every scalar type, and the state is a tuple of scalars |
| Tuple states? | Yes, one `ite` per component, all reading the old state |
| Arbitrary start and step? | Yes. The start is untouched |
| Definitions from definitions? | Yes, by `refine`, which gives a `select` |
| Variations in the cut? | Yes: the statements hold for each universe, and `resolve` specialises the cut like any other expression |
| Folds inside an `each` over a selection? | They cannot occur (`inner` has no collections) |

So `Program`, the model of the operations, the lowering and their proofs stay as they are.

**What does not work: a neutral contribution in the items.** It is tempting to leave the step alone and give the objects that fail a zero. It is right for `sum` and wrong in general **[checked]**:

- `count` does not read its items. On three jets of which one is good it gives 3 whatever they are.
- `leading` with key and value 0 for the failing jets returns 0 when no jet is good, and not the default, -1.

The step must be guarded, not the items.

### d. Cutflow rows

| Alternative | For | Against |
|---|---|---|
| Each use records a row for the object cut | Nothing to write | The same row several times. `compile` refuses two rows of one name in a channel, so the second use would not compile |
| Rows named after the use | Compiles | Many rows with the same numbers |
| **Object cuts are silent; counting is an observation, written once** | One row, where the analyst puts it | Easy to forget |

**Recommended: the third.** It is also what the construct says: a pure map records nothing.

```agda
countObjects "good jets" goodJets        -- each jet: passed or failed
```

It is `each` over the source with a `tally`, so it needs nothing new, and gives one row that counts objects, with one copy per variation **[checked]**, **[tested]**. In a pipeline it is recorded once, before the uses. The name is given, not printed from the cut. Written twice in one channel it is refused, as cuts are **[checked]**.

The row of a `refine`d definition counts from the *source*. A row relative to the previous definition is `forEachIn previous (tally name k)`, by the same means.

### e. Scope

Out of the first version, and what keeps each possible:

| Left out | What it needs, and why the design allows it |
|---|---|
| Overlap removal | A cut that folds over another collection: `inner` must keep collections in scope. `Coll` does not change, its `keep` only gets richer |
| Pairs | A source that is not a column: a third constructor of `Coll`. Its uses go through `elems`, so the laws keep their form |
| Nested collections | Collection-valued fields. The core and the kernels need nested offsets |
| Sorting, the `n`th object | The leading few are folds with a larger state. Sorting needs storage, so a materialised list |
| Records | Grouping of fields. Independent of this |
| Options ("the leading jet, if any") | A typed result. `leading` keeps its default value until then |
| Weights in the definition | §3a |

Overlap removal and pairs also break the argument of §2 that object-level expressions are fold-free. Substitution then needs care, or the core needs binding in fold bodies. That is the main unknown of stage 5.

## 4. Two costs of arrows (stage 2)

Both come from today's treatment of arrows, not from collections, but good jets make them visible.

- **A variation in an arrow counts as reaching everything behind it.** Behind an arrow that computes a varied `HT`, a histogram of `met` counts as reached **[checked]**, so its shifted copy is computed for nothing. It is sound. Used directly (stage 1) the reach is exact: the variation in `goodJets` does not reach `met` **[checked]**. A finer rule is stage 4.
- **An arrow binds all its scalar columns**, also those it only passes on, and every loop takes them as operands. Passing plain columns on as references would be better, but changes the text of the kernels of existing arrows.

## 5. Order of work

Each stage ends with `make check` and `make rt-test` passing.

**Stage 1. Values, folds and loops.** ✅ Built. Useful alone: it covers the use case. Built as described, with these names: the constructor is `selectRef` and `select` takes the source's name; the loop is `forEachIn`; the fold `product` is in `HEP.DSL.Fold`. The test analysis in `rt-test` is `good`.
- *Deliverable:* `Coll`, `select`, `refine`, `countIn`, `sumIn`, `leadingIn`, `foldᶜ`, `forEachIn`, `countObjects`, `weighAll`; their laws; an example with good jets and a scale factor.
- *Files:* new `HEP/DSL/Collection.agda` and `HEP/Semantics/Collection.agda`; exports in `HEP.agda`; new `test/CollectionTests.agda`; one new analysis in `exe/Emit.agda` and `runtime/test_kernel.c`; `Semantics.md`, `Categories.md`.
- *Done when:* the laws of §2 are in the library, the counterexamples of §3c are tests, and the example is in `rt-test`.
- *Risks:* low, since the sketch has all of it. Error messages and inference: `inner fs Γ` does not determine `Γ`, so a shared expression such as `pt′` needs a written type.

**Stage 2. Selections in arrows.**
- *Deliverable:* `_∷ᶜ_` takes a `Coll`. `along`, `arrˢ` and pipelines work with it; `letCollˢ` adds a selection beside the columns that are there.
- *Order:* the meaning of arrows; `meaning-arr` and the laws of steps; the agreement of the evaluators; elaboration by `actᵖ`; the plan proofs; `rt-test`.
- *Files:* `DSL/{Arrow,Generators,Step}`, `Semantics/{Arrow,Constructs,Unused,Expr}`, `Core/Elaborate`, `Backend/PlanProofs`, `RenameTests`, `TransportTests`, `exe/Emit.agda`. Not `Core/Program` nor `MLIR/*`.
- *Done when:* `jetAnalysis` runs on good jets unedited, in `rt-test`, and the kernels of existing arrows print the same text.
- *Risks:* medium. Composition of arrows must act on selections; with the action on expressions of the sketch (`act-eval`) this should be routine **[argued]**. Proofs may be slow to check.

**Stage 3. Joint selections and counted definitions as one step.**
- *Deliverable:* `selectˢ s w C` (weigh over the source, then select) and a counted form for pipelines, with law 6 with weights and law 7 for steps without them.
- *Files:* `DSL/Step`, `Semantics/{Step,Collection}`, tests.
- *Done when:* joint and apart have different names and a test that they differ.
- *Risks:* low for the proofs (`weights-fuse`, `sel-weigh-arr`). The rules on slots must be explained well.

**Stage 4. Cost.** Only if measured to matter.
- *Deliverable:* a finer rule for what a variation in an arrow reaches; plain columns passed as references; a measurement of recomputed cuts.
- *Files:* `DSL/Uses`, `Core/Elaborate`, `Backend/PlanProofs`.
- *Done when:* `met` behind `onGood` has no shifted copy, with the proof that nothing is missed.
- *Risks:* the proof that skipped copies equal the nominal is delicate.

**Stage 5. Collections in scope inside loops:** overlap removal, then pairs. It changes `inner`, the core and the kernels, and needs its own design.

## 6. Questions for the maintainer

All four were answered as recommended.

1. **Are explicit factors right for version 1?** A scale factor is a field, and the analyst writes joint or apart. *Recommended: yes.*
2. **Are object cuts silent in cutflows, with one `countObjects` where wanted?** *Recommended: yes.* The alternative is to require a name in each definition.
3. **Is stage 1 to be released before stage 2?** For a time there would be `goodJets` for direct use, and no way to run an existing analysis on them. *Recommended: yes.* It is useful, and stage 2 reuses all of it.
4. **May the kernels of existing arrows change text** so that plain columns are passed as references? *Recommended: not in stage 2*, so that its diff shows that nothing else moved; then in stage 4.

## 7. The sketch

Three modules (about 1000 lines), which import the library and change nothing in it. They were written in a scratch directory and are not in the repository. Stage 1 started from them; the arrows with selections in `Collections` are still only there.

| Module | Contents |
|---|---|
| `Collections` | `Coll`, `elems`, `refine`, `foldᶜ`, `eachᶜ`, arrows with selections `_⇒ᶜ_`, `actᵖ`, and the laws of §2 and §3c |
| `Weights` | `weighAll`, `weighAll-factor`, `weights-fuse`, `sel-weigh-arr` |
| `JetsSketch` | The examples of §1 over `Jets`, and every example and counterexample above, by evaluation |

For the compiled test, a copy of `exe/Emit.agda` had one jet analysis replaced by one built from `goodJets` and `goodB`: nominal and one variation, 1320 histogram cells and 24 cutflow cells. It ran through the pipeline of `make rt-test`. It tests direct use (stage 1) only: selections in arrows are proved down to the core program, and have not been compiled.

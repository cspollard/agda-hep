# Phase D design: one fold, over events and over objects

Steps D0 to D3 are built (§5 says what differs from the sketches). The rest is a proposal, and its code sketches are not checked by Agda. What remains is scheduled in [`roadmap.md`](roadmap.md), "Next steps": the algebra of analyses ([`Categories.md`](Categories.md)), then usability and performance, come before D4, and D4 is split into numbers (D4a) and the rest (D4b). Parts of D4b and D5 (`filter`, several collections at once) are now the roadmap's step 4.

## 1. The idea

An analysis is a fold over independent, identically distributed events. Each event contributes an element of a commutative monoid, and the result is the sum:

```
run a events = ⨁ (map ⟦ a ⟧ events)
```

A sum over the jets of one event is the same thing one level down. Histograms, cutflows, channels, `count`, `max` and feature collection should all be instances, so that chunking, merging, parallel execution and the lowering are each dealt with once.

**Two folds, not to be confused.** `AnalysisAlg` / `foldAnalysis` is a fold over the *syntax*, used to interpret a program. This document is mostly about folds over *data*.

### Where the code stood before D0

The structure is there but is hard to see:

| Today | As a fold |
|---|---|
| `evalStream = concatMap evalEvent` | the sum over events, in the free monoid of fills |
| `observe f` | a homomorphism out of that monoid: bin contents |
| `a ∥ b`, `empty` | `⊕` and the unit |
| `when p a` | `a` or the unit |
| `withSF k w a` | scales what `a` contributes |
| `channel s a` | extends the key |
| `hist1D` | a leaf: key from binning, value `(w, w², w·x)` |
| `cutflowAlg` | a second algebra that emits `(passN, failN, passW, failW)` at each cut |
| variations | a product of copies of the output, one per universe |

`hist1D` is the only leaf the syntax offers, the cutflow has its own interpreter and its own lowering, and `Category.Moore` / `Category.Fold` are barely connected (`Moore` appears in `evalMoore-correct`, `Fold` not at all).

## 2. Categorical grounding

The categories state the laws; they do not add machinery to the code. Laws are small records over `≡`, and a separate module may show that they are the usual categorical structures.

**Folds over the program.** A program is an initial algebra and an interpreter is a catamorphism.

- *Fusion*: a property preserved at every constructor holds of every interpreter's result.
- *Pairing*: two folds are one fold into a product, which is why histograms and cutflows can share a pass.
- *Binding*: once `for` binds objects, the initial algebra is indexed by the objects in scope.

**Folds over the data.**

- Events are a bag, and bags are the free commutative monoid. A reducer says what one item contributes, and the fold is then determined. Chunking, merging and independence of event order follow once for all reducers. Without quotients, a bag is a list and the order law is invariance under permutation.
- Nested folds flatten: summing per event and then per jet is summing over all jets. The analogue for pairs says when loops may be swapped.
- A list of lists is its shape (the offsets) and its contents (the flat values). This is the container view of jagged data, and it states the columnar lemmas.

**Weights.** `scale` needs more than a commutative monoid. Each reducer carries an action of the weights (a multiplicative monoid) on its states, by monoid homomorphisms: `w · (a ⊕ b) = w·a ⊕ w·b`, `w · ε = ε`, `1 · a = a`, `v · (w · a) = (v w) · a`. For moments `(sumw, sumw2, sumwx)` the action of `s` multiplies `sumw2` by `s²`. Raw event counts and `max` take the trivial action.

**The simple API.** `hist1D`, `channel`, `when` and `withSF` stay as ordinary names for core terms, so a user never has to mention a monoid. A new summary is a new reducer with its law proofs.

## 3. Core (proposed)

A **reducer** is a commutative monoid with a weight action, together with how one item enters it. Moments, counts, `sum`, `max` and `collect` are reducers. An output is a map from keys (channel, name, bin, variation) to reducer states.

```agda
-- what an analysis does
data Prog (Γ : Schema) (Δ : Objects) : Set where
  ε     : Prog Γ Δ
  _⊕_   : Prog Γ Δ → Prog Γ Δ → Prog Γ Δ
  label : String → Prog Γ Δ → Prog Γ Δ
  guard : Expr Γ Δ bool → Prog Γ Δ → Prog Γ Δ
  scale : ℕ → Expr Γ Δ num → Prog Γ Δ → Prog Γ Δ
  emit  : (r : Reducer) → String → Args r Γ Δ → Prog Γ Δ
  for   : (c : Coll Γ Δ) → Prog Γ (Δ ▷ Obj c) → Prog Γ Δ

-- and, inside expressions, the same fold with a value as its result
  reduce : (m : Monoid τ) → (c : Coll Γ Δ) → Expr Γ (Δ ▷ Obj c) τ → Expr Γ Δ τ
```

`Δ` lists the objects currently bound. It is a list from the start, so that pairs and cross-collection cuts fit later without a redesign.

Today's constructs become derived forms:

- `channel`, `when`, `withSF` are `label`, `guard`, `scale`.
- `branch p a b` is `guard p a ⊕ guard (not p) b`.
- `hist1D` is `emit moments` with a binned key.
- A cutflow is a program transformation that adds an `emit counts` beside each `guard`, not a separate interpreter. `cutflow-sites` and `cutflow-unselected` should then follow from general facts.

Caveats:

- Not every summary is a commutative monoid. Exact quantiles are not, and "first wins" tie-breaking in `argmin` is associative but not commutative. Reducers that depend on order need to say so.
- `f64` addition is not associative. The laws are about exact arithmetic, as now.
- Whether cutflows really fall out of `guard` this cleanly (in particular the `failW` of nested cuts) has to be shown by the refactor.

## 4. Jets

**Meaning:** each event has a list of jets. `for` and `reduce` fold over that list.

**Storage:** ragged arrays, that is, one flat array per field and an offsets array with `nEvents + 1` entries.

| Layer | Jets are | Checked by |
|---|---|---|
| Specification | a list per event | definition |
| Columnar model (Agda) | values and offsets | **proof** against the specification |
| Kernel term and its model (Agda) | loops over `offsets[i] .. offsets[i+1]` | **proof** against the columnar model |
| MLIR text and toolchain | the same loops | testing (`rt-test`) |

First lemmas: splitting a flattened list by the original lengths gives the original lists back, and folding over slice `i` of the flat array equals folding over list `i`. A proof cannot check the offsets a C caller passes in; valid offsets are a precondition.

We do not need NESL-style flattening: the inner loops stay.

**No separate loop language.** D1 was to define one, but `agda-mlir` already is one: a kernel body is a term of a free category over `ΣHEP`, which has a meaning in any model of the operations, and code generation and CSE are proved to preserve it. D1 therefore gives `ΣHEP` a reference model and proves the theorem about that. Jets need an inner loop over data-dependent bounds, which `agda-mlir`'s `for` (static counts) does not give; D2 has to add it.

**Numbers.** Physics queries need subtraction, division, square roots and trigonometry, which `ℚ` cannot express. Make the numeric operations abstract, so proofs hold for any interpretation and tests use floating point.

**Variations** stay as `varied`. A shifted jet energy is seen by every filter and reducer that reads it. The dependence theorems need extending to `for` and `reduce`.

## 5. Order of work

| Step | Deliverable | Done when |
|---|---|---|
| D0 | Reducer core for the current scalar language; histograms and cutflows as reducers | existing tests and `rt-test` expected values unchanged |
| D1 | Proved lowering for D0 | lowering theorem about the term the kernels are printed from |
| D2 | One collection, a general fold over it | columnar proofs; `rt-test` with ragged input |
| D3 | `for`: per-object histograms, cuts and scale factors; variations | dependence theorems cover it |
| D4a | numeric operations (`sub`, `div`, `sqrt`, …) over an abstract interface | invariant mass of a fixed pair is expressible |
| D4b | `filter`, `argmin` and other named folds (`any`, `all`, `max` and leading object exist since D2) | |
| D5 | Several bound objects: pairs, triples, cross-collection cuts, merged collections | benchmark queries Q1–Q8 expressible and tested |

D0 comes first because jets would otherwise be built twice, once beside `hist1D` and once beside the cutflow. It touches most proofs and the whole lowering, and it changes no behaviour, so the current tests check it.

The benchmark is the ADL functionality benchmark as used by [Graur et al.](https://arxiv.org/pdf/2104.12615): four of its eight queries need combinations of objects or cuts across collections.

### D0 as built

| Piece | Where |
|---|---|
| Reducers, their laws, chunking and order independence | `HEP.Core.Reducer` |
| Core program, its one evaluator, reading outputs | `HEP.Core.Program` |
| `Analysis` into the core, the cutflow as extra emissions | `HEP.Core.Elaborate` |
| Agreement with `Eval` and `Cutflow`, merging, rewrites | `HEP.Semantics.Core` |
| One lowering fold for both outputs | `HEP.MLIR.LowerAnalysis` |

The cutflow does fall out: one `put counts` beside each cut, and `core-rows` proves that row `k` gets line `k` of the cutflow evaluator.

Differences from the sketch in §3:

- `Analysis` stays as the language users write, and is elaborated into the core. `Eval` and `Cutflow` stay as the specification (since [M3](Meaning.md) the specification is `HEP.Semantics.Specification`, and they are proved equal to it). So `Static`, the rewrites and the printer are unchanged.
- There is no `label`: elaboration puts the channel path into the output's site. There is no `Δ`; D3 adds `for`, as `forObjects` in the core and `each` in the DSL.
- A `branch` records one cut, so it becomes one `put counts` and two `onlyIf`s, not two `when`s.
- The kinds of output are a closed type, `Summary`. A new one needs a constructor, a reducer with its proofs and a lowering case. User-defined reducers, and a lowering that needs no new case, are still to do.
- Kernels skip variations using `reaches` and `selects` on the `Analysis`, as before.

### D1 as built

| Piece | Where |
|---|---|
| A reference model of every operation in `ΣHEP` | `HEP.MLIR.Model` |
| Expressions and one core program, lowered, add what the core emits | `HEP.MLIR.Correct` |
| The loop, `finalize`, and the printed SSA body | `HEP.MLIR.Kernel` |
| Slots are distinct, and the copied slots are the unfilled ones | `HEP.Backend.PlanProofs` |

The result (`kernel-bin`, `kernel-cut`): run the body over any list of iterations from zeroed buffers, then finalize. In every universe of the plan, every bin of every histogram and every cutflow row then holds what the core says for those events, which by `HEP.Semantics.Core` is what `Eval` and `Cutflow` say. It holds for the scalar and every batched width. `printed-correct` says the CSE'd SSA body that is printed means the same as the term.

Assumed (`test/KernelTests.agda` meets these for the toy demo):

- the column arrays hold the events (`Stores`);
- every histogram has at least one bin (`NonEmptyAxes`); the lowering emits nothing for an empty axis.

Not proved, only tested by `rt-test`:

- that MLIR does what the model says: the text of each operation, the wrapper `func` with its `scf.for`, and the `finalize` loops (the model has these as a fold and a copy);
- floating point (the model is exact), and that indices are in bounds;
- the per-event scratch ([`backends.md`](backends.md)): allocating and zeroing it, counting iterations, and passing it on.

That a harness may run batched and scalar kernels in turn on the same buffers is proved (`kernel-bin-split`).

The proof work turned up one bug: for nested or empty channel names the plan could name a histogram differently from `Eval`, so its index was wrong. The plan now takes histogram names from the core program.

### D2 as built

| Piece | Where |
|---|---|
| Collection columns, `fold`, and `sumOver`, `countOf`, `maxOver`, `anyOf`, `allOf`, `leadingOf`, `foldOver` | `HEP.DSL.Types`, `HEP.DSL.Analysis` |
| Algebras of `X ↦ 1 + X × A` and their laws | `HEP.Core.Algebra` |
| Folds as values, their combinators, and `over` | `HEP.DSL.Fold` |
| Meaning: `cata` of the algebra the syntax denotes, over the event's list | `HEP.Backend.Eval` |
| What each combinator denotes | `HEP.Semantics.Fold` |
| Ragged arrays; slicing a flattened list gives the list back | `HEP.Core.Ragged` |
| `varied` decided in the syntax, for the loop | `HEP.Core.Resolve` |
| The `foldOver` operation, its parts' lowering, the loop printer | `HEP.MLIR.Sig`, `HEP.MLIR.Body` |
| Model and proofs | `HEP.MLIR.Model`, `HEP.MLIR.Correct` |
| Example | `HEP.Examples.Jets` |

**The fold.** `fold c items start step out` is the one way to consume a collection. Each object is mapped to a tuple of `items`, which read its fields and the event's scalars. The state is a tuple that starts at `start`; `step` computes the new state from the old state and the items; `result` is an expression read from the final state. So it is `cata` for the list functor, after a map. `sum` is not a constructor: it is a `Fold` with one number of state, and `run-sum` says it denotes the reduction in `sumℚ`.

**Folds as values.** A `Fold I τ` is the same data without a collection, and combines as in Haskell's `foldl`: `map`, `pure`, `zipWith`, `premap`, `prefilter`. Each is a substitution on the syntax, so the backend still sees one `fold`, and `run-map` and its companions say what each denotes. `run-over` carries those to the expression.

The laws in `HEP.Core.Algebra` are: fusion, fusion with a map, pairing (two folds are one), continuation across concatenation, and independence of object order when two steps commute. A fold in general depends on the order, which is that of the arrays.

The kernel theorem of D1 covers every fold. It assumes each collection's arrays hold the events (`Stores.storesObjs`); `test/KernelTests.agda` shows that offsets and flat arrays built from any list of jet events do. `turn-correct` says one turn of the printed loop is one step of the algebra, and `loop-body-correct` gets the whole loop from it by `fusion`.

Differences from the sketches in §3 and §4:

- There is no `Δ` of bound objects. Items read the object and the event's scalars, so folds do not nest. D5 will need more.
- There is no separate columnar specification: the model reads the arrays, and `Stores` relates them to the lists.
- A collection is a column of the schema, so existing schemas are unchanged.
- The loop is one operation of `ΣHEP` whose printed form is an `scf.for` with one `iter_args` entry per component of the state. The loop text around the body is tested, like the outer loop.
- Two folds written separately are two loops unless they are identical; `zipWith` makes them one. A mean still needs division.
- There are no scans, so folds do not compose end to end.
- A batched kernel runs one loop per lane.
- The kernels do not check offsets: they must be non-decreasing and within the field arrays.

### D3 as built

| Piece | Where |
|---|---|
| `each c body` (and `forEach` by name): an ordinary analysis, run once per object | `HEP.DSL.Analysis` |
| Its meaning in `Eval` and `Cutflow` | `HEP.Backend.Eval`, `HEP.Backend.Cutflow` |
| `forObjects`, the core program's `each`, and elaboration correct for it | `HEP.Core.Program`, `HEP.Semantics.Core` |
| The variation theorems, for analyses with `each` | `HEP.Semantics.Dependence` |
| The program lowering, generic in where it reads from | `HEP.MLIR.Update` |
| The `eachObj` operation, its body's lowering, the loop printer | `HEP.MLIR.Sig`, `HEP.MLIR.Body` |
| Model and proofs | `HEP.MLIR.Model`, `HEP.MLIR.Correct` |

`each c values body` first computes the named `values` once per event. They are ordinary event expressions, so they can use `fold`; `forEachWith "jets" ("ht" ≔ … ⨾ done) body` makes `# "ht"` readable inside. A field of the object hides a value of the same name, and a value hides an event column. In the kernels the values are computed outside the loop and passed to `eachObj`. A variation that changes a value is treated as one that may change the cuts of the body (`selects`), which is safe but can redo a cutflow that would have stayed nominal.

The body of `each` is an `Analysis` of the object's fields, the values and the event's scalars, so `when`, `branch`, `withSF`, `channel` and `hist1D` all work per object, reading that object's fields and the event's scalars:

- The event's cuts and weight carry into the loop. A scale factor inside multiplies only that object's fills; it does not reweight the event. An event weight that is a product over objects is a `fold`.
- A cut inside `each` counts objects, not events: its cutflow row adds up over the objects that reached it.
- Since the body lives in another schema, `AnalysisAlg` now has a carrier for each schema.

In the kernels, `eachObj` takes both output tensors (and the scratch, if there is one), the event index, the mask and the weight, and returns the tensors. It prints as an `scf.for` that carries them in `iter_args`. The model takes it to mean what the core program emits for the objects; `each-loops-correct` proves that running the lowered body over the objects, lane after lane, computes that, and `kernel-bin` and `kernel-cut` cover analyses with `each` as before. As for folds, the loop text around the body is only tested.

`each` blocks cost more to compile than the rest. With the output tensors carried by the loop over events, one-shot bufferization in LLVM 23 took time exponential in the number of inner loops (2 s for 20, over 30 s for 32), and the batched jet kernel, with one per lane and variation universe, did not finish. The loop body is therefore a private function on the output buffers, called from the loop.

Limits:

- `each` does not nest, and its body cannot fold over a collection. Event sums come in as values; a sum that depends on the object, such as isolation, needs bound objects (D5).
- There is no division yet, so a jet's share of `HT` cannot be filled, only compared (`pt ≥ 0.3·HT`). Numbers are D4.
- Every `each` is one loop per universe: loops are not merged across variations or between blocks, and a loop is printed even where the variation reaches nothing in it.
- `deadBranchElim` cleans the body of an `each` but does not remove an empty one.

## 6. Open questions

- Keys: a typed key per reducer, or strings for names plus an index for bins? Kernels need every key space to have a static size.
- `collect` has an output whose size depends on the data. It needs a different buffer contract from histograms.
- Sorting and the n-th leading object are not folds with a small state for general n. Fixed small n can be.
- Should `Expr`'s `reduce` and `Prog`'s `for` be literally one construct over a target monoid? It would be neater; typing may get in the way.

## 7. Prior work

From a short search; several sources were read only in part.

- [Liu et al., PLDI 2024](https://adam.chlipala.net/papers/AtlPLDI24/): Coq-verified lowering of a functional array language to C-like loops, stated as what the loops add into the output buffer. Shapes may not depend on data.
- [Riely and Prins](https://reed.cs.depaul.edu/jriely/papers/2000-flattening.pdf): correctness of flattening for nested data parallelism (a paper proof).
- [Cheney, Lindley and Wadler](https://arxiv.org/pdf/1404.7078): nested queries to flat ones, with proofs (seen only as a search summary).
- [Etch](https://github.com/kovach/etch): verified fusion of indexed streams in Lean (seen only as a search summary).

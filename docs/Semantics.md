# Semantics and equational theory

Code: [`HEP.Semantics.Specification`](../src/HEP/Semantics/Specification.agda), [`HEP.Semantics.Meaning`](../src/HEP/Semantics/Meaning.agda), [`HEP.Semantics`](../src/HEP/Semantics.agda), [`HEP.Semantics.Laws`](../src/HEP/Semantics/Laws.agda), [`HEP.Transform.Rewrite`](../src/HEP/Transform/Rewrite.agda).

## 1. Meaning

**The specification is [`HEP.Semantics.Specification`](../src/HEP/Semantics/Specification.agda).** Each output in it is an image of `meaning` (`HEP.Semantics.Meaning`), the bag of records of one event in one universe: a record is a fill (channel path, histogram name, axis, value, weight) or a tick of a cutflow row (path, name, whether the event passed, weight).

| Output | Definition | Name |
|---|---|---|
| Fills of an event, of a stream | the fill records, for the nominal universe and then each variation the analysis mentions | `eventFills`, `streamFills` |
| A histogram bin | reduce each event's bag to the bin, replace its `Σw²` by the square of the event's total, add over events | `binContent` |
| The cutflow | for each universe, the rows the analysis declares (`cutSites`, in that order), each counting the ticks with its key, added over events | `streamCutflow` |

The rows are read off the syntax, so **the cutflow of no events is the declared rows, all zero**.

`meaning` is the interpretation of the free presheaf of commutative monoids on leaves ([`Meaning.md`](Meaning.md)), so it commutes with steps by construction. The evaluators are fast algorithms for it, and are proved equal to the specification:

| Claim | Name |
|---|---|
| The fills of `HEP.Backend.Eval` are those of the specification, in the same order | `embeds-event`, `embeds-stream` |
| The cutflow of `HEP.Backend.Cutflow` is that of the specification, if the rows have distinct keys (`compile` checks this) | `cutflow-event`, `cutflow-stream` |
| The core's bins and cutflow cells are those of the specification (the cutflow ones need distinct keys) | `binState-content`, `cutState-content` |
| The finalized kernel buffers hold them, for an analysis that compiles, in a model of the MLIR operations | `kernel-bin-spec`, `kernel-cut-spec` (`HEP.MLIR.KernelSpec`) |

`make rt-test` computes its expected values from the specification. That the printed MLIR and the compiled code agree with them is tested, not proved.

As an event's fills, `⟦ a ⟧ ctx` of the evaluator reads:

| Construct | Meaning |
|---|---|
| `empty` | no fills |
| `a ∥ b` | the fills of `a`, then those of `b`, on the same event and context |
| `channel s a` | `a`, with `s` appended to the histogram path |
| `when p a` | `a` if `p` holds, otherwise no fills |
| `branch p a b` | `a` if `p` holds, otherwise `b` |
| `withSF k w a` | `a`, with the weight multiplied by `w` |
| `hist1D n x e` | one fill of `e` on axis `x` with the current weight, tagged with the active variation |
| `each c es a` | `es` is evaluated on the event; then the fills of `a` for each object of `c` in turn, reading that object, the values of `es` and the event's scalars |

`bind es a` computes `es` once and runs `a` on the row with those values ahead of the columns. `along f a` runs `a` on the row that the arrow `f` computes ([`Categories.md`](Categories.md) §9).

An `Analysis` is a term of the free presheaf of commutative monoids over the steps; the names in the table are notation for its leaves and generators (`HEP.DSL.Generators`).

The one expression form that looks at the active variation is `varied v nominal shifted`: it is `shifted` when `v` is active and `nominal` otherwise. It can appear in any cut, weight or observable, including inside the items, start or step of a `fold` over a collection, where it shifts every object that reads it.

### Collections as values

A `Coll Γ gs` ([`HEP.DSL.Collection`](../src/HEP/DSL/Collection.agda)) is a collection computed from a source column: the objects that pass one cut, in order, each with computed fields. `select "jets" cut fields` makes one, `from "jets"` is the source itself and `refine` selects from a value. It is a pure map with no weights and no records. Its meaning on a row is the list `elems u r C` ([`HEP.Semantics.Collection`](../src/HEP/Semantics/Collection.agda)), so in a universe a variation in the cut changes which objects there are, and one in a field their values.

Folds and loops over it are **derived forms**: they expand to `fold`, `each`, `guard` and `bind`, so there is no new generator or leaf, and the core, the kernels and their proofs are unchanged.

| Form | Expands to |
|---|---|
| `foldᶜ C items f` | a fold over the source, with the items read through the fields and the step skipping the objects that fail |
| `countIn`, `sumIn`, `leadingIn` | `foldᶜ` with `count`, `sum`, `leading` |
| `forEachIn C a` | `each` over the source, the cut (silent), the fields bound, and `a` renamed |
| `countObjects name C` | `each` over the source with a `tally`: one cutflow row that counts objects |
| `weighAll s C w` | `weighˢ s` of the product of `w` over `C` |

These are proved, each in every universe:

| Law | Statement | Name |
|---|---|---|
| Identity | keeping every object with its own fields is the source | `select-id` |
| Fusion of selections | `elems (refine C k f)` is `map f (filter k (elems C))`, so two selections are one pass | `select-fuse` |
| Fold | `foldᶜ C items f` is `f` run on `map items (elems C)`, for every fold | `foldᶜ-eval` |
| Loop | the meaning of `forEachIn C a` is that of `a` for each object of `elems C`, the same records in the same order | `forEachIn-meaning` |
| Renaming | a renamed collection reads the renamed row | `elems-rename` |
| Joint weight | the factor of `weighAll` is the product over `elems C` | `weighAll-factor` |

A step is guarded and not its items: items set to zero are wrong for `count` and `leading` ([`CollectionTests`](../test/CollectionTests.agda)).

**Weights of objects are fields.** `withSF s (# "sf")` inside `forEachIn` weighs each object's fills by its own factor. `weighAll s C (# "sf")` weighs the event by the product. **`weighAll` over a selection leaves out the objects that failed**, so an inefficiency factor needs the product over the source: `weighAll s (from "jets") (ite keep sf ineff)`. A slot of `weighAll` is counted once per application, not once per object. The duplicate check refuses one slot in a joint and then a per-object weight, also for disjoint selections, and does not see one field used under two slots.

**Cutflows.** Object cuts record nothing. `countObjects` is written where the row is wanted, and twice in one channel `compile` refuses it, as for cuts.

**Tested, not proved:** that `countObjects` counts as said (by evaluation, on a few events), and that the compiled kernels of an analysis with these forms give what the specification gives (`rt-test`, analysis `good`). The specification there is that of the expanded syntax, so `rt-test` checks the lowering, not the expansion; the laws above are what check the expansion.

### Variations

An event is evaluated once nominally and once for each variation the analysis mentions (`HEP.DSL.Variations.variations`), with only that variation active:

```agda
evalUnder vs a e = concatMap (λ u → ⟦ a ⟧ (… u)) (nothing ∷ map just vs)
evalEvent a      = evalUnder (variations a) a
```

So every histogram has a complete copy per variation, and a shift in a cut moves events in or out of that copy only. Variations are not combined with each other: there is no universe with two active at once, and the inner `varied u` in the shifted side of `varied v` (with `u ≠ v`) never takes effect. An up/down pair is two ids.

### What a variation can change

An analysis learns about an event only through its generators and leaves, and each of those reads it only through expressions. `gen-unused` (`HEP.Semantics.Constructs`) says that of generators, and `payload-unused` of leaves.

Two tests are read off the syntax (`HEP.DSL.Dependence`): `selects v a`, whether a cut or scale factor depends on `v`, and `observes v a`, whether an observable does; `mentions v a` is either. Of `meaning` (`HEP.Semantics.Meaning.Nominal`):

| Theorem | Hypothesis | Conclusion |
|---|---|---|
| `meaning-unmentioned` | `mentions v a ≡ false` | the meaning under `v` is the nominal one |
| `meaning-unselected` | `selects v a ≡ false` | the same, up to the values observed (`blanked`) |
| `meaning-unlisted` | `v ∉ variations a` | the meaning under `v` is the nominal one |

The last says that the universes not run are not missed: the list is complete (`usesᵍ-unlisted`, `selectsˡ-unlisted`, `observesˡ-unlisted`, and so `mentions-unlisted`). Bins and cutflow rows follow (`binContent-unlisted`, `rowContent-unlisted`).

So:

- **Fills.** `eval-unmentioned` is the same of `Eval`. `slice h "" a` is the part of `a` that fills `h`, and `fills-slice` says it alone determines `h`. `reaches a v h` is `mentions v` of that slice, and `unreached-is-nominal` says an unreached copy equals nominal, fill for fill.
- **Bins and rows.** `binContent-unreached` and `rowContent-unselected` (`HEP.Semantics.Meaning.Dependence`).
- **Cutflows.** They ignore observables, so `cutflow-unselected` says a variation that no cut or scale factor depends on leaves the cutflow nominal. `HEP.Backend.Plan.cutVariations` lists the others.

A new construct gets these from its clauses of `gen-unused` or `payload-unused`, and of `usesᵍ-unlisted` or `selectsˡ-unlisted` and `observesˡ-unlisted`. A syntactic fold (printing, the static audit, lowering) never sees an event, so these statements do not apply to it.

The tests are sufficient, not necessary: a `v`-dependent expression whose value happens not to change (`varied v x x`) still counts. A variation the analysis never mentions passes them. Kernels use `reaches` to skip work ([`backends.md`](backends.md)); neither the specification nor the evaluator does.

### The core

`HEP.Core.Elaborate` turns an `Analysis` into guarded, weighted emissions into reducers (`HEP.Core.Program`), which is what kernels are lowered from. `HEP.Semantics.Core` proves that its histogram emissions are the evaluator's fills (`core-fills`), that row `k` of its cutflow is line `k` of `HEP.Backend.Cutflow` (`core-rows`), that every output merges across chunks and ignores event order (`stream-++`, `stream-↭`), and that `a ≋ b` gives equal sums over fills (`≋-core`).

### Histogram bins

A bin holds `(Σy, Σy², Σwx)`, where `y` is the total weight **one event** puts in it and one input row is one event. That is `binContent`, and on the core's emissions `binState` (`HEP.Core.Program`): reduce one event's emissions to the bin, replace its `Σw²` by `y²`, then add over events. It is over a list of events' emissions, since a flat list no longer says where an event ends. `histState`, over the flat list, sums `w²` over fills. Kernels compute `binState` (`HEP.MLIR.Kernel.kernel-bin`). Covariances between bins are defined (`HEP.Semantics.Counters`: `Σ y_b y_b′` over events), but no output keeps them.

`HEP.Semantics.PerEvent` proves that the two agree in `Σy` and `Σwx` (`binState-sumw`, `binState-sumwx`), and in `Σy²` where no event fills the bin twice (`binState-checked`). The static check for that, `HEP.Backend.FillsOnce`, is sound and conservative. It also proves that `binState` adds over chunks and ignores event order (`bin-stream-++`, `bin-stream-↭`), is multiplied by `(v, v², v)` when every event weight is multiplied by `v` (`binState-reweight`), is equal for `a ≋ b` (`≋-bin`) and is nominal under a variation that does not reach the histogram (`bin-unreached`).

`HEP.Semantics.Counters` reads a histogram as a family of counters with covariances ([`Categories.md`](Categories.md) §2.5). Where the check passes, every covariance between two bins of a histogram is zero, for every sample (`checked-uncorrelated`), so the `Σy²` per bin are enough to merge bins.

### Cutflows

`HEP.Backend.Cutflow` keeps one cutflow per variation. A row is a channel path and a name, carried by `tally`; renaming and arrows keep it, and `compile` refuses a repeat. Each event yields the same cuts in the order written, with zero counts where an outer cut failed. `cutflow-sites` proves that the cuts listed are `cutSites`, read off the syntax, so they do not depend on the event, weight or variation: `cutflowStream` may merge entry by entry, and a kernel can use the position of a cut as its row.

A stream of events is evaluated event by event. `evalStream-++` says splitting the input splits the output, which is why chunked and tail execution are correct, and `evalAlgebra-correct` presents the analysis as a single-pass fold.

## 2. Equivalence

`a ≋ b` means that in every context the two fill lists are **permutations** of each other. `≋-observe` turns this into the statement that matters:

```agda
≋-observe : a ≋ b → ∀ vs f es
          → observe f (evalStreamUnder vs a es) ≡ observe f (evalStreamUnder vs b es)
```

`observe f` sums `f` over fills, so every such sum, over every histogram in every variation, is covered, including the `Σw` and `Σwx` that kernels compute. `Σy²` per event is not a sum over fills; `≋-bin` covers it, since `≋` permutes the fills of each event separately. The list `vs` is a parameter because two equivalent analyses need not mention the same variations (removing dead code can drop one); compare them under the original's. Every constructor respects `≋` (`∥-cong`, `when-cong`, …), so a law may be applied anywhere inside an analysis.

**Not preserved:** cutflows (fusing or sharing cuts changes which entries are recorded; `≋ᶠ` in [`HEP.Semantics.Cutflow`](../src/HEP/Semantics/Cutflow.agda) is equality of cutflows, row by row), and the order of histogram slots in a `Plan` (compare compiled outputs by name).

## 3. Laws

| Group | Laws |
|---|---|
| Commutative monoid | `∥-assoc`, `∥-identityˡ`, `∥-identityʳ`, `∥-comm` |
| Cuts | `when-∥`, `when-when` (fusion), `when-empty`, `when-true`, `when-false`, `branch-when` |
| Channels | `channel-∥`, `channel-empty`, `channel-when`, `channel-withSF` |
| Scale factors | `withSF-∥`, `withSF-when`, `withSF-comm` |
| Bindings | `bind-empty`, `bind-∥`, `each-bind` |
| Variations | `when-varied-same`, `withSF-varied-same`, `evalExpr-nominal` |

All except `∥-comm` preserve even the order of fills. The laws of steps (`via`), which come from the meaning of a step as a map from rows to weighted rows, are in [`HEP.Semantics.Step`](../src/HEP/Semantics/Step.agda) and listed in [`Categories.md`](Categories.md) §7.

**All the laws of sums at once.** `a ≈ᵗ b` (`HEP.Category.FreePresheaf`) is equality by the laws every meaning has: `∥` is a commutative monoid, and every generator keeps `empty` and `∥`. Then in every universe the specification gives the same fills up to order, equal histogram bins, and the same cutflow rows with equal counts ([`HEP.Semantics.Meaning.Equal`](../src/HEP/Semantics/Meaning/Equal.agda)), and `a ≋ b` (`≈ᵗ-≋`). Only the order of the cutflow rows is not kept, and the variations mentioned are not either (`guard c empty` is `empty`), so they are a parameter. Laws about particular generators, such as fusing cuts, are not among these.

## 4. Proof-carrying rewrites

A `Rewrite a` is a result, a proof `a ≋ result`, and a trace of laws applied.

- `fuseCuts` turns nested cuts into one conjunction.
- `share` merges sibling analyses under the same channel, cut or scale factor.
- `optimise` is `share` followed by `fuseCuts`.

For example, two separately written fills of channel `sr` with the same selection and weight become one copy of all three, with trace `share channel sr`, `share cut pass_trig`, `share sf 0 2.0` (see [`test/RewriteTests.agda`](../test/RewriteTests.agda)). Expressions are compared syntactically, so `a + b` and `b + a` are not identified. `deadBranchElim` (`HEP.Transform.Optimize`) has its own exact soundness proof.

## 5. Numeric model

Laws and proofs are over exact `ℚ`. Compiled kernels use `f64` with no fast-math flags. A rewrite can change the order in which weights are multiplied or fills are added, so compiled outputs of equivalent analyses agree only up to rounding, and a value very close to a bin edge or a cut threshold can fall on the other side compared with the oracle.

## 6. Open points

- **Variations.** It is not proved that `share` and `fuseCuts` keep the set of variations. The theorems above cover folds that run over events; `HEP.MLIR.Kernel` proves that the lowering skips and copies the right slots and fills cut row `k` with line `k` of the cutflow, in a model of the MLIR operations; that MLIR behaves as the model does is only tested (`make rt-test`).
- **Scale-factor invariant.** `compile` refuses nesting the same slot, and `HEP.Backend.CheckProofs` proves that without nesting a factor on one slot reaches each fill at most once. The laws here are not proved to keep an analysis free of nesting.
- **No completeness claim** for the laws: they are sound, not an axiomatisation of `≋`.
- The static report of a rewritten analysis has not been proved equal to the original's.

## 7. Why not the `agda-reals` internal logic (yet)

`agda-reals` has a formula language over regular extensive (and Heyting) categories, with Kripke–Joyal forcing. It is not used here:

- Every predicate in the DSL is a decidable `bool` expression over `ℚ` or `f64`, so Agda's `Bool` and `≡` are enough for all the laws above.
- It would bring categorical structure and universe levels into a small, fast-checking core.

It becomes the right tool when cuts are read over **constructive reals**, where `x ≥ 25` is not decidable and "which side of the cut" is only known locally. That is the natural setting for relating the compiled analysis to a real-valued physics specification, or for IRC-safety statements about cut observables. Because `Expr` is first-order syntax, such a reading can be added as a second `ExprAlg` sending `bool` expressions to formulas, without changing the DSL or the existing proofs.

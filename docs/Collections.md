# Collections as values

The aim: define "good jets" once, then count them, sum over them, take the leading one and loop over them, in several analyses. It is on the [roadmap](roadmap.md). Stage 1 is built. Stage 2 waits for stage L1 of [`Model.md`](Model.md).

Code: [`DSL/Collection`](../src/HEP/DSL/Collection.agda). Laws: [`Semantics/Collection`](../src/HEP/Semantics/Collection.agda). Examples and counterexamples: [`CollectionTests`](../test/CollectionTests.agda).

## Stage 1: what there is

A `Coll Γ gs` is one input collection, one cut and a tuple of computed fields `gs`. It is a pure map: it has no weights and records nothing. In a universe it is the list `elems`, so a variation in the cut changes which objects there are, and one in a field changes their values.

```agda
goodJets = select "jets" (ge pt′ (litN 40))          -- pt′: the calibrated pt, with its shift
             ("pt" ≔ pt′ ⨾ "sf" ≔ ite (# "btag") (lit (dec 5 1)) (litN 2) ⨾ done)

nGood    = countIn goodJets
analysis = forEachIn goodJets (hist1D "pt" htAxis (# "pt"))
```

| Name | Use |
|---|---|
| `from`, `select` | a collection as it is, or selected, by the source's name |
| `refine` | a selection of a selection; it is still one loop with one cut |
| `foldᶜ`, `countIn`, `sumIn`, `leadingIn` | any fold over the value |
| `forEachIn` | any analysis once per object |
| `countObjects` | one cutflow row: the source objects that pass and fail |
| `weighAll` | weigh the event by a product over the objects |
| `renameᶜ` | move a definition to another schema |

A cut that depends on the event, such as `pt > HT / 4`, binds `HT` first (`letˢ`) and defines the collection over the larger schema.

## Decisions that still bind

- **Folds and loops over a value are derived** from `fold`, `each`, `guard` and `bind`, so the core, the lowering and their proofs do not change.
- **Nothing is materialised**, because a mask on a loop over the input needs no list per event and universe. Each loop redoes the cut; CSE shares work only within a loop.
- **A fold guards its step, not its items**, because giving failed objects zero items is wrong for `count` and `leading`.
- **Weights of objects are plain fields**, so the analyst says where they multiply. `withSF` inside the loop gives each object its own factor; `weighAll` puts the joint product on the event.
- **`weighAll` over a selection leaves out the failed objects.** For an inefficiency factor, take the product over the source: `weighAll s (from "jets") (ite keep sf ineff)`.
- **A scale-factor slot counts once per application**, not per object, so a change to the slot still scales a fill at most once. The check is strict: one slot on two disjoint selections in a row is refused.
- **Object cuts are silent in cutflows**, because a row per use would repeat names, which `compile` refuses. Write `countObjects` once where a row is wanted.

## Stage 2: selections in arrows

Today an existing analysis cannot be run on good jets: an arrow ([`DSL/Arrow`](../src/HEP/DSL/Arrow.agda)) only passes a collection on whole. In stage 2 its collection entry holds a `Coll`, so that `along f a` runs `a`, unedited, on the selected and calibrated jets.

- **Change:** `_∷ᶜ_` takes a `Coll`; `along`, `arrˢ` and pipelines work with it; a new step adds a selection beside the columns already there.
- **Touches:** the DSL's arrows and generators, their semantics, `Core/Elaborate` and `Backend/PlanProofs`. Not the core program or `HEP.MLIR`.
- **Done when:** an analysis of `jets` runs on good jets in `rt-test`, and existing arrows print the same kernel text.
- **Known costs, accepted for now:** a variation in an arrow counts as reaching everything behind it, and an arrow binds all its scalar columns, also those it only passes on. Stage 4 may improve both.

No question is open for the maintainer.

## Later stages

- **3.** A joint selection as one step (weigh over the source, then select), and a counted form for pipelines.
- **4.** Cost, only if measured to matter: a finer rule for what a variation reaches, plain columns passed as references, the price of repeated cuts.
- **5.** Collections in scope inside loops, for overlap removal and then pairs. This changes `inner`, the core and the kernels, and needs its own design.

Not planned yet: nested collections, sorting, records, and options such as "the leading jet, if any".

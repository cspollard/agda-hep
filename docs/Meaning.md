# One meaning

The plan for step 3′ of the [roadmap](roadmap.md), before collections as values. It makes the categorical meaning of [`Categories.md`](Categories.md) §2 the definition, and everything else a consequence. Nothing here is in the library yet. The setting of §2 is a type-checked sketch, [`docs/meaning/`](meaning/) (§3).

## 1. The problem

An analysis has several meanings today: the fills of `Eval`, the entries of `Cutflow`, the emissions of the core, and the observations of the bridge. Each is its own recursion on syntax, and theorems connect them. So a law is proved once per output: renaming, transport and `via` each have several versions. Every new construct pays this again.

The categories are also implicit. The functor laws are proved one by one, but nothing says that they are functor laws. `agda-categories` is used only for the functor of `HEP.Variation`.

## 2. The setting

**Generators.** A step is a chain of generators, and a leaf records something:

```
Gen Γ Δ :   keep c     weigh w     arr f     within s     over r
Leaf Γ  :   hist name axis e       tally name c
```

`within` is a channel. `over r` goes to one object of the collection `r` at a time, so today's `each` is `arr` followed by `over`.

**Four pieces**, each a value of an `agda-categories` type:

| | What it is |
|---|---|
| `𝕊` | the free category on the generators: schemas, and chains of steps |
| `𝕂` | what steps mean: `Universe → Row Γ → List (W × Row Δ)`, where `W` is a channel path and a weight. Composition multiplies weights and joins paths |
| `𝕄 : 𝕊 → 𝕂` | the meaning of steps, a functor |
| `𝕆 X : 𝕂ᵒᵖ → CMon` | the observations of an event with values in a commutative monoid `X`. A step acts by adding up over the rows it gives |

`𝕂` is larger than the steps of [`Categories.md`](Categories.md) §2.2, which give at most one row. The loop `over` gives many. Steps that count or select jointly stay as they are there.

**Analyses are free.** An analysis is a leaf, a sum `∥` of analyses, or a generator applied to an analysis. Up to the laws every meaning must satisfy, this is the *free presheaf of commutative monoids on the leaves*, over `𝕊`:

> For any presheaf of commutative monoids `P` on `𝕊`, and any choice of what leaves mean in `P`, there is exactly one natural transformation from analyses to `P` that agrees with it on leaves.

This does three jobs:

- **It defines the meaning.** Take `P` to be `𝕆 (Bag Record) ∘ 𝕄`, with a leaf giving one record: the path, the name, and the *value* and weight. Call it `mean`.
- **Naturality is transport.** `mean` of `via k a` is `mean a` after `k`: for renamings, arrows, cuts, weights, channels and loops at once. There is one proof, and it does not look at the generators.
- **Uniqueness connects the outputs.** Any homomorphism `h` out of bags of records gives an output, and it is the same to apply `h` to `mean` or to compute with `h` on the leaves. Fills, bin totals, cutflow counts and kernel cells are choices of `h`.

**Why commutative.** `over r (a ∥ b)` interleaves the records of `a` and `b`, and `over r a ∥ over r b` does not. They agree only up to order. So order is not part of the meaning, and `Eval`'s lists are one presentation of it.

**The end of an event is not a homomorphism**, and must not be: squaring is not additive. A sample is a list of events, each a bag of records, and `binState` ends each before adding ([`Categories.md`](Categories.md) §2.5).

**What freeness does not give.** Some equations hold of particular outputs and not of all, such as fusing two cuts into one on `andB`, or commuting two cuts. They are facts about `𝕂`, or about an output, and are proved there.

### Names belong to the syntax

Today a cutflow row is named by the *printed* cut. Renaming a column then renames the row, so the meaning is not natural. That is why the cutflow theorems need `KeepsNames` and `keepsAll`, or speak of counts only.

So `tally` takes a name, as `hist1D` does. `cut c` can still supply the printed cut when the analysis is written, so nothing changes for the user. From then on it is data that no step touches. This settles item 11 of [`Categories.md`](Categories.md) §8 as recommended there: a row is a channel path and a name. The cost is that repeated names in one channel must be refused, or numbered.

## 3. What has been checked

[`docs/meaning/`](meaning/), `--without-K --safe`, no postulates, about 630 lines. It checks in a few seconds once the library is built. `make check` does not cover it.

| Claim | File |
|---|---|
| `CMon` and `𝕊` are categories, analyses are a functor `𝕊ᵒᵖ → CMon`, and it is the free one: existence, naturality, uniqueness. For any objects, generators and leaves | `FreeAnalyses` (`𝔸`, `meaning`, `natural`, `unique`) |
| `𝕂` is a category, `𝕄` and `𝕆 X` are functors, for the real schemas, expressions and arrows | `HEPAnalyses` |
| Transport along an arrow, as a case of naturality | `HEPAnalyses.transport` |
| Every homomorphism out of bags of records is determined by the leaves | `HEPAnalyses.Image` |
| Today's `Analysis` embeds, `bind` and `each` included, and the fills of `Eval` are the image of `mean`, in the same order | `Embeds.embeds` |

An earlier sketch, at stage 3a, showed that the core's emissions are such an image too, so the lowering can stay as it is.

**Not checked:** cutflow rows as an image of `mean`, where a row that no event reaches must come from the syntax; the core with `bind`; `Counted` steps, which should be `leaf ∥ via k`; the cost of checking once the proofs of the library rest on this.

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
| **M0. Names** | `tally` carries a name, `cut` supplies the printed cut, and `compile` refuses repeats in a channel | cutflow theorems hold with no condition on names, and `KeepsNames` is gone from them. Kernels print the same text |
| **M1. The setting** | The sketch in the library: `CMon`, the free presheaf, `𝕂`, `𝕄`, `𝕆`, `mean`. `Eval`, `Cutflow` and the core proved to be its images | the evaluators are connected to `mean`, and nothing else has changed |
| **M2. Laws once** | Transport, renaming and `via` from naturality. Fusing and commuting cuts and weights, from `𝕂`. The old theorems become corollaries, or go | no law of steps has more than one proof by induction on syntax |
| **M3. The definition** | `mean` is the specification. The bridge shrinks to the general effect `N` | [`Semantics.md`](Semantics.md) and `CLAUDE.md` name one definition; `rt-test` compares kernels with it |

M0 and M1 can be merged separately. M2 and M3 change many proofs and no behaviour. The categories come first and not last, because the sketch shows they cost little and the other stages are shorter with them.

**Then a new construct is a generator or a leaf, with one clause of meaning.** Transport and the laws of `∥` hold for it at once. `select` is the first to use this: it is an `arr` on collections, with weights.

**The syntax stays.** `Analysis` keeps its constructors and is embedded. Lowering, printing and the checks match on them. When `each` loses its values (stage 3d), its constructors and the generators coincide, and it could become the free one itself. Decide then.

## 6. What to watch

- **The guarantees about variations** (`HEP.Semantics.Dependence`) hold of any `ValueAlg`. `mean` must be one, or be proved equal to one.
- **`make rt-test` runs the specification.** Computing images of `mean` must not make the expected values much slower. Measure in M3.
- **Checks on syntax stay.** `needScratch`, scale-factor slots and which variation reaches what are about programs, not meanings ([`Categories.md`](Categories.md) §5).
- **Cost is invisible here.** Binding a value and copying its expression have the same meaning. That kernels compute it once is a property of the lowering.
- **The general effect `N`** stays in `HEP.Category.Effect`. `𝕂` fixes simulation: a weight and a universe. Making `𝕂` a parameter would give data and simulation from one definition. The free presheaf already allows it.

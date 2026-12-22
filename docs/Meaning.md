# One meaning

The plan for the step after 3c of the [roadmap](roadmap.md), and before collections as values. It makes the categorical meaning of [`Categories.md`](Categories.md) §2 the definition, and everything else a consequence. Nothing here is in the library yet. §3 says what has been checked in a sketch.

## 1. The problem

An analysis has several meanings today: the fills of `Eval`, the entries of `Cutflow`, the emissions of the core, and the observations of the bridge. Each is defined by its own recursion on syntax, and theorems connect them. So a law is proved once per output. Renaming has one theorem for fills, one for bins, one for cutflow counts and one for whole cutflow entries. `via` has two of each law. Every new construct pays this again, and collections as values will add several.

## 2. The idea

**What an event does is a list of what its leaves record.** A leaf sees values, never expressions:

```
data Leaf : Set where
  fill : (path : String) → Axis → (value weight : ℚ) → Leaf
  tick : (row : ℕ) → (passed : Bool) → (weight : ℚ) → Leaf

mean : Analysis Γ → String → ℕ → Universe → Row Γ → ℚ → List Leaf
```

`List Leaf` is the free monoid on leaves. So any output is a function `Leaf → M` into a monoid, extended to lists in the only way that respects `++`:

| Output | `M` | Status |
|---|---|---|
| fills, in order | lists of `FillRecord` | the reference evaluator |
| emissions of the core | lists of `Emission` | what kernels are lowered from |
| the total of an event in a bin | `ℚ` | then `end` gives `Σy` and `Σy²` |
| cutflow counts | `ℕ → Counts` | the names come from the syntax (`cutSites`) |
| what a kernel adds to a cell | `ℚ` | `contrib` in `HEP.MLIR.Model` is already of this form |

The end of an event is not a map of this kind, and must not be: squaring is not additive. A sample is a list of events, each a `List Leaf`, and `binState` ends each before adding ([`Categories.md`](Categories.md) §2.5).

**In categorical terms**, writing `𝕂` for schemas with the meanings of steps, and `O M Γ` for functions from an event of `Γ` to `M`:

1. Syntactic steps form a category, and their meaning is a functor to `𝕂`.
2. Analyses are a functor from steps, reversed, to monoids: `via` is its action. The monoid is `∥` up to equivalence.
3. `O M` is a functor from `𝕂`, reversed, to monoids, and also a functor in `M`.
4. **The meaning is a natural transformation** from analyses to `O (List Leaf)`. Naturality in the schema is the transport theorem. Every output is this followed by a map of monoids.

So a law is proved once, about `mean`, and holds of every output by applying a function to both sides.

**Two equivalences.** Some laws hold for fills and not for cutflows, such as fusing two counted cuts. So equivalence is relative to an output: `a` and `b` agree after `f`, up to order. Fills and cutflows are two choices of `f`. Agreement of `mean` itself is the strongest, and gives both.

## 3. What has been checked

In a sketch against the library at stage 3a, without postulates, about 150 lines in all:

| Claim | Consequence |
|---|---|
| The core's emissions are `mean`, leaf by leaf, in order | the lowering and its proofs can stay as they are |
| The fills of `Eval` are `mean`, with ticks dropped, in order | theorems about fills transfer |
| `mean` of a renamed analysis on a row is `mean` of the original on the row it reads | one theorem in place of the separate ones for fills, bins and counts, with no condition on names |

The last needs no condition because names are not part of a leaf. Whole cutflow entries still need names to be kept, which is now a fact about `cutSites` and not about events.

**Not checked:** `arr`, `bind` and `Counted`, since the constructors were not there; the statement for cutflows as a map from `mean` (today's `Cutflow` is a list with a zero entry for each cut not reached, so it is the counts laid out over `cutSites`); equivalence relative to an output; the packaging with `agda-categories`; and what any of this does to checking time.

## 4. The plan

| Stage | Deliverable | Done when |
|---|---|---|
| **M1. The meaning** | `Leaf` and `mean`, with `bind`. `Eval`, `Cutflow` and the core proved to be images of it. The image under a function to a monoid, with its laws | the three evaluators are connected to `mean`, and nothing else has changed |
| **M2. Laws once** | Transport along steps, the laws of `via`, `∥`, `each` and renaming, all about `mean`. Equivalence relative to an output. The old theorems become corollaries, or go | each law has one proof by induction on syntax |
| **M3. The definition** | `mean` becomes the specification. `Eval` and `Cutflow` become its images by definition. The bridge shrinks to the general effect `N` and the instances it still needs | `CLAUDE.md` and [`Semantics.md`](Semantics.md) name one definition; `rt-test` compares kernels with it |
| **M4. The structure, by name** | The category of steps, the functor of analyses and the natural transformation, as values of `agda-categories` types, in a module the pipeline does not import | the statement of §2 type-checks |

M1 only adds modules, so it can be merged alone. M2 and M3 change many proofs and no behaviour: kernels must print the same text before and after. M4 is short once M2 is done. It is also the test of whether the structure is really there.

**Then the bar for a new construct is one clause of `mean`, and one case in each law.** `select` and collections as values are the first to use it.

## 5. What to watch

- **The guarantees about variations** (`HEP.Semantics.Dependence`) hold of any `ValueAlg`. `mean` must be one, or be proved equal to one.
- **`make rt-test` runs the specification.** An image over lists must not make generating the expected values much slower. Measure in M3.
- **Checks on syntax stay.** `needScratch`, scale-factor slots and which variation reaches what are about programs, not meanings ([`Categories.md`](Categories.md) §5).
- **Cost is invisible here.** Binding a value and copying its expression have the same meaning. That kernels compute it once is a property of the lowering.
- **Rows of a cutflow are numbered by position**, so `mean` carries a counter. If rows get names ([`Categories.md`](Categories.md) §8, item 11), the counter goes, and `∥` becomes commutative for cutflows too. Decide this before M2.
- **The Kleisli category for a general effect `N`** stays in `HEP.Category.Effect`. `mean` fixes simulation: a weight and a universe. Whether to define `mean` for any `N` with a reading is left open. It would make data and simulation two uses of one definition, and is not needed for M1 to M4.

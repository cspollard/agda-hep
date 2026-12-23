# DSL & Backend Algebras

This document covers the analysis language and its interface for backends. For what an analysis means, and why it is built this way, read the [introduction](Introduction.lagda.md) first.

- [`HEP.DSL.Types`](../src/HEP/DSL/Types.agda)
- [`HEP.DSL.Generators`](../src/HEP/DSL/Generators.agda)
- [`HEP.DSL.Analysis`](../src/HEP/DSL/Analysis.agda)
- [`HEP.DSL.Step`](../src/HEP/DSL/Step.agda)
- [`HEP.DSL.Surface`](../src/HEP/DSL/Surface.agda)
- [`HEP.DSL.Algebra`](../src/HEP/DSL/Algebra.agda)
- [`HEP.DSL.Show`](../src/HEP/DSL/Show.agda)
- [`HEP.Examples.Toy`](../src/HEP/Examples/Toy.agda)

---

## 1. Schemas, Literals and Axes (`HEP.DSL.Types`)

- **`Schema`** is a list of typed columns, e.g. `"pt" ∶ num ∷ "pass_trig" ∶ bool ∷ []`. `BTy` is `num` or `bool`.
- **`Event Γ`** is a `weight : ℚ` and a `Row Γ`.
- **`Decimal`** literals (`natD 25`, `dec 95 2` = 0.95, `negD 25 1` = −2.5) have an exact `ℚ` value and an exact MLIR `f64` spelling.
- **`Axis`** is `(nBins, lo, hi)`; `axis 30 0 300` is the integer-edged shorthand.
- **`DataKind`** (`Data | MC`) is declared but does not yet restrict the DSL.

---

## 2. The Analysis DSL (`HEP.DSL.Analysis`)

Both syntax trees are indexed by the schema `Γ`:

1. **`Expr Γ τ`** — the single, typed expression language: `col`, `lit`, `litB`, `add`, `mul`, `ge`, `eqN`, `andB`, `orB`, `notB`, branchless `ite`, the systematic `varied` and `fold` over a collection. `# "pt"` looks a column up by name; a missing column or a type mismatch is a type error.
2. **`Analysis Γ`** — composable analysis graphs. It is not a datatype of its own: it is the type of terms of the free presheaf of commutative monoids (`HEP.Category.FreePresheaf`) on the leaves, over the free category on the generators of `HEP.DSL.Generators`. Everything below is a leaf, `∅`, `∥`, or a generator in front of an analysis, and the names are notation (pattern synonyms) for them:
   - **Applicative / SMC fan-out:** `empty`, `_∥_` (shares a single event stream).
   - **Channel scoping:** `channel` (and helper `channelWithCut`).
   - **`Selective` control flow:** `when`, `branch` (and helper `condSF`).
   - **Scale factors:** `withSF` (slot ID + weight expression). Systematic variations are not a scope but an expression, `varied v nominal shifted`.
   - **Leaf reductions:** `hist1D` (name, axis, observable) and `tally` (name, cut), a cutflow row. `when c` is `tally` with the printed cut as its name, then `guard c`; `whenAs` and `cutAs` take a name.
   - **Binding:** `bind` computes values once and runs an analysis on the row with them ahead of the columns.
   - **Arrows:** `along f` runs an analysis of `Δ` on the columns that the arrow `f : Γ ⇒ Δ` computes; `letˢ` adds one column this way ([`Categories.md`](Categories.md) §9).
   - **Per object:** `each` (and `forEach` by name) runs an analysis of the collection's fields and the event's scalars once per object; `forEachWith` also passes in values computed once per event.

**Steps and pipelines.** A `Step` (`HEP.DSL.Step`) is a chain of generators, and `via k a` puts it in front of an analysis. A `Pipeline` may also record on the way: it is a chain of generators and records, and `applyᶜ k a` puts each record beside what follows it. `⨾ᶜ` composes pipelines; `HEP.Semantics.Step` says what they mean.

**`do`-notation** (`HEP.DSL.Surface`) builds a `Pipeline`:

| Statement | What it is |
|---|---|
| `inChannel s` | a `channel` |
| `require c`, `requireAs n c` | a cutflow row, then a cut (`when`) |
| `applySFStep k w` | `withSF` |
| `applyCondSF c k t e`, `applyCondSFAs` | a cutflow row for `c`, and one weight `ite c t e` in slot `k`. Means what `condSF` means, and runs what follows once |
| `letStep n e`, `alongStep f` | a new column, or an arrow: what follows reads another schema |
| `fillHist n x e` | a histogram beside what follows |
| `scoped p` | the analysis of `p` beside what follows, its cuts and weights kept to itself |

`runPipeline p body` applies it to a body, and `buildAnalysis p` to `empty`.

Every generator and leaf is plain syntax, with no host functions, so every backend can inspect the analysis before running any event. A schema column may be a collection of objects with scalar fields (`"jets" ∶* fields`); `fold` maps each object to items, then runs a step from a start state over them, the state being a tuple of scalars. Folds are values (`HEP.DSL.Fold`, see [`moore-and-histograms.md`](moore-and-histograms.md)) that combine with `map`, `zipWith`, `premap` and `prefilter` and run with `over`; `sumOver`, `countOf`, `maxOver`, `anyOf`, `allOf` and `leadingOf` are shorthands. Items read one object's fields and the event's scalars, so folds do not nest, and neither does `each`.

---

## 3. Backends as Algebras (`HEP.DSL.Algebra`)

- **`ExprAlg F G`** with `foldExpr : ExprAlg F G → Expr Γ τ → F Γ τ` (`G` for tuples); the schema is an argument because the parts of a `fold` have their own.
- **`AnalysisAlg R`** with `foldAnalysis : AnalysisAlg R → Analysis Γ → R Γ` (the body of `each` has another schema, so there is a carrier for each). It has one field for each constructor of the free presheaf:
  - `onEmpty`, `onPar` — monoidal fan-out
  - `onLeaf` — a histogram or a count
  - `onAct` — a generator (a cut, scale factor, channel, loop, binding or arrow) on the analysis after it, given that analysis and its result

What differs between generators is said once for each, in `HEP.DSL.Generators` and `HEP.Semantics.Constructs` ([`Meaning.md`](Meaning.md) §5 lists what a new one needs).

Some functions on the four constructors are more: an *interpretation*, which sends `∥` to a commutative operation and keeps it under every generator. `cutSites`, `fills` and `FillsOnce.paths` are defined as ones (`HEP.DSL.PathFold`), so the laws of analyses keep them; [`Meaning.md`](Meaning.md) §5 lists which others are and are not.

A new backend is a new algebra, or a function on the four constructors; neither the DSL nor user analyses change. `HEP.DSL.Show` (the pretty printer) is the smallest example.

What an analysis means as a whole is stated over `agda-categories` in `HEP.Semantics.Meaning` ([`Meaning.md`](Meaning.md)). The evaluators and the lowering are algebras and do not use it; it is proved that they agree with it.

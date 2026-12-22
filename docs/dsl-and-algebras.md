# DSL & Backend Algebras

This document covers the deep-embedded analysis language and its initial-algebra interface:

- [`HEP.DSL.Types`](../src/HEP/DSL/Types.agda)
- [`HEP.DSL.Analysis`](../src/HEP/DSL/Analysis.agda)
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

1. **`Expr Γ τ`** — the single, typed expression language: `col`, `lit`, `litB`, `add`, `mul`, `ge`, `eqN`, `andB`, `orB`, `notB`, branchless `ite` and `fold` over a collection. `# "pt"` looks a column up by name; a missing column or a type mismatch is a type error.
2. **`Analysis Γ`** — composable analysis graphs:
   - **Applicative / SMC fan-out:** `empty`, `_∥_` (shares a single event stream).
   - **Channel scoping:** `channel` (and helper `channelWithCut`).
   - **`Selective` control flow:** `when`, `branch` (and helper `condSF`).
   - **Scale factors:** `withSF` (slot ID + weight expression). Systematic variations are not a scope but an expression, `varied v nominal shifted`.
   - **Leaf reductions:** `hist1D` (name, axis, observable).

Every constructor is plain syntax, with no host functions, so every backend can inspect the analysis before running any event. A schema column may be a collection of objects with scalar fields (`"jets" ∶* fields`); `fold` maps each object to items, then runs a step from a start state over them, the state being a tuple of scalars. Folds are values (`HEP.DSL.Fold`, see [`moore-and-histograms.md`](moore-and-histograms.md)) that combine with `map`, `zipWith`, `premap` and `prefilter` and run with `over`; `sumOver`, `countOf`, `maxOver`, `anyOf`, `allOf` and `leadingOf` are shorthands. Items read one object's fields and the event's scalars, so folds do not nest. There are no per-object histograms or cuts yet.

---

## 3. Backends as Algebras (`HEP.DSL.Algebra`)

- **`ExprAlg F G`** with `foldExpr : ExprAlg F G → Expr Γ τ → F Γ τ` (`G` for tuples); the schema is an argument because the parts of a `fold` have their own.
- **`AnalysisAlg Γ R`** with `foldAnalysis : AnalysisAlg Γ R → Analysis Γ → R`:
  - `onEmpty`, `onPar` — monoidal fan-out
  - `onChan` — channel label scoping
  - `onWhen`, `onBranch` — `Selective` conditionals
  - `onSF` — SF slot scopes
  - `onHist1D` — leaf histogram reduction

A new backend is a new algebra; neither the DSL nor user analyses change. `HEP.DSL.Show` (the pretty printer) is the smallest example.

# Folds and Dense Histograms

This document covers the single-pass aggregation layer:

- [`HEP.Core.Algebra`](../src/HEP/Core/Algebra.agda)
- [`HEP.DSL.Fold`](../src/HEP/DSL/Fold.agda) and [`HEP.Semantics.Fold`](../src/HEP/Semantics/Fold.agda)
- [`HEP.Category.Fold`](../src/HEP/Category/Fold.agda)

---

## 1. Folds

`Control.Foldl`, used by `src/Atlas/Histogramming.hs`, is matched in two layers.

**Algebras** (`HEP.Core.Algebra`). `Algebra A S` is a start state and a step, and `cata` folds a list with it. The laws are fusion, pairing, filtering, continuation across `++`, and order independence when steps commute.

**Fold values** (`HEP.DSL.Fold`). `Fold I τ` reads named values `I` and gives a `τ`. It holds a state tuple, its start, its step and a result expression. All are syntax, so a combined fold is still compiled, as one loop.

| Combinator | Meaning, proved in `HEP.Semantics.Fold` |
|---|---|
| `map g f` | `g` of the result |
| `pure e` | `e`, with no state |
| `zipWith g f h` | `g` of both results, from one pass |
| `premap σ f` | `f` run on the inputs `σ` computes |
| `prefilter p f` | `f` run on the inputs that pass `p` |

`sum`, `count`, `maximum`, `any`, `all` and `leading` are folds to start from. `over "jets" items f` runs one on a collection. `HEP.Semantics.evalAlgebra` presents a whole analysis as an algebra over events.

A `Fold` is a profunctor and an applicative functor, as in `foldl`. Folds do not compose end to end: that needs the running state for every object (a scan), which is not provided.

---

## 2. Dense Histogram & Moment Algebra (`HEP.Category.Fold`)

A core insight from `haskell-atlas` is that **histogram filling and `hadd` (`addFiles`) are the exact same algebra**—an associative-commutative monoid over bin moments:

```agda
record BinMoments (W : Set) : Set where
  field
    sumw  : W   -- Σ w
    sumw2 : W   -- Σ w²
    sumwx : W   -- Σ w·x

Hist : ℕ → Set → Set
Hist nBins W = Vec (BinMoments W) nBins
```

- **`NumOps W`** abstracts over the numeric carrier `W` (e.g., `ℕ` for exact `refl`-checked algebraic tests, or `Float`/`f64` for numerical backends).
- **`fillBin`** updates a single bin index using `addMoments` and `singleFill`.
- **`mergeHist`** (`hadd` / `addFiles`) merges two histograms of identical static bin count `nBins` pointwise—schema agreement is enforced by the type.
- **`scaleHist`** (`scaleH`) scales `sumw` and `sumwx` by `s` and `sumw2` by `s²`.

`HEP.Category.Fold` is not used by the analysis pipeline: the DSL's histograms are described by `Axis` (see [`dsl-and-algebras.md`](dsl-and-algebras.md)).

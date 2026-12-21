# Streaming Folds: Moore Machines & Dense Histograms

This document covers the single-pass aggregation layer:

- [`HEP.Category.Moore`](../src/HEP/Category/Moore.agda)
- [`HEP.Category.Fold`](../src/HEP/Category/Fold.agda)

---

## 1. Moore Machines (`HEP.Category.Moore`)

`Moore A B` replaces `Control.Foldl` from `src/Atlas/Histogramming.hs`:

```agda
record Moore (A B : Set) : Set₁ where
  constructor mkMoore
  field
    State   : Set
    init    : State
    step    : State → A → State
    extract : State → B
```

Key combinators:
- **`lmap : (A → B) → Moore B C → Moore A C`** — contravariant pullback on inputs. Its functoriality law `lmap-comp` is proven directly and expresses single-pass loop fusion.
- **`rmap : (B → C) → Moore A B → Moore A C`** — covariant map on outputs. Because `foldState` is defined at top level, `runMoore (rmap g m) xs ≡ g (runMoore m xs)` holds definitionally (`refl`).
- **`fanout : Moore A B → Moore A C → Moore A (B × C)`** — symmetric monoidal product sharing one pass over the input stream.
- **`filterMoore : (A → Bool) → Moore A B → Moore A B`** — predicated accumulation corresponding to `channel` in `haskell-atlas` (the MLIR lowering uses masks directly rather than going through this).
- **`MooreOutF`** — exhibits `Moore A` as a covariant `agda-categories` `Functor` on `Setoids` under observational equivalence across all input streams.

---

`HEP.Semantics.evalMoore` presents an analysis as a Moore machine over events (`evalMoore-correct`).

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
- **`histMoore`** packages `emptyHist` and `fillBin` directly as a `Moore` machine.

`HEP.Category.Fold` is not used by the analysis pipeline: the DSL's histograms are described by `Axis` (see [`dsl-and-algebras.md`](dsl-and-algebras.md)).

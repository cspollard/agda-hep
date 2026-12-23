# Foundations: Variations, Scale Factors & Selective Functors

This document covers the three algebraic building blocks in `src/HEP/`:

- [`HEP.Variation`](../src/HEP/Variation.agda)
- [`HEP.ScaleFactor`](../src/HEP/ScaleFactor.agda)
- [`HEP.Category.Selective`](../src/HEP/Category/Selective.agda)

All three compile under `{-# OPTIONS --without-K --safe #-}` with no postulates and no function extensionality axiom.

---

The analysis pipeline does not currently use these modules (`Variation` is used by `HEP.Stats.Model`).

---

## 1. Pointed Finite-Index Variations (`HEP.Variation`)

In `haskell-atlas`, systematic variations are stored as `Variation (StrictMap T.Text) a`, which allocates and aligns hash maps on every event. (The earlier `agda-variation` prototype explored AVL maps with key proofs.)

In `agda-hep`, the variation index set is statically finite:

```agda
Var : ℕ → Set
Var n = ⊤ ⊎ Fin n

Variation : ℕ → Set ℓ → Set ℓ
Variation n A = Var n → A
```

- `inj₁ tt` is the **nominal** value; `inj₂ i` is the *i*-th systematic shift.
- Because the index set is fixed, `zipWith` / `ap` is purely pointwise (no `Align` / `These` merging), and `transposeVec : Variation n (Vec A m) → Vec (Variation n A) m` commutes cleanly.
- **`reindex : (Var m → Var n) → Variation n A → Variation m A`** models pullback along a dependency map so unaffected systematic shifts can share nominal computations. Its contravariant functor laws (`reindex-id`, `reindex-∘`) are proven directly.
- **`VariationF : Functor (Setoids c ℓ) (Setoids c ℓ)`** uses `agda-categories`' `Setoids` with pointwise equality `≗ᵥ` to stay `--without-K --safe` without assuming function extensionality.

---

## 2. Disjoint-Slot Scale Factors (`HEP.ScaleFactor`)

In `haskell-atlas`, `SF = HashMap T.Text (Product Double)` uses a runtime hash map so the same correction (e.g., a lepton ID SF) is not silently multiplied twice.

Here, the active slot set is a compile-time bitmask:

```agda
SFSlots : ℕ → Set
SFSlots n = Vec Bool n
```

- Combining two `SF` records via `combineSF` requires a proof of `Disjoint s₁ s₂`:
  no slot index may be `true` in both masks.
- Within this module, double-counting a scale factor is therefore a **type error**.
- **The analysis DSL does not use this module.** `withSF` takes a plain slot number, and nesting the same slot is detected after the fact by `HEP.Backend.Static` (`hasDuplicateSF`).

---

## 3. Selective Functors (`HEP.Category.Selective`)

In the `Arrow` correspondence over a cartesian closed category:

| Functor class | `Arrow` counterpart | Structure | Free IR shape |
| --- | --- | --- | --- |
| `Applicative` | `Arrow` | Products (`×`) | Flat tuple / fan-out DAG |
| **`Selective`** | **`ArrowChoice`** | Products (`×`) + Coproducts (`+`) | Finite decision DAG |
| `Monad` | `ArrowApply` | + Exponentials (`⇒`) | Strategy tree with opaque `A → F B` |

`Selective` adds a single combinator:

```agda
select : F (A ⊎ B) → F (A → B) → F B
```

from which `branch`, `ifS`, and `whenS` are derived. Unlike `>>=`, `select` never hides continuations inside arbitrary functions—both branches remain statically inspectable.

Two canonical instances are provided:
- **`ConstSelective`**: for any monoid `(M, _⊕_, ε)`, `Const M` is a `Selective` functor that combines both branches with `_⊕_`. It is the idea behind [`HEP.Backend.Static`](../src/HEP/Backend/Static.agda), which is nevertheless written as plain functions on the syntax and does not instantiate it.
- **`IdSelective`**: executes only the taken branch at runtime (short-circuiting semantics).

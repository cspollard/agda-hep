# `agda-hep` Tutorial: From Analysis DSL to Vectorized MLIR

This literate Agda tutorial walks through a single end-to-end example in `agda-hep`:

1. Define a declarative, statically inspectable physics analysis.
2. Audit its histogram schema and scale-factor (SF) disjointness **without running any events**.
3. Evaluate it on a synthetic 8-event batch with the pure-Agda reference oracle (`HEP.Backend.Eval`).
4. Lower it to real SSA-named MLIR — both scalar (`LowerKernel`) and vectorized width-8 SoA batches (`LowerBatch`) — via `deps/agda-mlir`.
5. Run the matching C11 runtime equivalence test (`make rt-test`).

Everything in this file is typechecked by Agda with `--without-K --safe`:

```agda
{-# OPTIONS --without-K --safe #-}

module Tutorial where

open import Data.Bool.Base using (true; false)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (just; nothing)
open import Data.Nat.Base using (ℕ)
open import Data.Product using (_,_)
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import HEP.DSL.Types using (Event; mkEvent)
open import HEP.DSL.Analysis using (Analysis; varPt; varNJets; varTrig; varBarrel; litN; andB; ge)
open import HEP.DSL.Surface
  using (buildAnalysis; inChannel; require; applyCondSF; fillHist; fillVar; _>>_; _>>=_)
open import HEP.Backend.Static
  using (StaticReport; analyze; hists; sfSlots; varIds; hasDuplicateSF)
open import HEP.Backend.Eval using (FillRecord; mkFill; evalStream)
open import HEP.MLIR.LowerKernel using (emitAnalysisKernelMLIR)
open import HEP.MLIR.LowerBatch using (BinTable; mkBinSpec; emitBatchKernelMLIR)
```

---

## 1. Define the Analysis

We use the exact same `demoAnalysis` as [`exe/Main.agda`](../exe/Main.agda) and [`runtime/test_equiv.c`](../runtime/test_equiv.c):

- Select events passing the trigger **and** $p_T \ge 25$ inside the `"signal"` channel.
- Apply a conditional barrel/endcap scale factor in slot `0` (`2` if barrel, `3` if endcap).
- Fill two histograms in a single fused pass:
  - `signal/pt` (30 bins, nominal)
  - `signal/njets` (10 bins, systematic variation `1`)

```agda
demo : Analysis
demo = buildAnalysis do
  inChannel "signal"
  require (andB varTrig (ge varPt (litN 25)))
  applyCondSF varBarrel 0 (litN 2) (litN 3)
  fillHist "pt" 30 varPt
  fillVar 1 "njets" 10 varNJets
```

Notice that `demo` uses Agda's built-in `do`-notation over `GStep` (from [`HEP.DSL.Surface`](../src/HEP/DSL/Surface.agda)) and still compiles to a pure first-order `Analysis` AST — no runtime hash maps, no mutable histogram pointers, and no hidden side effects.

---

## 2. Static Audit (Zero Events Run)

Calling `analyze` runs the path-sensitive `Static` algebra over `demo`. It extracts the output tensor schema (`hists`, `varIds`), all touched SF slots (`sfSlots`), and checks for double-counted scale factors (`hasDuplicateSF`).

Because the two branches of `condSF` are mutually exclusive (`Selective` branching), slot `0` is **not** flagged as a duplicate:

```agda
report : StaticReport
report = analyze demo

_ : hists report ≡ ("signal/njets" , 10) ∷ ("signal/pt" , 30) ∷ []
_ = refl

_ : sfSlots report ≡ 0 ∷ []
_ = refl

_ : varIds report ≡ 1 ∷ []
_ = refl

_ : hasDuplicateSF report ≡ false
_ = refl
```

`HEP.Backend.Static` deduplicates histogram paths across both `_∥_` and `Selective` `branch` via `unionHists`. See [`HEP.Backend.StaticProofs`](../src/HEP/Backend/StaticProofs.agda) for the machine-checked uniqueness (`unionHists-unique`), membership preservation (`unionHists-memˡ` / `unionHists-memʳ`), and in-bounds index lookup (`findHistIdx-inBounds`) proofs.

---

## 3. Reference Oracle Evaluation (`HEP.Backend.Eval`)

Next we construct an 8-event synthetic batch (matching [`runtime/test_equiv.c`](../runtime/test_equiv.c)):

```agda
events : List (Event ℕ)
events =
    mkEvent 1 10 0 2 true  true   -- fails pt >= 25
  ∷ mkEvent 1 30 0 3 false true   -- fails trig
  ∷ mkEvent 1 30 0 2 true  true   -- PASS, barrel SF = 2
  ∷ mkEvent 1 35 1 2 true  false  -- PASS, endcap SF = 3
  ∷ mkEvent 1 60 0 5 true  true   -- PASS, barrel SF = 2
  ∷ mkEvent 1 20 1 4 true  false  -- fails pt >= 25
  ∷ mkEvent 1 90 1 1 true  false  -- PASS, endcap SF = 3
  ∷ mkEvent 1 25 1 2 false false  -- fails trig
  ∷ []
```

Evaluating `demo` over `events` produces the exact list of weighted fills, checked at compile time by `refl`:

```agda
_ : evalStream demo events ≡
      mkFill "signal/pt"    nothing  30 30 2
    ∷ mkFill "signal/njets" (just 1) 10  2 2
    ∷ mkFill "signal/pt"    nothing  30 35 3
    ∷ mkFill "signal/njets" (just 1) 10  2 3
    ∷ mkFill "signal/pt"    nothing  30 60 2
    ∷ mkFill "signal/njets" (just 1) 10  5 2
    ∷ mkFill "signal/pt"    nothing  30 90 3
    ∷ mkFill "signal/njets" (just 1) 10  1 3
    ∷ []
_ = refl
```

Accumulating these fills with `lo = 0, hi = 300` for `pt` and `lo = 0, hi = 10` for `njets` gives:

| Histogram | Var | Bin | `(sumw, sumw2, sumwx)` |
| --- | ---: | ---: | --- |
| `signal/pt` | 0 | 3 | `(5, 13, 165)` |
| `signal/pt` | 0 | 6 | `(2, 4, 120)` |
| `signal/pt` | 0 | 9 | `(3, 9, 270)` |
| `signal/njets` | 1 | 1 | `(3, 9, 3)` |
| `signal/njets` | 1 | 2 | `(5, 13, 10)` |
| `signal/njets` | 1 | 5 | `(2, 4, 10)` |

---

## 4. Lower to Real MLIR (`agda-mlir`)

`HEP.MLIR.LowerKernel` lowers `demo` to a single fused `scf.for` loop over `8` events using static `(varIdx, histIdx)` indices from `report` and CSE enabled via `eqHEP`:

```agda
scalarMLIR : String
scalarMLIR = emitAnalysisKernelMLIR 8 demo
```

For vectorized SoA execution over width-8 chunks (`tensor<8xf64>` / `tensor<8xi1>`), supply a `BinTable` with `(lo, hi)` bounds and call `emitBatchKernelMLIR`:

```agda
bins : BinTable
bins = ("signal/pt" , mkBinSpec 0 300)
     ∷ ("signal/njets" , mkBinSpec 0 10)
     ∷ []

batchMLIR : String
batchMLIR = emitBatchKernelMLIR 8 1 bins demo
```

Both emit real SSA-named MLIR via `deps/agda-mlir`'s `Codegen.Prog.program` with zero placeholder codegen.

---

## 5. Run the C11 Runtime Equivalence Check

From `agda-hep/`, you can typecheck this tutorial and run the C11 runtime equivalence test against the exact table above:

```bash
cd agda-hep

# Typecheck this literate tutorial with --safe
agda --library-file=libraries -i src -i test -i docs --safe docs/Tutorial.lagda.md

# Compile & run runtime/test_equiv.c (scalar and width-8 batch paths)
make rt-test
```

When `mlir-opt` and `mlir-translate` are installed, `make mlir-compile MLIR_IN=out.mlir` lowers emitted MLIR to LLVM IR and links it directly against [`runtime/hep_rt.c`](../runtime/hep_rt.c).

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
open import Data.Product using (_,_)
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import HEP.DSL.Types
open import HEP.DSL.Analysis using (Analysis; #_; litN; andB; ge)
open import HEP.DSL.Surface
  using (buildAnalysis; inChannel; require; applyCondSF; fillHist; fillVar; _>>_; _>>=_)
open import HEP.Backend.Static
  using (StaticReport; analyze; hists; sfSlots; varIds; hasDuplicateSF)
open import HEP.Backend.Eval using (mkFill; evalStream)
open import HEP.MLIR.LowerAnalysis using (emitAnalysisKernelMLIR; emitBatchKernelMLIR)
```

---

## 1. Declare the Columns and Define the Analysis

A **schema** lists the columns an analysis may read, with their types:

```agda
Cols : Schema
Cols = "pt" ∶ num ∷ "njets" ∶ num ∷ "pass_trig" ∶ bool ∷ "is_barrel" ∶ bool ∷ []
```

Histogram **axes** are part of the analysis itself:

```agda
ptAxis nJetsAxis : Axis
ptAxis    = axis 30 0 300
nJetsAxis = axis 10 0 10
```

We use the same analysis as `demoAnalysis` in [`HEP.Examples.Toy`](../src/HEP/Examples/Toy.agda) (also run by [`exe/Main.agda`](../exe/Main.agda) and compiled by `make rt-test`):

- Select events passing the trigger **and** $p_T \ge 25$ inside the `"signal"` channel.
- Apply a conditional barrel/endcap scale factor in slot `0` (`2` if barrel, `3` if endcap).
- Fill two histograms in a single fused pass:
  - `signal/pt` (nominal)
  - `signal/njets` (systematic variation `1`)

```agda
demo : Analysis Cols
demo = buildAnalysis do
  inChannel "signal"
  require (andB (# "pass_trig") (ge (# "pt") (litN 25)))
  applyCondSF (# "is_barrel") 0 (litN 2) (litN 3)
  fillHist "pt" ptAxis (# "pt")
  fillVar 1 "njets" nJetsAxis (# "njets")
```

`# "pt"` looks the column up at type-checking time: a misspelled name, or using a `bool` column as a number, does not typecheck. `demo` uses Agda's `do`-notation over `GStep` (from [`HEP.DSL.Surface`](../src/HEP/DSL/Surface.agda)) and is a pure first-order `Analysis` AST.

---

## 2. Static Audit (Zero Events Run)

Calling `analyze` runs the path-sensitive `Static` algebra over `demo`. It extracts the output tensor schema (`hists`, `varIds`), all touched SF slots (`sfSlots`), and checks for double-counted scale factors (`hasDuplicateSF`).

Because the two branches of `condSF` are mutually exclusive (`Selective` branching), slot `0` is **not** flagged as a duplicate:

```agda
report : StaticReport
report = analyze demo

_ : hists report ≡ ("signal/njets" , nJetsAxis) ∷ ("signal/pt" , ptAxis) ∷ []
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

Next we construct an 8-event synthetic batch:

```agda
event : (w pt nj : _) → (trig barrel : _) → Event Cols
event w pt nj tr br =
  mkEvent (fromℕℚ w) (fromℕℚ pt ∷ fromℕℚ nj ∷ tr ∷ br ∷ [])

events : List (Event Cols)
events =
    event 1 10 2 true  true    -- fails pt >= 25
  ∷ event 1 30 3 false true    -- fails trig
  ∷ event 1 30 2 true  true    -- PASS, barrel SF = 2
  ∷ event 1 35 2 true  false   -- PASS, endcap SF = 3
  ∷ event 1 60 5 true  true    -- PASS, barrel SF = 2
  ∷ event 1 20 4 true  false   -- fails pt >= 25
  ∷ event 1 90 1 true  false   -- PASS, endcap SF = 3
  ∷ event 1 25 2 false false   -- fails trig
  ∷ []
```

Evaluating `demo` over `events` produces the exact list of weighted fills (in `ℚ`), checked at compile time by `refl`:

```agda
pt-fill njets-fill : _ → _ → _
pt-fill    x w = mkFill "signal/pt"    nothing  ptAxis    (fromℕℚ x) (fromℕℚ w)
njets-fill x w = mkFill "signal/njets" (just 1) nJetsAxis (fromℕℚ x) (fromℕℚ w)

_ : evalStream demo events ≡
      pt-fill 30 2 ∷ njets-fill 2 2
    ∷ pt-fill 35 3 ∷ njets-fill 2 3
    ∷ pt-fill 60 2 ∷ njets-fill 5 2
    ∷ pt-fill 90 3 ∷ njets-fill 1 3
    ∷ []
_ = refl
```

Accumulating these fills on the two axes gives:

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

`HEP.MLIR.LowerAnalysis` lowers `demo` to a kernel function with one fused `scf.for` loop. Its arguments are the schema's columns, the event weights, an index range and the histogram buffer it adds into. Tensor shape and histogram/variation indices come from [`HEP.Backend.Plan`](../src/HEP/Backend/Plan.agda), and CSE (via `eqHEP`) shares repeated column loads and cuts:

```agda
scalarMLIR : String
scalarMLIR = emitAnalysisKernelMLIR "demo_scalar" demo
```

The same lowering at batch width 8 (`vector<8xf64>` / `vector<8xi1>`) gives the vectorized kernel. Bin ranges come from the axes in the AST:

```agda
batchMLIR : String
batchMLIR = emitBatchKernelMLIR 8 "demo_batch" demo
```

---

## 5. Compile and Run

```bash
cd agda-hep

# Typecheck everything, including this tutorial
make RAMLIMIT=4G check

# Compile the emitted kernels with MLIR/LLVM and compare them with `Eval`
make rt-test
```

`make rt-test` runs [`exe/Emit.agda`](../exe/Emit.agda), which writes the kernels and the oracle's histograms, then compiles and runs them from [`runtime/test_kernel.c`](../runtime/test_kernel.c). See [`backends.md`](backends.md) for the kernel's calling convention and what the test does and does not show.

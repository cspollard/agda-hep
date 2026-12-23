# `agda-hep` Tutorial: From Analysis DSL to Vectorized MLIR

This literate Agda tutorial walks through a single end-to-end example in `agda-hep`:

1. Define a declarative, statically inspectable physics analysis.
2. Audit its histogram schema and scale-factor (SF) disjointness **without running any events**.
3. Evaluate it on a synthetic 8-event batch with the pure-Agda evaluator (`HEP.Backend.Eval`).
4. Lower it to MLIR kernels, scalar and width-8 batched, via `deps/agda-mlir`.
5. Compile them and compare with the evaluator (`make rt-test`).

For what an analysis *means*, and what the categories underneath are for, see the [introduction](Introduction.lagda.md).

Everything in this file is typechecked by Agda with `--without-K --safe`:

```agda
{-# OPTIONS --without-K --safe #-}

module Tutorial where

open import Data.Bool.Base using (true; false)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product using (_,_)
open import Data.String.Base using (String)
open import Data.Sum.Base using (_⊎_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import HEP.DSL.Types
open import HEP.DSL.Analysis using (Expr; Analysis; #_; lit; litN; andB; ge; mul; varied)
open import HEP.DSL.Surface
  using (buildAnalysis; inChannel; require; applyCondSF; fillHist; _>>_)
open import HEP.Backend.Static
  using (StaticReport; analyze; hists; sfSlots; varIds; hasDuplicateSF)
open import HEP.DSL.Variations using (Universe)
open import HEP.Backend.Eval using (mkFill; evalStream)
open import HEP.Backend.Check using (Problem; check)
open import HEP.MLIR.Compile using (compile)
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

The selection is that of `demoAnalysis` in [`HEP.Examples.Toy`](../src/HEP/Examples/Toy.agda) (run by [`exe/Main.agda`](../exe/Main.agda) and compiled by `make rt-test`), written as a pipeline:

- Select events passing the trigger **and** $p_T \ge 25$ inside the `"signal"` channel.
- Apply a conditional barrel/endcap scale factor in slot `0` (`2` if barrel, `3` if endcap).
- Fill two histograms in a single fused pass: `signal/pt` and `signal/njets`.
- Add a systematic: under variation `1`, $p_T$ is scaled up by 25%.

`varied v nominal shifted` is an ordinary expression. The analysis is run once nominally and once per variation it mentions, filling a separate copy of every histogram each time. Because the shifted `pt` is used in the cut as well as in the histogram, events can move in or out of the selection.

```agda
ptScaled : Expr Cols num
ptScaled = varied 1 (# "pt") (mul (# "pt") (lit (dec 125 2)))

demo : Analysis Cols
demo = buildAnalysis do
  inChannel "signal"
  require (andB (# "pass_trig") (ge ptScaled (litN 25)))
  applyCondSF (# "is_barrel") 0 (litN 2) (litN 3)
  fillHist "pt" ptAxis ptScaled
  fillHist "njets" nJetsAxis (# "njets")
```

`# "pt"` looks the column up at type-checking time: a misspelled name, or using a `bool` column as a number, does not typecheck. `demo` uses Agda's `do`-notation (from [`HEP.DSL.Surface`](../src/HEP/DSL/Surface.agda)). The `do` block builds a `Pipeline`, which `buildAnalysis` turns into an ordinary `Analysis`: first-order data that every backend can inspect. A pipeline is data too, so it can be named once and applied to several bodies with `runPipeline`.

`applyCondSF` is one weight that chooses, so what follows it runs once. `demoAnalysis` uses `condSF`, which runs the body once in each arm. The two mean the same (`HEP.Semantics.Step.meaning-condSF`).

---

## 2. Static Audit (Zero Events Run)

Calling `analyze` runs the path-sensitive `Static` algebra over `demo`. It extracts the output tensor schema (`hists`, `varIds`), all touched SF slots (`sfSlots`), and checks for double-counted scale factors (`hasDuplicateSF`).

`applyCondSF` weighs once, with a choice, so slot `0` is taken once and is **not** flagged as a duplicate:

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

## 3. Evaluation (`HEP.Backend.Eval`)

What an analysis means is [`HEP.Semantics.Specification`](../src/HEP/Semantics/Specification.agda). The evaluator used here computes its fills directly, and is proved to give the same ones (`embeds-stream`).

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
pt-fill njets-fill : Universe → _ → _ → _
pt-fill    u x w = mkFill "signal/pt"    u ptAxis    x (fromℕℚ w)
njets-fill u x w = mkFill "signal/njets" u nJetsAxis (fromℕℚ x) (fromℕℚ w)

nom up : Universe
nom = nothing
up  = just 1

_ : evalStream demo events ≡
      pt-fill nom (fromℕℚ 30) 2 ∷ njets-fill nom 2 2
    ∷ pt-fill up (toℚ (dec 375 1)) 2 ∷ njets-fill up 2 2
    ∷ pt-fill nom (fromℕℚ 35) 3 ∷ njets-fill nom 2 3
    ∷ pt-fill up (toℚ (dec 4375 2)) 3 ∷ njets-fill up 2 3
    ∷ pt-fill nom (fromℕℚ 60) 2 ∷ njets-fill nom 5 2
    ∷ pt-fill up (fromℕℚ 75) 2 ∷ njets-fill up 5 2
    ∷ pt-fill up (fromℕℚ 25) 3 ∷ njets-fill up 4 3    -- pt = 20 passes only when scaled
    ∷ pt-fill nom (fromℕℚ 90) 3 ∷ njets-fill nom 1 3
    ∷ pt-fill up (toℚ (dec 1125 1)) 3 ∷ njets-fill up 1 3
    ∷ []
_ = refl
```

Accumulating these fills on the two axes gives (variation slot `0` is nominal):

| Histogram | Var | Bin | `(sumw, sumw2, sumwx)` |
| --- | ---: | ---: | --- |
| `signal/pt` | 0 | 3 | `(5, 13, 165)` |
| `signal/pt` | 0 | 6 | `(2, 4, 120)` |
| `signal/pt` | 0 | 9 | `(3, 9, 270)` |
| `signal/pt` | 1 | 2 | `(3, 9, 75)` |
| `signal/pt` | 1 | 3 | `(2, 4, 75)` |
| `signal/pt` | 1 | 4 | `(3, 9, 131.25)` |
| `signal/pt` | 1 | 7 | `(2, 4, 150)` |
| `signal/pt` | 1 | 11 | `(3, 9, 337.5)` |
| `signal/njets` | 0 | 1 | `(3, 9, 3)` |
| `signal/njets` | 0 | 2 | `(5, 13, 10)` |
| `signal/njets` | 0 | 5 | `(2, 4, 10)` |
| `signal/njets` | 1 | 1 | `(3, 9, 3)` |
| `signal/njets` | 1 | 2 | `(5, 13, 10)` |
| `signal/njets` | 1 | 4 | `(3, 9, 12)` |
| `signal/njets` | 1 | 5 | `(2, 4, 10)` |

---

## 4. Lower to Real MLIR (`agda-mlir`)

`HEP.MLIR.LowerAnalysis` lowers `demo` to a kernel function with one fused `scf.for` loop. Its arguments are the schema's columns, the event weights, an index range, and the histogram and cutflow buffers it adds into. Tensor shapes and histogram/variation indices come from [`HEP.Backend.Plan`](../src/HEP/Backend/Plan.agda), and CSE (via `eqHEP`) shares repeated column loads and cuts:

A harness gets its MLIR from [`compile`](../src/HEP/MLIR/Compile.agda), which emits the scalar kernel, the batched one and `finalize`, or lists why it will not: a scale factor applied inside itself, one histogram with two axes, an axis with no bins, names that are ambiguous or not valid identifiers, two cutflow rows with one name in a channel. `demo` passes:

```agda
demo-passes : check demo ≡ []
demo-passes = refl

kernels : List Problem ⊎ String
kernels = compile (just 8) "demo" demo
```

The batched kernel is the same lowering at batch width 8 (`vector<8xf64>` / `vector<8xi1>`). Bin ranges come from the axes in the AST.

---

## 5. Compile and Run

```bash
cd agda-hep

# Typecheck everything, including this tutorial
make RAMLIMIT=4G check

# Compile the emitted kernels with MLIR/LLVM and compare them with the specification
make rt-test
```

`make rt-test` runs [`exe/Emit.agda`](../exe/Emit.agda), which writes the kernels and what the specification gives, then compiles and runs them from [`runtime/test_kernel.c`](../runtime/test_kernel.c). See [`backends.md`](backends.md) for the kernel's calling convention and what the test does and does not show.

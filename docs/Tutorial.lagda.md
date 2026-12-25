# `agda-hep` Tutorial: from analysis to MLIR

One example, end to end: define an analysis, inspect it without running events, evaluate it on eight events, and compile it. For what an analysis *means*, see the [introduction](Introduction.lagda.md).

Everything in this file is typechecked by Agda with `--without-K --safe`:

```agda
{-# OPTIONS --without-K --safe #-}

module Tutorial where

open import Data.Bool.Base using (true; false)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (just)
open import Data.Product using (_,_)
open import Data.String.Base using (String)
open import Data.Sum.Base using (_⊎_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import HEP.DSL.Types
open import HEP.DSL.Analysis using (Expr; Analysis; #_; lit; litN; varied; Param; param; up; nominal; _at_)
open import HEP.DSL.Notation using (_∧_; _≥_; _*_)
open import HEP.DSL.Surface
  using (buildAnalysis; inChannel; require; applyCondSF; fillHist; _>>_)
open import HEP.Backend.Static
  using (StaticReport; analyze; hists; sfSlots; varIds; hasDuplicateSF)
open import HEP.DSL.Point using (Point)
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

The selection is that of `demoAnalysis` in [`HEP.Examples.Toy`](../src/HEP/Examples/Toy.agda), written as a `do` block:

- in the channel `"signal"`, keep events that pass the trigger and have $p_T \ge 25$;
- apply a scale factor in the slot `id`: `2` in the barrel, `3` in the endcap;
- fill `signal/pt` and `signal/njets`;
- when the parameter `jes` is shifted, scale $p_T$ up by 25%.

`varied p s nominal shifted` is an ordinary expression: `shifted` where the parameter `p` is at the setting `s`, here `up` (+1), and `nominal` otherwise. A parameter `p` is a name, and equal names mean the same parameter. A point gives settings to parameters: `jes at up`. By default the analysis runs once nominally and once with each shift it mentions, alone, with its own copy of every histogram. The shifted `pt` is used in the cut too, so events can move in or out of the selection.

```agda
jes : Param
jes = param "jes"

ptScaled : Expr Cols num
ptScaled = varied jes up (# "pt") (# "pt" * lit (dec 125 2))

demo : Analysis Cols
demo = buildAnalysis do
  inChannel "signal"
  require (# "pass_trig" ∧ ptScaled ≥ litN 25)
  applyCondSF (# "is_barrel") "id" (litN 2) (litN 3)
  fillHist "pt" ptAxis ptScaled
  fillHist "njets" nJetsAxis (# "njets")
```

`# "pt"` looks the column up at type-checking time, so a misspelled name or a wrong type does not typecheck. The operators are in [`HEP.DSL.Notation`](../src/HEP/DSL/Notation.agda): `*`, `+`, the comparisons `≥ ≤ > < ==`, `¬`, `∧` and `∨`, from tightest to loosest. They have the standard library's names, so import the ones you use. The `do` block ([`HEP.DSL.Surface`](../src/HEP/DSL/Surface.agda)) builds a `Step` ([`HEP.DSL.Step`](../src/HEP/DSL/Step.agda)), and `buildAnalysis` turns it into an `Analysis`: first-order data that every backend can inspect.

`applyCondSF` is one weight that chooses, so what follows it runs once. `demoAnalysis` uses `condSF`, which runs the body once in each arm. The two mean the same (`HEP.Semantics.Step.meaning-condSF`).

---

## 2. Static report (no events run)

`analyze` ([`HEP.Backend.Static`](../src/HEP/Backend/Static.agda)) reads off the histograms and their axes, the variations, the scale-factor slots, and whether a slot is applied inside itself. Slot `0` is taken once here:

```agda
report : StaticReport
report = analyze demo

_ : hists report ≡ ("signal/njets" , nJetsAxis) ∷ ("signal/pt" , ptAxis) ∷ []
_ = refl

_ : sfSlots report ≡ "id" ∷ []
_ = refl

_ : varIds report ≡ (jes , up) ∷ []
_ = refl

_ : hasDuplicateSF report ≡ false
_ = refl
```

---

## 3. Evaluation (`HEP.Backend.Eval`)

The evaluator computes the fills directly, in `ℚ`. It is proved to give those of the [specification](../src/HEP/Semantics/Specification.agda) (`embeds-stream`). Take eight events:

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

The fills of `demo` are checked by `refl`. Each carries its point (`nominal` is the empty one):

```agda
pt-fill njets-fill : Point → _ → _ → _
pt-fill    u x w = mkFill "signal/pt"    u ptAxis    x (fromℕℚ w)
njets-fill u x w = mkFill "signal/njets" u nJetsAxis (fromℕℚ x) (fromℕℚ w)

nom jesUp : Point
nom = nominal
jesUp = jes at up

_ : evalStream demo events ≡
      pt-fill nom (fromℕℚ 30) 2 ∷ njets-fill nom 2 2
    ∷ pt-fill jesUp (toℚ (dec 375 1)) 2 ∷ njets-fill jesUp 2 2
    ∷ pt-fill nom (fromℕℚ 35) 3 ∷ njets-fill nom 2 3
    ∷ pt-fill jesUp (toℚ (dec 4375 2)) 3 ∷ njets-fill jesUp 2 3
    ∷ pt-fill nom (fromℕℚ 60) 2 ∷ njets-fill nom 5 2
    ∷ pt-fill jesUp (fromℕℚ 75) 2 ∷ njets-fill jesUp 5 2
    ∷ pt-fill jesUp (fromℕℚ 25) 3 ∷ njets-fill jesUp 4 3    -- pt = 20 passes only when scaled
    ∷ pt-fill nom (fromℕℚ 90) 3 ∷ njets-fill nom 1 3
    ∷ pt-fill jesUp (toℚ (dec 1125 1)) 3 ∷ njets-fill jesUp 1 3
    ∷ []
_ = refl
```

---

## 4. Lower to MLIR

A harness gets its MLIR from [`compile`](../src/HEP/MLIR/Compile.agda). It returns the scalar kernel, the batched one (here 8 events wide) and `finalize`, or the reasons it will not. `demo` passes:

```agda
demo-passes : check demo ≡ []
demo-passes = refl

kernels : List Problem ⊎ String
kernels = compile (just 8) "demo" demo
```

## 5. Compile and run

```bash
cd agda-hep

# Typecheck everything, including this tutorial
make RAMLIMIT=4G check

# Compile the emitted kernels with MLIR/LLVM and compare them with the specification
make rt-test
```

[`Language.md`](Language.md#kernels) says how to call the kernels, what is proved of them, and what is only tested.

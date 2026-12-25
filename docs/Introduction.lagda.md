# What an analysis means

Start here. The purpose of `agda-hep` is simulation-based inference: we cannot write down the probability of what a detector records, but we can simulate it, and construct from simulation how to infer parameters from data. [`Model.md`](Model.md) says what that whole pipeline means. Steps, analyses and kernels are its plumbing, and this page explains the mathematics under them by following one small analysis through one event. It assumes that you know what a cut and a histogram are, and nothing about categories.

The idea in one paragraph:

> An event is a row of values. A **step** (a cut, a weight, a calibration, a loop over jets) turns one row into some weighted rows, may record things on the way, and steps compose. An **analysis** is a step that passes no row on: it is built from histograms and cutflow rows by adding analyses together and putting steps in front of them. Its **meaning** is the bag of records it makes from an event. There is only one sensible way to define that meaning, and every output (fills, histogram bins, cutflows, compiled kernels) is computed from it.

The code blocks are checked by Agda when the library is built. An equation proved by `refl` is a computation that Agda has run.

```agda
{-# OPTIONS --without-K --safe #-}

module Introduction where

open import Data.Bool.Base using (true; false)
open import Data.List.Base using (List; []; _∷_; [_]; _++_; map; length)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 1ℚ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import HEP.Category.Fold using (mkMoments)
open import HEP.Core.Elaborate using (elaborate)
open import HEP.Core.Program using (binState; runEvents)
open import HEP.Core.Reducer using (mkCounts)
open import HEP.DSL.Types
open import HEP.DSL.Analysis hiding (tally)
open import HEP.DSL.Arrow
open import HEP.DSL.Generators
open import HEP.DSL.Notation using (_≥_; _*_)
open import HEP.DSL.Step using (Step; pass; _⨾_; whereˢ; arrˢ)
open import HEP.Semantics.Expr using (⟦_⟧⇒)
open import HEP.Examples.Jets using (Jets; JetFields; jes; jet; jetEvent; htAxis; metAxis)
open import HEP.Semantics using (_≋_)
open import HEP.Semantics.Meaning
open import HEP.Semantics.Observe using (module Output)
open import HEP.Semantics.Step using (rows; rows-⨾; recorded; meaning-⨾; ⨾-fuse; arr-where)
open import HEP.Semantics.Weighted using (extend)
open import HEP.Semantics.Meaning.Cutflow using (count)
open import HEP.Semantics.Specification using (meaningEvent)
open FreeAnalyses using (act)
```

## 1. Events and schemas

A **schema** lists the columns of an event. `Jets`, from [`HEP.Examples.Jets`](../src/HEP/Examples/Jets.agda), has a number `met`, a collection `jets` of at most 20 objects with a `pt` and a `btag`, and a flag `pass_trig`. The schema must say how many; of an event with more, only the first 20 are read. An **event** is one row of the schema, with a weight.

Our event has weight 2, `met` 40, two jets with `pt` 60 and 70, and passes the trigger:

```agda
q = fromℕℚ

event : Event Jets
event = jetEvent 2 40 ((60 , true) ∷ (70 , false) ∷ []) true
```

## 2. Steps

A **step** from a schema `Γ` to a schema `Δ` says what is done to an event before what follows it, which reads `Δ`. It is built from `pass`, which passes the row on, by putting *generators* in front:

| Generator | From one row, it gives |
|---|---|
| `keepᵍ c` | the row if it passes the cut `c`, otherwise nothing |
| `weighᵍ s w` | the row, with its weight multiplied by `w`. `s` names the scale factor |
| `arrᵍ f` | one new row, whose columns are computed by `f`: a calibration, or new variables |
| `bindᵍ es` | the row, with the values `es` put in front of it |
| `withinᵍ s` | the row, now in the channel `s` |
| `eachᵍ r es` | one row for each object of the collection `r`, with values `es` computed once |

The generators are in [`HEP.DSL.Generators`](../src/HEP/DSL/Generators.agda) and steps in [`HEP.DSL.Step`](../src/HEP/DSL/Step.agda). `guard`, `channel` and `each` are notation for `keepᵍ`, `withinᵍ` and `eachᵍ` in front of something. This step enters a channel, asks for the trigger, and then looks at each jet. `# "pass_trig"` is a scalar column by name, and `#* "jets"` a collection:

```agda
eachJet : Step Jets (inner JetFields Jets)
eachJet = channel "sr" (guard (# "pass_trig") (each (#* "jets") done pass))
```

A step takes a row to a *list of rows, each with a channel path and a weight*. `rows` gives this list. Its first argument is a point of parameter space, which says which systematics are shifted, and `nominal` is the empty one. On our event it gives two rows, one for each jet:

```agda
_ : map (λ { (label , o ∷ _) → label , o }) (rows nominal eachJet (row event))
    ≡ (([ "sr" ] , 1ℚ) , q 60)
    ∷ (([ "sr" ] , 1ℚ) , q 70)
    ∷ []
_ = refl
```

**In categorical terms.** Schemas and steps are a category: `_⨾_` joins two steps, joining is associative, and `pass` does nothing. Functions from rows to weighted lists of rows are another. There, composition runs the second function on every row the first one gave, multiplying the weights and joining the channel paths. `rows u` is a **functor** between them: *the meaning of two steps in a row is the composite of their meanings* (section 7).

**What this gives you.** A selection can be written once, named, and reused in front of anything. It means the same wherever it is used.

## 3. Analyses

An analysis records something: a histogram, or a row of a cutflow. These are the **leaves**. Everything else is built from them in two ways: `_∥_` puts analyses side by side, and a generator goes in front of an analysis. So steps and analyses are one kind of term, a **flow**: an analysis is a flow that only records, and a step may also `pass` rows on.

In the DSL one writes:

```agda
jetPt : Analysis Jets
jetPt =
  channel "sr"
    (whenAs "trigger" (# "pass_trig")
      (forEach "jets" (hist1D "pt" htAxis (# "pt"))))
```

This is not a second language. `channel`, `whenAs` and `forEach` are *notation* for the generators `withinᵍ`, `keepᵍ` and `eachᵍ` in front of an analysis (`whenAs` also puts a cutflow row called `trigger` beside the cut). The type `Analysis` *is* the type of these terms. For example:

```agda
_ : ∀ (c : Expr Jets bool) (a : Analysis Jets) → guard c a ≡ act (keepᵍ c) a
_ = λ c a → refl
```

**In categorical terms.** Two facts hold whatever an analysis records. Side by side, order does not matter, so analyses of one schema form a *commutative monoid*. And a step in front of `a ∥ b` is the step in front of each. A family of commutative monoids that steps act on like this is called a **presheaf** of commutative monoids on `𝕊`. Analyses are the **free** one on the leaves: they satisfy these laws, and no others.

## 4. The meaning

What should an analysis mean? Suppose we decide only what each *leaf* does to a row, and insist that the laws above are respected. Because analyses are free, that leaves **exactly one** choice for all the rest. This is `free` in [`HEP.Category.FreePresheaf`](../src/HEP/Category/FreePresheaf.agda).

A leaf makes one **record**: the channel path, the name, the value, and the weight. The meaning that follows from this is called `meaning`. `meaningEvent` applies it to an event:

```agda
opaque
  unfolding meaning

  _ : meaningEvent nominal jetPt event
      ≡ ticked [ "sr" ] "trigger" true (q 2)
      ∷ filled [ "sr" ] "pt" htAxis (q 60) (q 2)
      ∷ filled [ "sr" ] "pt" htAxis (q 70) (q 2)
      ∷ []
  _ = refl
```

One tick for the trigger, and one fill for each jet, at the event's weight. (`meaning` is opaque, so that proofs about it stay fast. The first two lines let Agda compute it here.)

Records form a **bag**: their order carries no meaning.

## 5. Moving an analysis along a step

`k ⨾ a` is the analysis `a` after the step `k`: `a` wherever `k` passes a row on. `meaning` is **natural** in this. In plain words:

> Putting a step in front of an analysis, and then running it on an event, records the same as running the step on the event, and then the analysis on every row it gives.

```text
        row  ────── the step, rows u k ─────▶  weighted rows
         │                                         │
  k ⨾ a, the analysis                       a, on each row,
  with the step in front                    added together,
         ▼                                  with what k records
      records  ═════════ the same bag ═════════ records
```

Both ways round the square give the same records. In Agda, `recorded u k` is what the step records by itself, such as a counted cut, `add` adds up over weighted rows, and `↭` is equality of bags:

```agda
moving : ∀ {Γ Δ} u (k : Step Γ Δ) (a : Analysis Δ) → ∀ w r
       → meaning u (k ⨾ a) w r
         ↭ recorded u k w r ++ Output.add Bag (meaning u a) w (rows u k r)
moving = meaning-⨾
```

There is one proof, for all steps at once. For a calibration it says that an analysis of calibrated events *is* an analysis of raw events. Here is one that doubles `met` when `jes` is shifted and leaves the other columns alone:

```agda
calibrate : Jets ⇒ Jets
calibrate = varied jes up (# "met") (# "met" * litN 2) ∷ᵉ #* "jets" ∷ᶜ # "pass_trig" ∷ᵉ []

metHist : Analysis Jets
metHist = hist1D "met" metAxis (# "met")

opaque
  unfolding meaning

  _ : meaning nominal (along calibrate metHist) ([] , q 2) (row event)
      ≡ [ filled [] "met" metAxis (q 40) (q 2) ]
  _ = refl

  _ : meaning (jes at up) (along calibrate metHist) ([] , q 2) (row event)
      ≡ [ filled [] "met" metAxis (q 80) (q 2) ]
  _ = refl
```

Here `along calibrate` is notation for `act (arrᵍ calibrate)`.

**What this gives you.** An analysis written for one schema can be run on another, given a step between them. Systematic variations need no special treatment: each has its own functor `rows u`, so nothing in one variation can depend on another.

## 6. Outputs

What an analysis keeps under one name from an event `e` is a finite bag of weighted values, `m e ∈ Bag(ℚ × Y)`. An **output** is a commutative monoid `N` and a function `φ : Bag(ℚ × Y) → N`. A **run** over a sample is the monoid homomorphism `Bag(Event) → N` with `e ↦ φ (m e)`. So an output is an integrand, and a run estimates its integral ([`HEP.Semantics.Run`](../src/HEP/Semantics/Run.agda)). The run adds over events. `φ` itself need not add within an event.

Cutflow rows and histogram bins are two outputs. A loss and its gradient are others, which a user writes with `keepAs` ([`HEP.DSL.Output`](../src/HEP/DSL/Output.agda)); kernels cannot compute those yet.

**A cutflow row** counts the ticks with its channel path and name. Here it is one event passing, none failing, with total weight 2 and 0:

```agda
opaque
  unfolding meaning

  _ : count ("sr" , "trigger") (meaningEvent nominal jetPt event) ≡ mkCounts 1 0 (q 2) (q 0)
  _ = refl
```

**A histogram bin** needs one more idea. The two jets of our event are not independent, so for the uncertainty they must not count as two independent entries. So a bin first adds up what *one event* puts in it, `y`, and then keeps `y` and `y²`. Both jets are in bin 2 (50 to 75), so `y = 4` and `y² = 16`. Squaring each fill would give 8, which is too small:

```agda
_ : binState "sr/pt" 2 (runEvents nominal (elaborate jetPt) (event ∷ []))
    ≡ mkMoments (q 4) (q 16) (q 260)
_ = refl
```

(The last number is `Σ wx`, for the mean.) Squaring is *not* a homomorphism, which is the mathematics saying that the boundary between events matters. Within an event we add, at its end we square, and over events we add again.

**What this gives you.** A run is a homomorphism over events, so a sample may be split into chunks and the results added, in any order. That is `hadd`. It is `run-++` and `run-↭`, for every output; for bins it is also `binState-++` in [`HEP.Semantics.PerEvent`](../src/HEP/Semantics/PerEvent.agda).

## 7. What this buys

### A functor: chains mean chains

`_⨾_` joins two steps. The rows of the joined step are those of the second run on every row that the first one gives:

```agda
chaining : ∀ {Γ Δ Θ} u (k : Step Γ Δ) (l : Step Δ Θ) r
         → rows u (k ⨾ l) r ≡ extend (rows u l) (rows u k r)
chaining = rows-⨾
```

So a step has no hidden state, and no knowledge of what came before it other than the row, the weight and the channel. You can understand a long selection by understanding its parts.

### A natural transformation: move the step, not the analysis

Section 5 calibrated one histogram. Here is the same statement for any analysis `a` at all, which Agda accepts without knowing what `a` is:

```agda
calibrated : ∀ (a : Analysis Jets) w r
           → meaning (jes at up) (along calibrate a) w r
             ≡ meaning (jes at up) a w (⟦ calibrate ⟧⇒ (jes at up) r)
calibrated a w r = meaning-arr (jes at up) calibrate a w r
```

On the left the calibration is part of the analysis, and runs on raw events. On the right the events were calibrated first, as in an ntuple made by somebody else. The two never disagree, so you may choose whichever is faster.

### A commutative monoid: one loop, not two

`eachJet` enters a channel, asks for the trigger, and loops over jets. Doing that twice, for two analyses, is the same as doing it once:

```agda
oneLoop : (a b : Analysis (inner JetFields Jets))
        → (eachJet ⨾ a ∥ eachJet ⨾ b) ≋ (eachJet ⨾ (a ∥ b))
oneLoop a b = ⨾-fuse eachJet
```

`≋` means that every event gives the same fills, up to order. The order does change: two loops fill all of `a` first, and one loop takes turns. That is why the monoid must be *commutative*, and why it matters that a histogram does not depend on the order of its fills.

### When the answer is no

The same mathematics says when a rearrangement is *wrong*. When `jes` is shifted, `calibrate` doubles `met` from 40 to 80. Whether our event passes `met ≥ 60` depends on whether the cut comes before or after:

```agda
met≥60 : Expr Jets bool
met≥60 = # "met" ≥ litN 60

_ : length (rows (jes at up) (arrˢ calibrate ⨾ whereˢ met≥60) (row event)) ≡ 1
_ = refl

_ : length (rows (jes at up) (whereˢ met≥60 ⨾ arrˢ calibrate) (row event)) ≡ 0
_ = refl
```

The law `arr-where` says exactly what is needed to swap them: a cut on the raw event that gives the same answer as the old cut gives on the calibrated one. Here it is `met≥60` with the calibration written into it. The proof is by computation, and then the swap is right for every analysis that follows:

```agda
raw≥60 : Expr Jets bool
raw≥60 = varied jes up (# "met") (# "met" * litN 2) ≥ litN 60

swap : (a : Analysis Jets)
     → ((arrˢ calibrate ⨾ whereˢ met≥60) ⨾ a) ≋ ((whereˢ raw≥60 ⨾ arrˢ calibrate) ⨾ a)
swap = arr-where calibrate met≥60 raw≥60 (λ { u (_ ∷ _ ∷ _ ∷ []) → refl })
```

This is worth having when the calibration is expensive and the cut removes most events. `oneLoop` has a "no" too: a step that records, such as a counted cut, would record twice if it were copied, so it does not distribute over `∥`. The last "no" is in section 6: squaring is not a homomorphism, so `Σy²` cannot be added up fill by fill.

## 8. Where to read next

- [`Tutorial.lagda.md`](Tutorial.lagda.md): from an analysis to a compiled kernel.
- [`Model.md`](Model.md): what the whole pipeline means, from parameters to inference.
- [`Language.md`](Language.md): the reference, with the laws and what is proved.

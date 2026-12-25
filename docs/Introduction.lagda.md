# What an analysis means

Start here. The purpose of `agda-hep` is simulation-based inference: we cannot write down the probability of what a detector records, but we can simulate it, and construct from simulation how to infer parameters from data. [`Model.md`](Model.md) says what that whole pipeline means. Steps, analyses and kernels are its plumbing, and this page explains the mathematics under them by following one small analysis through one event. It assumes that you know what a cut and a histogram are, and nothing about categories.

The idea in one paragraph:

> An event is a row of values. A **step** (a cut, a weight, a calibration, a loop over jets) turns one row into some weighted rows, and steps compose. An **analysis** is built from histograms and cutflow rows by adding analyses together and putting steps in front of them. Its **meaning** is the bag of records it makes from an event. There is only one sensible way to define that meaning, and every output (fills, histogram bins, cutflows, compiled kernels) is computed from it.

**Why bother with categories?** Because analysts already rely on facts such as these, usually without saying so:

- calibrating the events and then running an analysis is the same as running an analysis with the calibration built in;
- two histograms of the same jets need one loop, not two;
- a sample can be split into files and the results added.

In most frameworks each fact is a convention that every piece of code must keep. Here each follows from what kind of thing a step, an analysis or an output *is*, so it holds for every analysis you can write. The kinds have names, such as functor and natural transformation. Each name is a short way of saying "you may rearrange this, and nothing changes". Sections 2 to 6 introduce them one at a time, and section 7 collects what they buy.

The code blocks are checked by Agda when the library is built. An equation proved by `refl` is a computation that Agda has run.

```agda
{-# OPTIONS --without-K --safe #-}

module Introduction where

open import Data.Bool.Base using (true; false)
open import Data.List.Base using (List; []; _∷_; [_]; map; length)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 1ℚ)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans)
open import Categories.Category.Core using (Category)
open import Categories.Functor.Core using (Functor)
open import Categories.NaturalTransformation.Core using (NaturalTransformation)

open import HEP.Category.CMon using (CMon)

open import HEP.Category.Fold using (mkMoments)
open import HEP.Core.Elaborate using (elaborate)
open import HEP.Core.Program using (binState; runEvents)
open import HEP.Core.Reducer using (mkCounts)
open import HEP.DSL.Types
open import HEP.DSL.Analysis hiding (tally)
open import HEP.DSL.Arrow
open import HEP.DSL.Generators
open import HEP.DSL.Notation using (_≥_; _*_)
open import HEP.DSL.Step using (Step; via; _⨾_; whereˢ; arrˢ)
open import HEP.Semantics.Expr using (⟦_⟧⇒)
open import HEP.Examples.Jets using (Jets; JetFields; jes; jet; jetEvent; htAxis; metAxis)
open import HEP.Semantics using (_≋_)
open import HEP.Semantics.Generators
open import HEP.Semantics.Meaning
open import HEP.Semantics.Observe using (module Output; module Post)
open import HEP.Semantics.Step using (via-fuse; arr-where)
open import HEP.Semantics.Weighted using (extend)
open import HEP.Semantics.Meaning.Cutflow using (count)
open import HEP.Semantics.Specification using (meaningEvent)
open FreeAnalyses using (act)
```

## 1. Events and schemas

A **schema** lists the columns of an event. `Jets`, from [`HEP.Examples.Jets`](../src/HEP/Examples/Jets.agda), has a number `met`, a collection `jets` whose objects have a `pt` and a `btag`, and a flag `pass_trig`. An **event** is one row of the schema, with a weight.

Our event has weight 2, `met` 40, two jets with `pt` 60 and 70, and passes the trigger:

```agda
q = fromℕℚ

event : Event Jets
event = jetEvent 2 40 ((60 , true) ∷ (70 , false) ∷ []) true
```

## 2. Steps

A **step** from a schema `Γ` to a schema `Δ` says what is done to an event before anything is recorded. What follows it reads `Δ`. The basic ones are the *generators*:

| Generator | From one row, it gives |
|---|---|
| `keepᵍ c` | the row if it passes the cut `c`, otherwise nothing |
| `weighᵍ s w` | the row, with its weight multiplied by `w`. `s` names the scale factor |
| `arrᵍ f` | one new row, whose columns are computed by `f`: a calibration, or new variables |
| `bindᵍ es` | the row, with the values `es` put in front of it |
| `withinᵍ s` | the row, now in the channel `s` |
| `eachᵍ r es` | one row for each object of the collection `r`, with values `es` computed once |

Steps are chained with `◅`, and `ε` ends the chain. They are in [`HEP.DSL.Generators`](../src/HEP/DSL/Generators.agda). This one enters a channel, asks for the trigger, and then looks at each jet. `# "pass_trig"` is a scalar column by name, and `#* "jets"` a collection:

```agda
eachJet : Step Jets (inner JetFields Jets)
eachJet = withinᵍ "sr" ◅ keepᵍ (# "pass_trig") ◅ eachᵍ (#* "jets") done ◅ ε
```

All have the same form: they take a row to a *list of rows, each with a channel path and a weight*. `𝕄` gives this function for any chain. The last argument is a point of parameter space, which says which systematics are shifted, and `nominal` is the empty one. On our event it gives two rows, one for each jet:

```agda
_ : map (λ { (label , o ∷ _) → label , o }) (Functor.₁ (𝕄 nominal) eachJet (row event))
    ≡ (([ "sr" ] , 1ℚ) , q 60)
    ∷ (([ "sr" ] , 1ℚ) , q 70)
    ∷ []
_ = refl
```

**In categorical terms.** Schemas and chains of steps are a category, `𝕊`: chains can be joined, joining is associative, and the empty chain does nothing. Functions from rows to weighted lists of rows are another, `𝕂`. There, composition runs the second function on every row the first one gave, multiplying the weights and joining the channel paths. `𝕄 u` is a **functor** from `𝕊` to `𝕂`: *the meaning of two steps in a row is the composite of their meanings*.

**What this gives you.** A selection can be written once, named, and reused in front of anything. It means the same wherever it is used.

## 3. Analyses

An analysis records something: a histogram, or a row of a cutflow. These are the **leaves**. Everything else is built from them in two ways: `_∥_` puts analyses side by side, and a step goes in front of an analysis.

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

`meaning` is a **natural transformation**. In plain words:

> Putting a step in front of an analysis, and then running it on an event, is the same as running the step on the event, and then the analysis on every row it gives.

```text
        row  ────── the step, 𝕄 u k ──────▶  weighted rows
         │                                         │
  via k a, the analysis                     a, on each row,
  with the step in front                    added together
         ▼                                         ▼
      records  ═════════ the same bag ═════════ records
```

Both ways round the square give the same records. In Agda, `via k a` is `a` with the step `k` in front, `add` adds up over weighted rows, and `↭` is equality of bags:

```agda
moving : ∀ {Γ Δ} u (k : Step Γ Δ) (a : Analysis Δ) → ∀ w r
       → meaning u (via k a) w r ↭ Output.add Bag (meaning u a) w (Functor.₁ (𝕄 u) k r)
moving = transport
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

**What this gives you.** An analysis written for one schema can be run on another, given a step between them. Systematic variations need no special treatment: each has its own functor `𝕄 u`, so nothing in one variation can depend on another.

## 6. Outputs

Every output is a summary of the bag of records that respects adding bags: a **homomorphism** into some commutative monoid. It does not matter whether one summarises the bag at the end or adds up while going through the analysis. That is `Image.image` in [`HEP.Semantics.Meaning`](../src/HEP/Semantics/Meaning.agda), and it is why a kernel may accumulate as it goes.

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

**What this gives you.** Homomorphisms are what makes it correct to split a sample into chunks and add the results, in any order. That is `hadd`. For bins it is `binState-++` in [`HEP.Semantics.PerEvent`](../src/HEP/Semantics/PerEvent.agda).

## 7. What the categorical view buys you

Each question on the left is one that comes up in a real analysis. Each answer holds for *every* analysis, because it comes from the kind of thing involved and not from looking inside.

| You ask | Answer | Because |
|---|---|---|
| May I name a selection and reuse it anywhere? | yes | the meaning of steps is a **functor** |
| Is calibrating first the same as calibrating inside? | yes | the meaning of analyses is **natural** |
| Can two analyses share one loop over the jets? | yes | steps act on **commutative monoids** |
| Can I split the sample, and add the results? | yes | outputs over events are **homomorphisms** |
| May I move a cut before a calibration? | only if you rewrite the cut | they are different maps in `𝕂` |

### A functor: chains mean chains

`_⨾_` joins two steps. The meaning of the joined step is the second meaning run on every row that the first one gives:

```agda
chaining : ∀ {Γ Δ Θ} u (k : Step Γ Δ) (l : Step Δ Θ) r
         → Functor.₁ (𝕄 u) (k ⨾ l) r
           ≡ extend (Functor.₁ (𝕄 u) l) (Functor.₁ (𝕄 u) k r)
chaining u k l r =
  trans (Functor.homomorphism (𝕄 u) {f = k} {g = l} r)
        (∘-extend (Functor.₁ (𝕄 u) l) (Functor.₁ (𝕄 u) k) r)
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
        → (via eachJet a ∥ via eachJet b) ≋ via eachJet (a ∥ b)
oneLoop a b = via-fuse eachJet
```

`≋` means that every event gives the same fills, up to order. The order does change: two loops fill all of `a` first, and one loop takes turns. That is why the monoid must be *commutative*, and why it matters that a histogram does not depend on the order of its fills.

### Two ends: a profunctor

An analysis has an input end and an output end, and each can be extended on its own:

```text
raw event ──step──▶ event ══analysis══▶ records ──homomorphism──▶ result
          (goes in front)                        (goes behind)
```

At the input end things run *backwards*. A calibration takes raw events to calibrated ones, and so it takes an analysis of *calibrated* events to an analysis of *raw* ones. This is called contravariance. At the output end things run forwards: a way to summarise records turns an analysis that gives records into one that gives counts. Something with one end of each kind is called a **profunctor**. In Haskell, `dimap before after` extends both ends of one.

What this buys is that **the two ends do not interfere**. You may summarise and then add up over the rows of a step, or add up and then summarise. This says that a homomorphism `h` at the output end is natural in the input end:

```agda
output-end : ∀ {X} (h : Category._⇒_ CMon Bag X)
           → NaturalTransformation (Output.𝕆 Bag) (Output.𝕆 X)
output-end = Post.post
```

So the people who write calibrations and the people who write outputs need not know about each other. It is also why a kernel can keep running totals, and never store a list of records. (The library proves the two halves and that they commute, as above. It does not yet package them as an `agda-categories` profunctor.)

### When the answer is no

The same mathematics says when a rearrangement is *wrong*. When `jes` is shifted, `calibrate` doubles `met` from 40 to 80. Whether our event passes `met ≥ 60` depends on whether the cut comes before or after:

```agda
met≥60 : Expr Jets bool
met≥60 = # "met" ≥ litN 60

_ : length (Functor.₁ (𝕄 (jes at up)) (arrˢ calibrate ⨾ whereˢ met≥60) (row event)) ≡ 1
_ = refl

_ : length (Functor.₁ (𝕄 (jes at up)) (whereˢ met≥60 ⨾ arrˢ calibrate) (row event)) ≡ 0
_ = refl
```

The law `arr-where` says exactly what is needed to swap them: a cut on the raw event that gives the same answer as the old cut gives on the calibrated one. Here it is `met≥60` with the calibration written into it. The proof is by computation, and then the swap is right for every analysis that follows:

```agda
raw≥60 : Expr Jets bool
raw≥60 = varied jes up (# "met") (# "met" * litN 2) ≥ litN 60

swap : (a : Analysis Jets)
     → via (arrˢ calibrate ⨾ whereˢ met≥60) a ≋ via (whereˢ raw≥60 ⨾ arrˢ calibrate) a
swap = arr-where calibrate met≥60 raw≥60 (λ { u (_ ∷ _ ∷ _ ∷ []) → refl })
```

This is worth having when the calibration is expensive and the cut removes most events. The other "no" is in section 6: squaring is not a homomorphism, so `Σy²` cannot be added up fill by fill.

### The primitives, by what they are

| Primitive | What it is | What you may do |
|---|---|---|
| `_⨾_` | composition in `𝕊` | regroup a chain; cut it and name the parts |
| `guard`, `withSF`, `channel`, `each`, `along` | a step acting on analyses, at the input end | move it onto the events; share it between analyses |
| `_∥_`, `empty` | the commutative monoid of analyses | reorder and regroup; drop what is empty |
| `hist1D`, `tally` | leaves | choose what they mean: the rest follows |
| a variation `u` | a choice of functor, `𝕄 u` | treat each variation as an analysis of its own |
| counts, sums | homomorphisms, at the output end | split the work, and add the results |

### Why it scales

Suppose there are ten kinds of step and five kinds of output. If each pair can interact, there are fifty cases to get right, and a new step adds five more. Here a step is described once, by the rows it gives, and an output once, by how it adds, and the naturality above covers every pair.

That is the state of the mathematics. The code is close to that. The evaluators read a step only through its rows, so they need nothing new. A new step still says a few things about its syntax, such as which variations it reads and how to rename it, proves that they agree with its rows, and gives its lowering into the core ([the list](Categories.md#adding-a-generator-or-a-leaf)).

## 8. From here to a kernel

```text
DSL = terms  ──meaning──▶  bag of records  ──homomorphisms──▶  fills, bins, cutflow
     │                                                                  ║
     └──elaborate──▶ core ──lower──▶ kernel ─────────────────────────▶  the same bins
```

| Claim | Status |
|---|---|
| Fills, bins and the cutflow are *defined* from `meaning` | `HEP.Semantics.Specification` |
| The evaluator's fills are those, in the same order | proved: `embeds-event`, `embeds-stream` |
| The cutflow evaluator agrees. The keys must be distinct, which `compile` checks | proved: `cutflow-event`, `cutflow-stream` |
| The core's bins agree | proved: `binState-content` |
| The core emits the records of `meaning`, in order, if the keys are distinct | proved: `core-meaning` |
| The kernel fills what the specification says, for an analysis that compiles | proved, in a model of the MLIR operations: `kernel-bin-spec`, `kernel-cut-spec` |
| The printed MLIR and the compiled code do the same | tested: `make rt-test` |

**What is the definition.** [`HEP.Semantics.Specification`](../src/HEP/Semantics/Specification.agda): each output is an image of `meaning`. The evaluator [`HEP.Backend.Eval`](../src/HEP/Backend/Eval.agda) is a fast way to compute the same, and is proved to.

**What is missing.** "The good jets" can be a value that folds and loops use ([`HEP.DSL.Collection`](../src/HEP/DSL/Collection.agda)), but an arrow cannot yet pass it to an existing analysis. Results are not yet typed, so ratios, efficiencies and merged bins are outside the library.

## 9. Words

| Word | Here |
|---|---|
| category | things, and arrows between them that compose. `𝕊`: schemas and steps |
| functor | a translation that respects composition. `𝕄 u`: from steps to functions on rows |
| commutative monoid | things that can be added in any order, with a zero: bags, histograms, counts |
| homomorphism | a map that respects adding: a sum, a count, a projection |
| presheaf (of commutative monoids) | one commutative monoid for each schema, which steps act on backwards |
| contravariant | running backwards: a step from `Γ` to `Δ` takes analyses of `Δ` to analyses of `Γ` |
| profunctor | something with an input end and an output end, each of which can be extended without disturbing the other |
| free | satisfying the laws and nothing else, so that choosing what leaves mean decides everything |
| natural transformation | a map between presheaves that respects steps: transport |

## 10. Where to read next

- [`Tutorial.lagda.md`](Tutorial.lagda.md): using the DSL, from an analysis to a compiled kernel.
- [`Model.md`](Model.md): what the whole pipeline means, from parameters to inference.
- [`Categories.md`](Categories.md): the design, the table of laws, and how to add a construct.
- [`Semantics.md`](Semantics.md): what each construct of the DSL means, and the laws for rewriting analyses.

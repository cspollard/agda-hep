# What an analysis means

Start here. This page explains the mathematics under `agda-hep` by following one small analysis through one event. It assumes that you know what a cut and a histogram are, and nothing about categories.

The idea in one paragraph:

> An event is a row of values. A **step** (a cut, a weight, a calibration, a loop over jets) turns one row into some weighted rows, and steps compose. An **analysis** is built from histograms and cutflow rows by adding analyses together and putting steps in front of them. Its **meaning** is the bag of records it makes from an event. There is only one sensible way to define that meaning, and every output (fills, histogram bins, cutflows, compiled kernels) is computed from it.

The code blocks are checked by Agda when the library is built. An equation proved by `refl` is a computation that Agda has run.

```agda
{-# OPTIONS --without-K --safe #-}

module Introduction where

open import Data.Bool.Base using (true; false)
open import Data.List.Base using (List; []; _∷_; [_]; map)
open import Data.Maybe.Base using (nothing; just)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 1ℚ)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Categories.Functor.Core using (Functor)

open import HEP.Category.Fold using (mkMoments)
open import HEP.Core.Elaborate using (elaborate)
open import HEP.Core.Program using (binState; runEvents)
open import HEP.Core.Reducer using (mkCounts)
open import HEP.DSL.Types
open import HEP.DSL.Analysis hiding (tally)
open import HEP.DSL.Arrow
open import HEP.Examples.Jets using (Jets; JetFields; jet; jetEvent; htAxis; metAxis)
open import HEP.Semantics.Generators
open import HEP.Semantics.Mean
open import HEP.Semantics.Mean.Cutflow using (count)
open import HEP.Semantics.Mean.Embed using (embed)
open import HEP.Semantics.Mean.Eval using (meanEvent)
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

A **step** from a schema `Γ` to a schema `Δ` says what is done to an event before anything is recorded. What follows it reads `Δ`. There are five basic ones, the *generators*:

| Generator | From one row, it gives |
|---|---|
| `keep c` | the row if it passes the cut `c`, otherwise nothing |
| `weigh w` | the row, with its weight multiplied by `w` |
| `arr f` | one new row, whose columns are computed by `f`: a calibration, or new variables |
| `within s` | the row, now in the channel `s` |
| `over r` | one row for each object of the collection `r` |

Steps are chained with `◅`, and `ε` ends the chain. This one enters a channel, asks for the trigger, and then looks at each jet:

```agda
eachJet : Jets ⇒ˢ inner JetFields Jets
eachJet = within "sr" ◅ keep (# "pass_trig") ◅ over (there here) ◅ ε
```

All five have the same form: they take a row to a *list of rows, each with a channel path and a weight*. `𝕄` gives this function for any chain. The last argument is a systematic variation, and `nothing` is the nominal one. On our event it gives two rows, one for each jet:

```agda
_ : map (λ { (label , o ∷ _) → label , o }) (Functor.₁ (𝕄 nothing) eachJet (row event))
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

`channel`, `whenAs` and `forEach` are the generators `within`, `keep` and `over`, in friendlier clothes. `whenAs` also adds a cutflow row called `trigger`. `embed` writes the analysis in terms of generators and leaves.

**In categorical terms.** Two facts hold whatever an analysis records. Side by side, order does not matter, so analyses of one schema form a *commutative monoid*. And a step in front of `a ∥ b` is the step in front of each. A family of commutative monoids that steps act on like this is called a **presheaf** of commutative monoids on `𝕊`. Analyses are the **free** one on the leaves: they satisfy these laws, and no others.

## 4. The meaning

What should an analysis mean? Suppose we decide only what each *leaf* does to a row, and insist that the laws above are respected. Because analyses are free, that leaves **exactly one** choice for all the rest. This is `free` in [`HEP.Category.FreePresheaf`](../src/HEP/Category/FreePresheaf.agda).

A leaf makes one **record**: the channel path, the name, the value, and the weight. The meaning that follows from this is called `mean`. `meanEvent` applies it to an event:

```agda
opaque
  unfolding mean

  _ : meanEvent nothing jetPt event
      ≡ ticked [ "sr" ] "trigger" true (q 2)
      ∷ filled [ "sr" ] "pt" htAxis (q 60) (q 2)
      ∷ filled [ "sr" ] "pt" htAxis (q 70) (q 2)
      ∷ []
  _ = refl
```

One tick for the trigger, and one fill for each jet, at the event's weight. (`mean` is opaque, so that proofs about it stay fast. The first two lines let Agda compute it here.)

Records form a **bag**: their order carries no meaning.

## 5. Moving an analysis along a step

`mean` is a **natural transformation**. In plain words:

> Putting a step in front of an analysis, and then running it on an event, is the same as running the step on the event, and then the analysis on every row it gives.

```agda
moving : ∀ {Γ Δ} u (k : Γ ⇒ˢ Δ) (a : Term Δ) → ∀ w r → _
moving = transport
```

There is one proof, for all steps at once. For a calibration it says that an analysis of calibrated events *is* an analysis of raw events. Here is one that doubles `met` in variation 1 and leaves the other columns alone:

```agda
calibrate : Jets ⇒ Jets
calibrate = varied 1 (# "met") (mul (# "met") (litN 2)) ∷ᵉ there here ∷ᶜ # "pass_trig" ∷ᵉ []

metHist : Term Jets
metHist = leaf (hist "met" metAxis (# "met"))

opaque
  unfolding mean

  _ : mean nothing (act (arr calibrate) metHist) ([] , q 2) (row event)
      ≡ [ filled [] "met" metAxis (q 40) (q 2) ]
  _ = refl

  _ : mean (just 1) (act (arr calibrate) metHist) ([] , q 2) (row event)
      ≡ [ filled [] "met" metAxis (q 80) (q 2) ]
  _ = refl
```

**What this gives you.** An analysis written for one schema can be run on another, given a step between them. Systematic variations need no special treatment: each has its own functor `𝕄 u`, so nothing in one variation can depend on another.

## 6. Outputs

Every output is a summary of the bag of records that respects adding bags: a **homomorphism** into some commutative monoid. It does not matter whether one summarises the bag at the end or adds up while going through the analysis. That is `Image.image` in [`HEP.Semantics.Mean`](../src/HEP/Semantics/Mean.agda), and it is why a kernel may accumulate as it goes.

**A cutflow row** counts the ticks with its channel path and name. Here it is one event passing, none failing, with total weight 2 and 0:

```agda
opaque
  unfolding mean

  _ : count ("sr" , "trigger") (meanEvent nothing jetPt event) ≡ mkCounts 1 0 (q 2) (q 0)
  _ = refl
```

**A histogram bin** needs one more idea. The two jets of our event are not independent, so for the uncertainty they must not count as two independent entries. So a bin first adds up what *one event* puts in it, `y`, and then keeps `y` and `y²`. Both jets are in bin 2 (50 to 75), so `y = 4` and `y² = 16`. Squaring each fill would give 8, which is too small:

```agda
_ : binState "sr/pt" 2 (runEvents nothing (elaborate jetPt) (event ∷ []))
    ≡ mkMoments (q 4) (q 16) (q 260)
_ = refl
```

(The last number is `Σ wx`, for the mean.) Squaring is *not* a homomorphism, which is the mathematics saying that the boundary between events matters. Within an event we add, at its end we square, and over events we add again.

**What this gives you.** Homomorphisms are what makes it correct to split a sample into chunks and add the results, in any order. That is `hadd`.

## 7. From here to a kernel

```text
DSL  ──embed──▶  terms  ──mean──▶  bag of records  ──homomorphisms──▶  fills, bins, cutflow
 │                                                                              ║
 └──elaborate──▶ core ──lower──▶ kernel ───────────────────────────────▶  the same bins
```

| Claim | Status |
|---|---|
| The fills are the fill records of `mean`, in the same order | proved: `embeds` |
| Each cutflow entry counts the ticks with its key. The keys must be distinct, which `compile` checks | proved: `cutflow-event`, `cutflow-stream` |
| Each bin is the sum of the event's records, ended per event | proved: `binState-mean` |
| The core emits the records of `mean`, in order, if the keys are distinct | proved: `core-mean` |
| The kernel fills what the core says | proved, in a model of the MLIR operations: `kernel-bin` |
| The printed MLIR and the compiled code do the same | tested: `make rt-test` |

**What is still in the way.** The library was built before this picture was clear. The evaluator [`HEP.Backend.Eval`](../src/HEP/Backend/Eval.agda) is still the specification, and `mean` is proved to agree with it. The DSL is a datatype of its own, connected to the free presheaf by `embed`. And several laws still have their own proofs from before. [`Meaning.md`](Meaning.md) is the plan for changing this.

**What is missing.** "The good jets" cannot yet be a value that an analysis passes on. Results are not yet typed, so ratios, efficiencies and merged bins are outside the library.

## 8. Words

| Word | Here |
|---|---|
| category | things, and arrows between them that compose. `𝕊`: schemas and steps |
| functor | a translation that respects composition. `𝕄 u`: from steps to functions on rows |
| commutative monoid | things that can be added in any order, with a zero: bags, histograms, counts |
| homomorphism | a map that respects adding: a sum, a count, a projection |
| presheaf (of commutative monoids) | one commutative monoid for each schema, which steps act on backwards |
| free | satisfying the laws and nothing else, so that choosing what leaves mean decides everything |
| natural transformation | a map between presheaves that respects steps: transport |

## 9. Where to read next

- [`Tutorial.lagda.md`](Tutorial.lagda.md): using the DSL, from an analysis to a compiled kernel.
- [`Categories.md`](Categories.md): the full design, with the laws and where each is proved. It takes a more general view of a step's effect: any monad, where this page fixes a weight and a variation. But its steps give at most one row, and it treats a loop as part of the analysis. Here a loop is a step that gives many rows.
- [`Semantics.md`](Semantics.md): what each construct of the DSL means, and the laws for rewriting analyses.
- [`Meaning.md`](Meaning.md): the plan to make this page the definition, and not only a theorem.

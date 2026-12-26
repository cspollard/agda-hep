# The language

The reference for analyses: what they are, what they mean, which laws hold, and how they become kernels. [`Model.md`](Model.md) says what they are for. For a first look read the [introduction](Introduction.lagda.md) or the [tutorial](Tutorial.lagda.md). Read this before adding a construct.

## Two kinds of thing

| Kind | What it is | Code |
|---|---|---|
| **Pure map** | a function of one row: an expression, a fold over a collection, a selection of objects, an arrow between schemas | `HEP.DSL.{Expr,Point,Fold,Collection,Arrow}` |
| **Flow** | reads a row, keeps values under names, and may pass rows on | [`HEP.DSL.Step`](../src/HEP/DSL/Step.agda), [`HEP.DSL.Analysis`](../src/HEP/DSL/Analysis.agda) |

A flow is built from leaves (a value kept under a name for an output, such as a histogram fill or a cutflow row; and `pass`, which passes the row on), `empty`, `a ∥ b`, and a generator in front of a flow: a cut, a weight, a calibration, a loop over objects ([`HEP.DSL.Generators`](../src/HEP/DSL/Generators.agda)). `k ⨾ l` puts `l` wherever `k` passes a row on.

- An **analysis**, `Analysis Γ`, is a flow that passes nothing on.
- A **step**, `Step Γ Δ`, may pass on rows of `Δ`, each with a channel path and a weight. It may record on the way, such as a counted cut, and may branch and rejoin. A `do` block builds one.
- A step is **silent** if it records nothing, and **plain** if it is one path of cuts, weights and arrows.

**A new construct** is a derived form with laws if what exists can say it, and otherwise a pure map, a generator or an output. What combines results after a run, such as an efficiency, is outside an analysis.

## The meaning

`meaning u a` ([`HEP.Semantics.Meaning`](../src/HEP/Semantics/Meaning.agda)) is the bag of records that `a` makes from one event at the point `u` of parameter space. `Analysis` is the free presheaf of commutative monoids on the leaves, so what each leaf means fixes all of it, and `meaning` is natural: what `k ⨾ a` records is what `k` records, and what `a` records on the rows that `k` passes on (`meaning-⨾`).

**Outputs and runs** ([`HEP.Semantics.Run`](../src/HEP/Semantics/Run.agda)). The records of one name are a bag of weighted values, `m e ∈ Bag(ℚ × Y)`. An *output* is a commutative monoid `N` and a function `φ : Bag(ℚ × Y) → N`. A *run* is the monoid homomorphism `Bag(Event) → N` with `e ↦ φ (m e)`, so a run estimates the integral of an integrand ([`Model.md`](Model.md), §3). For every output a run adds over chunks of a sample, in any order, and is the only homomorphism extending `e ↦ φ (m e)`. Keeping everything, `N = Bag(Bag(ℚ × Y))`, is an output that every other factors through.

**The event is the unit.** `φ` need not be a homomorphism within an event. A bin first adds up what one event puts in it, `y`, and keeps `(y, y², Σwx)`; squaring each fill is wrong when an event fills a bin twice. One input row is one event.

**Writing an output** ([`HEP.DSL.Output`](../src/HEP/DSL/Output.agda), [`HEP.Semantics.Written`](../src/HEP/Semantics/Written.agda)). Some `φ` have a syntax: a homomorphism `Bag(ℚ × Y) → (cells → ℚᵏ)`, followed in each cell by a function that sends 0 to 0, which is checked on the expressions. Both may read inputs that all events share. A histogram bin and a cutflow row are two such, and the specification's are proved to be their runs ([`HEP.Semantics.Meaning.Output`](../src/HEP/Semantics/Meaning/Output.agda)). A leaf, `keepAs name output values`, keeps values under a name. The specification ([`HEP.Semantics.Specification`](../src/HEP/Semantics/Specification.agda)) gives fills, bins, cutflows, whose rows are read off the syntax, and the content of a written output (`observed`). Kernels compute only histograms and cutflows.

**Integrals and their covariances** ([`HEP.DSL.Blocks`](../src/HEP/DSL/Blocks.agda)). A *declaration* is part of the definition of an analysis. It says which integrals of the kept values are wanted, at which points, and which distribution stands for what a sample tells of them:

```agda
correlated (bins nominal "pt" x ∷ bins (jes at up) "pt" x ∷ [])   -- a Gaussian, with every covariance
  ∷ independent (bins nominal "met" y ∷ [])                       -- one Gaussian on the line for each bin
  ∷ exact (bins nominal "njets" z ∷ []) ∷ []                      -- the estimates alone
```

Integrals in one block may be correlated, across names and points. Covariances between blocks are *set to zero* and not tracked. That is a choice, not a fact: blocks share events. An event gives one vector `x(e)`, and a run keeps `n`, `Σx` and the blocks of `Σ x⊗x`. The result is a distribution, the product over the blocks ([`HEP.Stats.Blocks`](../src/HEP/Stats/Blocks.agda)), and any family with a meaning as an *approximation* ([`HEP.Stats.Approximation`](../src/HEP/Stats/Approximation.agda)) can be used, such as the bootstrap. The Gaussian is a parameter there; one with this mean and covariance exists on the `ℝᵈ` of `qbs` ([`HEP.QBS.Instance.Gaussian`](../src/HEP/QBS/Instance/Gaussian.agda)). What is said of one block does not depend on the others (`first-block`, `other-blocks`). Without a declaration, `standard` is meant: each bin alone, as histograms keep today. Kernels do not read declarations yet.

**A collection has a maximum**, which its schema gives: `"jets" ∶* JetFields atMost 20` is the lists of at most 20 objects. There is no default. An input may have more; it is truncated once, to the first 20 in its order, before anything else (`truncate`, [`HEP.DSL.Types`](../src/HEP/DSL/Types.agda)), and an analysis means what it does on that event. So a selection selects among those 20. How many events of an input are truncated is a run of its own, for each collection and whatever the analysis ([`HEP.Semantics.Truncation`](../src/HEP/Semantics/Truncation.agda)). Arrows and renamings pass a collection on at the same maximum or a larger one. The number of values that an analysis keeps for an output of one event is then bounded by its syntax ([`HEP.Semantics.Bounded`](../src/HEP/Semantics/Bounded.agda)).

**Parameters and points.** A systematic is a parameter, which is its name: equal names are the same parameter, as in HistFactory. A point gives integer settings to finitely many parameters, and nominal is the empty point. `varied p s a b` is `b` where `p` is at the setting `s ≠ 0`, and `a` otherwise, anywhere in an expression; `varied±` is the up/down pair. The meaning is defined at any point, and depends only on the parameters that the analysis mentions (`meaning-agree`). By default a run is at nominal, and at each shift that is mentioned, alone; kernels run only those. A scale-factor slot has a name of its own, and is not a parameter.

## Laws

`≋` ([`HEP.Semantics`](../src/HEP/Semantics.agda)) is equal fills up to order, in every context and at every point. It is a congruence, and gives equal bins. It says nothing of cutflows, which have their own equality `≋ᶠ`.

| Law | Names |
|---|---|
| `∥` is a commutative monoid | `∥-assoc`, `∥-identityˡ`, `∥-comm` |
| `⨾` is associative, with unit `pass`. Equalities of syntax | `⨾-assoc`, `⨾-identityˡ`, `⨾-identityʳ` |
| Every step keeps `≋` | `⨾-cong` |
| A silent step keeps `empty` and `∥`: one loop, not two | `⨾-empty`, `⨾-∥`, `⨾-fuse` |
| Plain steps keep these for cutflows too | `⨾-congᶠ`, `⨾-emptyᶠ`, `⨾-fuseᶠ` |
| Cuts and weights commute; two cuts are one, and two weights are their product | `⨾-comm`, `where-where`, `weigh-weigh` |
| An arrow passes a cut or a weight that reads the same after it | `arr-where`, `arr-weigh` |
| Selections of selections are one; looping over a selection is looping, then cutting | `select-fuse`, `forEachIn-meaning` |
| Outputs add over chunks of a sample, in any order | `binState-++`, `binState-↭` |

They are in `HEP.Semantics.{Laws,Step,Collection,PerEvent}` and `HEP.DSL.Step`.

**What does not hold:**

- **`≋` says nothing of written outputs** either: it is about fills.
- **A step that records does not distribute over `∥`**: a count would be recorded twice. Counted cuts cannot be reordered either ([`StepTests`](../test/StepTests.agda)).
- **Composing after a step that passes rows on in two branches copies what follows** into each, and so into the kernel. A cutflow row in what follows is then repeated, and `check` refuses it.
- **Weights are never merged by addition.** `Σw²` depends on the entries.
- **A definition is never substituted into the body of a fold.** It is bound first, so arrows compose as steps (`arr f ⨾ arr g`) and not as one arrow.
- **`weighAll` over a selection leaves out the objects that failed.** For an inefficiency, take the product over the source: `weighAll s (from "jets") (ite keep sf ineff)`.
- **A shift can hide another** at a point with both: `varied jes up (varied jer up pt smeared) scaled` ignores `jer` where `jes` is shifted. Nothing refuses this yet.
- **That a scale factor is applied once** is checked on the syntax (`HEP.Backend.Check`), and is not part of the meaning.

## Kernels

[`compile`](../src/HEP/MLIR/Compile.agda) returns MLIR, or the reasons it will not. An analysis becomes guarded, weighted emissions into reducers ([`HEP.Core`](../src/HEP/Core/Elaborate.agda)), and these are lowered through `agda-mlir`. The calling convention is in [`hep_rt.h`](../runtime/hep_rt.h).

- A kernel *adds* into its buffers, so runs over parts of a sample merge. Call `@name_finalize` after merging: it copies nominal into the rows that a shift cannot change.
- Collections are ragged arrays, with any number of objects in an event. The kernel's loops stop at the maximum, and `@name_truncated` counts the events that have more. Offsets are not checked.
- Where an event may fill a histogram twice, the kernel keeps the event's total in a scratch that is zeroed on every call. Do not call such a kernel on a few events at a time.

| Claim, over exact numbers | Status |
|---|---|
| The evaluators give the specification | proved: `embeds-stream`, `cutflow-stream` |
| The core emits for the fills and ticks of `meaning`, and nothing for a written output, which `compile` refuses | proved: `core-meaning`, `checked-lowered`, `checked-records` |
| The buffers hold the specified bins and cutflow, for the truncated events, if `compile` accepts and the columns hold the input | proved in a model of the MLIR operations: `kernel-bin-spec`, `kernel-cut-spec` |
| `@name_truncated` gives the specified counts | proved in such a model: `counts-correct` |
| The printed text, the toolchain and floating point | **tested only**, by `make rt-test` |

Kernels use `f64`, so a value next to a cut or a bin edge may fall on the other side.

## Adding a generator or an output

A new output is written in the language if it can be, with no new construct. A named one that kernels know is a constructor of `Outputˢ` (`HEP.DSL.Output`), with its meaning as a written output (`asWritten`) and its accumulation in the core. A generator needs:

1. Its syntax and the facts about it: `HEP.DSL.Generators`.
2. Its meaning, one clause: `gen` in `HEP.Semantics.Generators`.
3. Its lowering: `HEP.Core.Elaborate`. If the core cannot say it, the core, the lowering and their proofs change too.
4. That these agree: `HEP.Semantics.Constructs`, and `HEP.Semantics.{Step,Bridge}` for a plain generator.
5. A pattern synonym in `HEP.DSL.Analysis`, and in `HEP.Transform.Optimize` whether it can be pruned or simplified.

Agda's coverage check asks for nearly all of this, and `meaning-⨾` and the laws of `∥` then hold at once. **Nothing checks that `slotsᵍ` reports a scale factor.** There is one leaf and one kind of record, `keptʳ`: a name, the output, the values and a weight.

# agda-hep: notes for agents

An Agda DSL for HEP analyses with proofs, compiled through MLIR. **The purpose is simulation-based inference** ([`docs/Model.md`](docs/Model.md)): read that first. **The means is an algebra of analyses.** Read [`docs/Language.md`](docs/Language.md) before adding a construct or touching the DSL, its meaning or the rewrites, and [`docs/STYLE.md`](docs/STYLE.md) for Agda style, module-size, and performance rules. [`docs/roadmap.md`](docs/roadmap.md) is the plan, and `NEXT.md`, if there is one, the immediate next step. [`README.md`](README.md) has the layout.

## State

The loop over events is built, and so is the theory from simulation to a likelihood (`HEP.Stats`, over the interfaces `Measures` and `Processes`, which `qbs` satisfies: `HEP.QBS.Instance`), with one example (`HEP.Examples.Counting`). `HEP.Stats.Model` is an older toy.

- An output is `(N , φ)` with `φ : Bag(ℚ × Y) → N`, and a run is the homomorphism over events (`HEP.Semantics.Run`). One leaf keeps a value under a name. `HEP.DSL.Output` writes some outputs; kernels compute only histograms and cutflows.
- `Analysis` is the free presheaf of commutative monoids on the leaves and generators of `HEP.DSL.Generators`. `guard`, `each`, `hist1D` and the rest are pattern synonyms for its terms. There is one type, `Flow` (`HEP.DSL.Step`): it reads a row, records, and may pass rows on. An `Analysis` passes nothing on; a `Step` may, and `⨾` puts a flow after it. A `do` block builds a step.
- `meaning` (`HEP.Semantics.Meaning`) is the one meaning. `HEP.Semantics.Specification` defines fills, bins and cutflows as images of it. `Eval`, `Cutflow`, the core and the kernels are proved to agree (`HEP.Semantics.Meaning.*`, `HEP.MLIR.KernelSpec`).
- A histogram bin holds `Σy²` with `y` an event's total (`binState`). Kernels use a per-event scratch for the histograms in `needScratch`.
- Arrows between schemas are one generator, `arrᵍ`. Only `elaborate` turns one into a binding (`define`) and a renaming.
- A systematic is a setting of a parameter, which is its name (`HEP.DSL.Param`); a point (`HEP.DSL.Point`) gives settings to finitely many, and `varied p s a b` is `b` where `p` is at `s ≠ 0`. A scale-factor slot is a `String`, and not a parameter. The meaning is defined at any point, but `compile` runs the default ones only, each shift alone. Points as an input are on the roadmap.
- A collection has a maximum in its schema, `"jets" ∶* JetFields atMost 20`, required. A row holds a list of at most that many (`AtMost`, with an irrelevant proof; `objects` is the list). An input is a `RawEvent`, and `truncate` makes the `Event` that is read; truncation is nowhere else, and a selection comes after it. In a renaming a collection comes from a `Within`: one with the same maximum or a smaller one, which loops use.
- A declaration (`HEP.DSL.Blocks`) says which integrals are wanted and in which blocks they are correlated; `HEP.Stats.{Approximation,Blocks}` make a distribution of them. The Gaussian of a run exists on the `ℝᵈ` of `qbs` (`HEP.QBS.Instance.Gaussian`), and not yet as an `Approximation`, whose spaces are discrete. `compile` does not read declarations yet (`Written` is to be replaced by it, `docs/roadmap.md`); `HEP.MLIR.Trial.Declared` does for single-point blocks, tested in `make trial`.
- A selection of a collection is a value (`HEP.DSL.Collection`), with folds and loops as derived forms.
- `HEP.MLIR.Compile.compile` is the only way to a kernel, and refuses flagged analyses. `HEP.MLIR.Trial` is a new lowering on trial (`docs/roadmap.md`), using three accumulation ways (`direct`, `carried`, `paired`, with no scratch buffers): its expressions, folds and scopes are proved (`HEP.MLIR.Trial.Scopes`), single-point declaration kernels are built and tested (`HEP.MLIR.Trial.Declared`), and event-update correctness (`Trial.Statement`) is being proved. Of it, `compile` uses only the dictionary, for `@name_truncated` (`HEP.MLIR.Truncated`).

A fresh checkout needs `git submodule update --init` (not recursive: the submodules' own submodules, `agda-logic`, `agda-nn` and a second `agda-reals`, are not used by what we import). Agda finds the standard library and `agda-categories` through `~/.agda/libraries`; `agda-hep.agda-lib` includes the submodules.

## Commands

```bash
make RAMLIMIT=4G check   # layout rule, library, tests, tutorial, executables (~30 s incremental)
make qbs                 # the instance from qbs, not part of check (minutes the first time)
make rt-test             # compile kernels with LLVM/MLIR 23 and compare with the specification
make trial               # rt-test, and the same for the kernels on trial (HEP.MLIR.Trial)
```

`make rt-test` finds LLVM through `brew --prefix llvm`, or `LLVM_BIN=...`. CI (`.github/workflows/check.yml`) runs the first three and not `make trial`, using a prebuilt Agda from `wenkokke/setup-agda` on `ubuntu-22.04`, as `agda-reals` and `agda-mlir` do. A run takes about 9 minutes without cached interfaces.

## Rules

- `--without-K --safe` everywhere except the executables. Core directories do not import submodules or `HEP.MLIR` (`make layout`).
- Do not edit `deps/*`: they are separate repositories.
- `HEP.Semantics.Specification` is the specification of fills, histogram bins and cutflows: images of `meaning`, and runs of outputs. It must not import `HEP.Backend.Eval` or `HEP.Backend.Cutflow`, even indirectly. A change to meaning starts at `meaning` (`records` and `gen`) and the specification, then the laws, then the evaluators and the core with their agreement proofs (`HEP.Semantics.Meaning.*`), then the lowering, then `rt-test`.
- Describe semantics in mathematical language, in documents, module comments and names: say which set, monoid, homomorphism, kernel or integral a thing is, and then how it is written or computed. A syntax is a way to write some of these things, never their definition.
- Say what is proved and what is only tested.
- Do not over-document. A document gives the big picture and points to code; details go in module comments. Plans go in `docs/roadmap.md`, and are deleted when finished, as git keeps them. Only the immediate next step goes in `NEXT.md` at the root of the main checkout: a note for an agent starting fresh, ignored by git, and replaced when its work is done. A new document needs the user's agreement.
- A new construct is a pure map, a step or an output (`docs/Language.md`), and comes with its meaning and its laws. In the syntax a step is a new generator (`HEP.DSL.Generators`), with one clause in `gen` (`HEP.Semantics.Generators`); an output is written in `HEP.DSL.Output`, with no new leaf. That file also lists what else it needs. Weights multiply and are never merged by addition (`Σw²`).
- New test modules are `test/*Tests.agda`; `make check` picks them up. `HEP.Everything` is generated, do not edit it.

## Things that cost time

- Without K, matching two indexed values (e.g. two `Ref Γ τ`) can fail to unify; compare at different indices and recover equality with UIP on the index (see `HEP.DSL.Equality`).
- `HEP` (the umbrella) clashes with `IO`: hide `when`, `_>>_` as appropriate.
- A fold that runs over events should read a generator only through `gen` and a leaf only through `payloadˡ`, so the variation guarantees of `meaning` (`HEP.Semantics.Meaning.Nominal`) carry over to it.
- Harnesses get MLIR from `compile`. A new way for an analysis to be unrunnable needs a `Problem` in `HEP.Backend.Check` and a case in `test/CheckTests.agda`.
- `Stores` (`HEP.MLIR.Correct`) is about truncated events; the hypothesis of the theorems of `KernelSpec` is `Holds` (`HEP.MLIR.Input`), about the input.
- Kernels take two output buffers, histograms and cutflow. The cutflow rows must stay in `cutSites` order.
- Kernels leave variation slots they do not reach empty; `emitFinalize` fills them. A new backend or harness must call it.
- MLIR text: a scalar boolean constant is `arith.constant true` with no type.
- A bound value has no input buffer and may hide a column of the same name, so loops take it as an operand, by position. Only `rt-test` checks the printed text: exercise bound values in folds and `each`.
- The DSL's `bind` clashes with the monad's in `HEP.Variation`, which `HEP` exports as `bindᵛ`. Pattern synonyms cannot be overloaded with constructors, so the core's are `onlyIf`, `forObjects` and `define`; nor do they take the schema as `{Γ}`.
- Laws of steps: `⨾-cong` holds of every step; `empty` and `∥` need a `Silent` one (records nothing); laws for cutflows need a `Plain` one (one path of cuts, weights, arrows). The notation of `HEP.DSL.Analysis` builds steps too, so its `empty` and `∥` have an implicit leaf family: write `Analysis Γ ∋ empty`, not `empty {Γ}`.
- Kernels are printed by `emitKernel` using `agda-mlir`'s block printer and CSE, not `Codegen.Prog`, which cannot take function arguments.
- `runtime/test_kernel.c` and `exe/Emit.agda` hard-code the columns of `HEP.Examples.Toy` and `HEP.Examples.Jets`; a new column or schema needs both (in C, a wrapper macro per schema).
- Do not carry the output tensors through the loop over events: with `each` loops inside, one-shot bufferization takes exponential time. `emitKernel` puts the body in a private function on the buffers.
- `meaning` is opaque. Reason by its equations (`meaning-keep`, `meaning-arr`, …); unfolding it in proofs makes checking many times slower. Tests say `opaque unfolding meaning`.
- Treat all generators alike where possible: match `act g a` and ask `g` for a fact (`HEP.DSL.Generators`, `HEP.Semantics.Constructs`). A catch-all is only for a default that is sound for any generator to come. `usesᵍ-unlisted` checks `varsᵍ` against `usesᵍ`; nothing checks that `slotsᵍ` reports a scale factor.
- Before writing a general definition or lemma, look in `agda-categories` and the standard library.
- Type-checking does not validate emitted MLIR. Run `make rt-test` after any change under `HEP/MLIR`.
- A new `ΣHEP` operation needs a case in `HEP.MLIR.Model`, and a change to the lowering a matching change to `HEP.MLIR.Correct`.
- Proofs about `sem (lowerProgram …)` or rationals can exhaust the heap when an implicit argument is left to unification: give summands and predicates explicitly, and use helper lemmas instead of `with` or `rewrite` on large goals. A `with` normalises the goal: in `HEP.Semantics.Meaning.Lands`, moving the case split to a lemma about arbitrary Booleans took the check from 4.9 GB to 0.6. Evaluating the model on concrete events inside Agda does not fit in 6 GB.

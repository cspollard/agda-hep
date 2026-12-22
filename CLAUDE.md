# agda-hep: notes for agents

An Agda DSL for HEP analyses with proofs, compiled through MLIR. **The goal is an algebra of analyses**: steps are Kleisli arrows of weighted bags, analyses are observations of them in commutative monoids, transport is precomposition. Read [`docs/Categories.md`](docs/Categories.md) before adding any construct. Read [`README.md`](README.md) for the layout, [`docs/roadmap.md`](docs/roadmap.md) for what is next and what is open, [`Audit.md`](Audit.md) for known weaknesses, and [`docs/Semantics.md`](docs/Semantics.md) before touching the DSL or rewrites.

## State

Phases A–C, systematic variations (`varied`) and cutflows (Agda and kernels) are done, as are steps D0 to D3 of Phase D (collection columns with a general `fold`, per-object programs with `forEach`, ragged arrays in kernels): `Analysis` elaborates into a reducer core (`HEP.Core`), which the kernels are lowered from, and `HEP.MLIR.Kernel` proves the lowering against a model of the operations. Compilation is checked (`HEP.MLIR.Compile.compile`, which refuses flagged analyses). A histogram bin means `Σy²` per event (`binState`), and kernels compute that: for the histograms `needScratch` lists, through a per-event scratch. The step calculus is done (`Step`, `⨾`, `via`; `Counted` steps for cutflow rows; `HEP.Semantics.Step` has the laws). An analysis moves to another schema by renaming (`HEP.DSL.Rename`) or along an arrow (`HEP.DSL.Arrow`; `arr`, `letˢ` and `along` in `HEP.DSL.Step`), which binds the arrow's scalar columns (`bind`) and renames; `HEP.Semantics.Transport` proves what it does, and kernels lower `bind` as a `let`. One meaning ([`docs/Meaning.md`](docs/Meaning.md)) is at stage M1: a cutflow row is a channel path and a name carried by `tally`, and fills, cutflows, core emissions and histogram bins are proved to be images of `mean` (`HEP.Semantics.Mean`), the natural transformation out of the free presheaf of commutative monoids on leaves. `Eval` is still the specification. Next is M2 (each law proved once), then M3, then collections as values and typed results, before the host interface: the order is in [`docs/roadmap.md`](docs/roadmap.md), "Next steps". A fresh checkout needs `git submodule update --init`.

## Commands

```bash
make libraries STDLIB=<agda-stdlib v2.3> CATEGORIES=<agda-categories>   # once
make RAMLIMIT=4G check   # layout rule, library, tests, tutorial, executables (~30 s incremental)
make rt-test             # compile kernels with LLVM/MLIR 23 and compare with Eval
```

`make rt-test` finds LLVM through `brew --prefix llvm`, or `LLVM_BIN=...`. CI (`.github/workflows/check.yml`) runs both, using a prebuilt Agda from `wenkokke/setup-agda` on `ubuntu-22.04`, as `agda-reals` and `agda-mlir` do. A run takes about 9 minutes without cached interfaces.

## Rules

- `--without-K --safe` everywhere except the executables. Core directories do not import submodules or `HEP.MLIR` (`make layout`).
- Do not edit `deps/*`: they are separate repositories.
- `HEP.Backend.Eval` is the specification of fills and cutflows, and `binState` (`HEP.Core.Program`) of what a histogram bin holds. A change to meaning starts there, then the laws, then the core (`HEP.Core`, with `HEP.Semantics.Core`), then the lowering, then `rt-test`.
- Say what is proved and what is only tested.
- A new construct is a pure map, a step or an observation (`docs/Categories.md` §3), and comes with its meaning and its laws. Weights multiply and are never merged by addition (`Σw²`).
- New test modules are `test/*Tests.agda`; `make check` picks them up. `HEP.Everything` is generated, do not edit it.

## Things that cost time

- Without K, matching two indexed values (e.g. two `Ref Γ τ`) can fail to unify; compare at different indices and recover equality with UIP on the index (see `HEP.DSL.Equality`).
- `HEP` (the umbrella) clashes with `IO`: hide `when`, `_>>=_`, `_>>_` as appropriate.
- A fold that runs over events should be a `ValueAlg` (or be proved equal to one), so the variation guarantees in `HEP.Semantics.Dependence` apply to it.
- Harnesses get MLIR from `compile`. A new way for an analysis to be unrunnable needs a `Problem` in `HEP.Backend.Check` and a case in `test/CheckTests.agda`.
- Kernels take two output buffers, histograms and cutflow. The cutflow rows must stay in `cutSites` order.
- Kernels leave variation slots they do not reach empty; `emitFinalize` fills them. A new backend or harness must call it.
- MLIR text: a scalar boolean constant is `arith.constant true` with no type. Batched values print as `vector<Bxt>` although their `agda-mlir` object type says `tensor`.
- A bound value has no input buffer and may hide a column of the same name, so loops take it as an operand, by position. Only `rt-test` checks the printed text: exercise bound values in folds and `each`, scalar and batched.
- The constructor `bind` clashes with the monad's in `HEP.Variation`, which `HEP` exports as `bindᵛ`.
- Kernels are printed by `emitKernel` using `agda-mlir`'s block printer and CSE, not `Codegen.Prog`, which cannot take function arguments.
- `runtime/test_kernel.c` and `exe/Emit.agda` hard-code the columns of `HEP.Examples.Toy` and `HEP.Examples.Jets`; a new column or schema needs both (in C, a wrapper macro per schema).
- Do not carry the output tensors through the loop over events: with `each` loops inside, one-shot bufferization takes exponential time. `emitKernel` puts the body in a private function on the buffers.
- `mean` is opaque. Reason by its equations (`mean-keep`, `mean-arr`, …); unfolding it in proofs makes checking many times slower. Tests say `opaque unfolding mean`.
- A new `Analysis` constructor also needs cases in `HEP.Semantics.Mean.{Embed,Cutflow,Core,Eval}`.
- Before writing a general definition or lemma, look in `agda-categories` and the standard library.
- Type-checking does not validate emitted MLIR. Run `make rt-test` after any change under `HEP/MLIR`.
- A new `ΣHEP` operation needs a case in `HEP.MLIR.Model`, and a change to the lowering a matching change to `HEP.MLIR.Correct`.
- Proofs about `sem (lowerProgram …)` or rationals can exhaust the heap when an implicit argument is left to unification: give summands and predicates explicitly, and use helper lemmas instead of `with` or `rewrite` on large goals. Evaluating the model on concrete events inside Agda does not fit in 6 GB.

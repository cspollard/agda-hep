# agda-hep audit

Scope: `src/`, `test/`, `exe/`, `runtime/`, `Makefile`, `libraries`, `docs/`, `README.md`.
`deps/*` was not audited. I read all the core and DSL/backend modules and the main MLIR lowerings. I skimmed the Reals/Jet/QBS adapters and the docs.

## 0. Summary

The core idea is good and worth sharpening. `Analysis` is a deep-embedded, selective-style AST. Backends are `AnalysisAlg R` catamorphisms. The same AST lowers to a reference evaluator, a static schema/SF audit, and real MLIR through `agda-mlir`.

The repo grew by accretion, though. Three things stand out:

1. **The build is currently red.** `make check` fails (see §1).
2. **The "big picture" in the README is not what the code does.**
   - Several headline modules (`Variation`, `ScaleFactor`, `Selective`, `Moore`, `Fold`, `TypedExpr`) are not connected to the `Analysis` pipeline.
   - Three overlapping lowering paths exist (`VectorIR`, `MLIRBridge`, `MLIR.Lower*`).
   - There are two expression languages.
3. **The DSL is a demo, not yet a language.**
   - The event schema is hard-coded.
   - Histograms have no axis range.
   - Variations and SFs are tags with no semantics.
   - There is a semantic false-positive in the duplicate-SF check.

Recommended order of work is in §9.

---

## Status (Phases A–C complete)

Phases A–C (§10.6) are done. §1–§8 below describe the code as it was audited. State of each item:

| Item | Status |
|---|---|
| 1.1 `fillHist` clash / red build | **Fixed.** `Fold.fillHist` renamed `fillBin`; `make check` is green. |
| 1.2 `HEP.agda` omits `StaticProofs` | **Fixed.** `HEP.Everything` is now generated (`make everything`). |
| 1.3 duplicate-SF false positive | **Fixed.** Siblings may share a slot; only nesting is flagged. Invariant documented in `Static.agda` and `docs/backends.md`. |
| 1.4 `Cutflow.onBranch` | **Fixed.** Records pass/fail like `when`. |
| 1.5 same-name histograms | **Detected, not rejected.** `hasHistConflict` flags differing axes; merging still happens. |
| 1.6 nested `withVar` | **Detected.** `hasNestedVar`; rule: nested scopes are an error. |
| 1.7 Bool/number conflation, §2.1 two languages | **Fixed.** One typed `Expr Γ τ`; `TypedExpr` deleted. |
| 1.9, §2.3 axes | **Fixed.** `Axis` in `hist1D`; `BinTable` and the `[0,100]` default are gone. Still 1D only. |
| 1.10 ℕ weights | **Fixed.** Oracle and cutflow use `ℚ`; exact decimal literals. |
| §2.2 hard-coded schema | **Fixed** for scalar columns (`Schema`, `# "name"`). Collections are Phase D. |
| §3 third lowering, duplicated helpers | **Done.** `Backend.Plan`; one width-generic `MLIR.LowerAnalysis`; `VectorIR` → `DSL.Show`; `MLIRBridge` deleted. |
| Found in B: kernels ignored the event weight | **Fixed.** |
| Found in B: `StaticProofs` proved a copy of `findHistIdx`, not the lowering's | **Fixed.** It now imports `Plan`'s. |
| Found in B: emitted kernels were not linkable and discarded the histogram; `rt-test` did not run them | **Fixed** for analysis kernels; `rt-test` compiles them and compares with `Eval`. Stats kernels still do not link. |
| §4 hand-copied C test vectors, §9.7 generate them from Agda | **Done** (`exe/Emit.agda`). |
| 1.8 numeric domains | Docs now call `rt-test` differential testing. The numeric model is still unstated (Phase C/§5). |
| §2.5 `GStep` comment | **Fixed** (comment now says it is ungraded). |
| §6 `Agda.md`, README table, roadmap | **Done.** `Agda.md` is `docs/Design-notes.md`; README has a layer map; roadmap refreshed. |
| §7 hard-coded `libraries`, CI, untracked files, `.gitignore`, `html` vs `check`, one Agda run, generated test list, tutorial checked, `agda-lib` include, HTTPS submodules | **Done.** CI is written but untested. |
| §7 `emit` target, test split by module, `clean` of nested `_build`, trimming unused `qbs` submodule | Open. |
| §4 proofs/tests gaps, §5 `docs/Semantics.md`, §3 module restructure, §8 stubs | Open (Phases B–F). |

Phase C (§10.1): denotation, `≋`, the laws and proof-carrying `share` / `fuseCuts` are in `HEP.Semantics*` and `docs/Semantics.md`. Still open there: variation semantics, an SF-invariant theorem, and §2.6 (`Selective` and `Fold` are still unused by the pipeline).

Next: Phase D (jagged collections).

---


## 1. Correctness and breakage (fix first)

| # | Issue | Where |
|---|---|---|
| 1.1 | **`make check` fails.** `HEP.agda` re-exports both `HEP.Category.Fold` (which defines `fillHist`) and `HEP.DSL.Surface` (which also defines `fillHist`): *"Multiple definitions of fillHist"* at `src/HEP.agda:14`. `Tests.agda` and `exe/Main.agda` both `open import HEP`, so neither can be checked. The `MLIRTests`, `PillarTests` and `DeepTests` files do pass when checked individually, so the damage is limited to the umbrella module. Rename one (e.g. `Fold.fillBin` / `Surface.fillHist`) or stop re-exporting `Fold` wholesale. The `_>>=_` / `_>>_` clash in `Surface` is already patched around with `hiding` in `Main.agda`, which is a smell. | `src/HEP.agda`, `Category/Fold.agda:88`, `DSL/Surface.agda` |
| 1.2 | **`HEP.agda` omits `StaticProofs`**, and `Everything.agda` is the only place it is imported. Harmless, but see §3 on having one umbrella. | `src/HEP.agda` |
| 1.3 | **Duplicate-SF detector flags legitimate fan-out.** `mergePar` reports `hasDuplicateSF` when two *sibling* analyses touch the same slot. But `a ∥ b` evaluates both on the same event with the same context (`Eval.onPar`), so `withSF 0 w h₁ ∥ withSF 0 w h₂` applies the SF once to each histogram, which is fine. Real double-counting is *nesting* (`withSF k (… withSF k …)`), which `addSF` already catches. The check also fires on `channelsWithLabels`, `channelWithCut` and `condSF`, because those duplicate their `body` into every channel or branch. So a channel body containing an SF is flagged as a duplicate. Decide the intended semantics and write down the invariant (see §5). Then either drop the overlap test in `mergePar` or restrict it to paths that actually share a weight accumulator. | `Backend/Static.agda:mergePar` |
| 1.4 | **`Cutflow.onBranch` records nothing.** The doc/README say every `when`/`branch` records pass/fail. `onBranch` just picks a side, so a branch cut leaves no entry and the failing side's SF weight is lost. That is exactly the inefficiency-SF case the module exists for. | `Backend/Cutflow.agda` |
| 1.5 | **Same-name histograms alias silently.** `unionHists` merges same-path histograms with `max` bins, and `findHistIdx` returns the first match. Two `hist1D "pt"` with different bin counts in one channel produce one tensor slot but two different `binIndex nBins` calls. Eval would treat them as two separate fills. Reject this in the static pass (an error value in `StaticReport`) instead of merging. `StaticProofs` proves "no duplicates", but only because duplicates are merged away, which hides the semantic difference. | `Static.agda`, `StaticProofs.agda` |
| 1.6 | **Nested `withVar` semantics differ per backend.** Eval, Kernel, Batch and VectorIR use the innermost variation. Static takes the union of all. Cutflow ignores it. Pick one rule (probably "innermost wins" or "nested is an error") and enforce it in Static. | all backends |
| 1.7 | **Boolean/number conflation in `Expr`.** `Eval` coerces `vBool`↔`vNat` (`asNat`, `asBool`), and the MLIR lowerings encode booleans as f64 0/1 (`andB` = `mulF64`, `notB` via `cmpGe`). `ite` on a numeric condition, `add` of booleans, `litB` as a number all "work". That is why the C runtime test agrees today, but it means `Expr` has no type discipline and the lowering is only correct for the 0/1 subset. It also shows up in the two disagreeing pretty-printers: `VectorIR.showExpr` says `arith.addi`, `TypedExpr.showTExpr` says `arith.addf`. See §2.1. | `DSL/Analysis.agda`, `Backend/Eval.agda`, `MLIR/Lower*.agda` |
| 1.8 | **Numeric domains differ without being stated.** The oracle is exact `ℕ` (truncating, no division). MLIR is `f64`. The "equivalence" proven by `rt-test` is on a few hand-chosen events, not a theorem. The docs should say plainly that this is differential testing, not verification. `ite` on f64 conditions differs near zero, etc. | `runtime/test_equiv.c`, docs |
| 1.9 | `hist1D` has no axis range, so `binIndex nBins` is called with no `lo`/`hi`. The scalar `LowerKernel` path has no range at all. Only `LowerBatch` has a side `BinTable` keyed by path string, with a silent default of `[0,100]` for anything missing. Range belongs in the AST (see §2.3). | `LowerKernel.agda`, `LowerBatch.agda` |
| 1.10 | `Eval` weights are `ℕ` and `onSF` multiplies by an `ℕ`. Real SFs are fractional. The test oracle therefore cannot represent most real analyses. | `Backend/Eval.agda` |

## 2. DSL design gaps

### 2.1 Two expression languages
`Expr` (untyped, in `Analysis`) and `TExpr Γ τ` (typed, context-indexed, `letIn`) coexist. Only `Expr` feeds any backend. `TExpr` is used only for `BTy` in `MLIRBridge`; its evaluator and pretty-printer are exercised only by tests. Its header says lowering "is a direct 1-to-1 structural map", but no such lowering exists.

Recommendation: make **one** typed expression language the source of truth and delete the other. `Analysis` should be parameterised over it (`Analysis Γ`), or the typed form should be the only `Expr`. The `Optimize` soundness proofs (which currently have to reason about `asNat`/`asBool` coercions) become much simpler with well-typed terms. `Optimize.agda` already hints at this: "simpNat for numeric positions, simpBool for boolean positions".

### 2.2 Hard-coded event schema
`Expr` has `varPt`, `varNJets`, `varTrig`, `varBarrel`. `Event W` has exactly those fields (plus `etaBin`, `weight`). The MLIR signature has `loadEvent : IDX → F64 × F64 × I1 × I1`, and `hep_events_t` in C has the same fixed columns. Adding a branch means editing the AST, `ExprAlg`, every backend, `Sig`, the C runtime and the C test.

Recommendation: parameterise on a `Schema` (a `List (String × BTy)` of columns). `col : Ref Schema τ → Expr Γ τ` replaces the four named leaves. `loadEvent` becomes schema-indexed. The C side takes `hep_events_t` as a column array. This is the single biggest step from demo to usable library.

### 2.3 Histograms
Only 1D, no range, no overflow/underflow policy, bin count `ℕ`. `Hist n W` in `Category.Fold` is length-indexed, but the DSL's `hist1D` carries only a bare `ℕ`. Add an axis record `Axis = (nBins, lo, hi)` to the AST. Consider whether the first-class thing is a *fill* (observable and weight) while axis and name live in a schema. Either way, the number of histograms and their shapes should be one static object consumed by Static, Lower, the tensor allocation and the C runtime.

### 2.4 Variations and scale factors have no semantics
- `withVar v` only *tags* fills. Nothing in `Expr` can depend on the variation, so every variation slot of the output tensor holds the same numbers as nominal. Real systematics need either an `Expr` form like `varied v e₁ e₂`, or a `Variation n`-valued weight or column. `HEP.Variation` (`Variation n A = Var n → A`, a nice Reader-style object) is not used by the DSL at all. It is used only by `Stats.Model`.
- `withSF k w` takes an `ℕ` slot id. `HEP.ScaleFactor` offers a type-level `SFSlots n` bitmask with `Disjoint` proofs and `combineSF!`. That static guarantee is the repo's stated selling point (README intro), but the DSL uses neither it nor anything isomorphic. It re-implements the check *dynamically* in `Static`. So there are two disconnected models of the same concept.

Pick one story:
- (a) **Scale factors live in the AST** and the static pass is the checker. Then `ScaleFactor.agda` is a side demo; move it to `Examples/` or delete it. Make the checker's invariant precise (§1.3).
- (b) **Typed slots**: `Analysis (sfs : SFSlots n)` indexed, so double counting is a type error. This is more ambitious and more in the spirit of the README. It is also harder, with `branch`, `∥` and nesting each needing a typing rule.

I recommend (a) now, with a theorem relating `analyze`'s `hasDuplicateSF` to an `Eval`-level statement ("every fill's weight uses each slot at most once"). Do (b) only if there is appetite.

### 2.5 Duplication in the surface layer
`channelsWithLabels`, `channelWithCut` and `condSF` copy the `body` AST into each channel or branch. For N channels × M-histogram body, the AST, the static report and the lowered code grow N×M, with no sharing. Add an explicit `Analysis` constructor or a hash-consing/DAG pass if bodies get big. `GStep` is a writer/continuation wrapper with a comment claiming it "statically tracks systematic variation & SF slot usage". It doesn't: `GStep` carries no grading. Rename it or add the grading.

### 2.6 `Selective`, `Moore`, `Fold`: not in the pipeline
- `Category/Selective.agda`: `ConstSelective` is advertised as "the foundation of our Static backend", but `Static` is a plain `AnalysisAlg`. Nothing instantiates `Selective`. It has no laws and no instance beyond `Const`/`Id`.
- `Category/Moore.agda`: nothing in `Analysis` goes through Moore machines. `Analysis` → Moore is the natural *semantic* link (`Eval` is morally `Analysis → Moore Event (List Fill)`), and a proof that `Eval` factors through `histMoore` would make the categorical story real. Today it's an unrelated utility with a couple of `refl` lemmas.
- `Category/Fold.agda`: `Hist`, `NumOps`, `fillHist` are used only by `TypedExpr` (for `NumOps`) and tests. `NumOps` duplicates `RingOps` in `Physics/Kinematics.agda` (and `LikelihoodOps.ring`). One numeric-ops record should serve everywhere.

Either connect these (see §3, "semantic spine") or move them under `Examples/` or an `Experimental/` namespace so readers don't take them as load-bearing.

## 3. Module structure

Current picture (arrows = imports):

```
Variation, ScaleFactor, Selective, Moore ─ (only tests / Stats)
DSL.{Types,Analysis,Algebra} ─► Backend.{Static,Eval,Cutflow,VectorIR} ─► Transform.Optimize
                             └► MLIR.{LowerAnalysis,LowerKernel,LowerBatch}
Backend.MLIRBridge ─► VectorIR, Static, TypedExpr      (a dead end; nothing imports it except HEP.agda)
Stats.Model ─► Variation ─► MLIR.{LowerStats,StatsAD}  (a separate stack, shares nothing with Analysis)
Physics.{Kinematics,IRCSafety} ─► Reals/*, Jet/*, QBS/*  (a third stack)
```

The library is really **three unrelated stacks** joined by `Everything.agda`:
1. the analysis DSL and its backends,
2. the stats model and its lowering,
3. kinematics/IRC adapters.

Nothing connects `Event` to `LVec`, or histogram output to `StatTemplate`. This is the biggest "big picture" gap: the project statement ("analysis → histograms → likelihood, all lowered together") is not realised in the types. The obvious bridge is `Analysis` output (`StaticReport.hists` × variations) → `StatTemplate nVars nBins`. Even a single function and test that does this would justify the structure. Likewise `Event` has no 4-vectors, so `Physics.Kinematics` cannot feed any `Expr` observable.

Concrete changes:

- **Delete or demote the third lowering.**
  - `VectorIR` renders strings of strings (`ifStmt : String → …`), which cannot be checked by anything.
  - `MLIRBridge` mirrors `agda-mlir`'s `Scalar` type that you now import for real, so its own comment ("keeps core free of agda-reals… eventual adapter") is stale.
  - `TensorPlan` in `MLIRBridge` is recomputed independently as `nv/nh/nb` in both `LowerKernel` and `LowerBatch`.
  - Keep one `TensorPlan` (from `StaticReport`) in `Backend.Static` or a new `Backend.Plan`, and have the Lower modules consume it. `VectorIR.emitKernel` is still handy for `exe/Main` pretty-printing; keep it as a debug printer, not a "backend", or generate it from the real IR.
- **De-duplicate helpers.** `joinPath` is copy-pasted in Eval, Cutflow, VectorIR, LowerKernel and LowerBatch. `maxBinsOf`, `findHistIdx`, `findVarIdx` are copy-pasted in Kernel and Batch. Extract `HEP.Backend.Plan` / `HEP.DSL.Path` once. Two copies of the Kernel and Batch `AnalysisAlg` differ only in the expression/mask algebra (scalar vs `B`-wide). Parameterise one lowering over a small "ops" record (`mulF`, `andI1`, `select`, `splat`, …) and instantiate it twice. Then `LowerBatch` stops being a ~220-line fork.
- **Expression lowering duplication** is the same shape: `lowerExprAlg` vs `lowerBatchExprAlg` are line-for-line copies with `Vec` suffixes.
- **One umbrella.** Today `HEP.agda` (core re-exports) and `HEP/Everything.agda` (imports everything) overlap, and are inconsistent (`HEP` lacks `StaticProofs`, hides `mkSF`). Make `HEP.agda` the small, deliberately curated user API (`DSL`, `Surface`, `Eval`, `analyze`, `compile…`). Keep `Everything` for CI only, and generate it (a one-line `find`) so it can't go stale.
- **Namespace the pillars by role, not by dependency.** `HEP.MLIR/Reals/Jet/QBS` are named after the submodule. Consider `HEP.Backend.MLIR.*`, `HEP.Physics.Reals.*`, … so the tree reads as architecture (backends, physics, stats) rather than as a dependency list. `HEP/QBS/Adapter.agda` is an interface (`QBSStatsKernel`) with no `qbs` import at all; it belongs in `Stats/` (and the README should not list it as a connected pillar).
- **Layer rule.** The `layout` Makefile target checks only a regex over a hand-maintained directory list, and misses `HEP.Backend.MLIRBridge`-style leaks. A more robust way to enforce it: put the "core" in its own `.agda-lib` (`agda-hep-core`, depending only on stdlib + agda-categories) and the adapters in a second. The compiler then enforces it.
- **Naming.** Module `Tests` / `MLIRTests` etc. are declared top-level with no `HEP.` prefix. `src/HEP/Everything.agda` imports `HEP`, and `HEP.Category.Fold` imports `HEP.Category.Moore` just for one constructor.

## 4. Proofs and tests

- Strong points: `deadBranchElim-sound` against Eval, `StaticProofs` (in-bounds index, uniqueness), and `refl` tests for the algebra.
- Gaps:
  - `Optimize` proves soundness only against `Eval`. Nothing relates `Eval` to the MLIR lowering (§1.8). A restricted theorem is feasible: for `ℕ`-valued `Expr` without `ite` on non-booleans, `evalF64 (lowerExpr e) ≡ fromℕ (eval e)` under an `f64`-as-ℚ or ℕ model of `ΣHEP`. Even interpreting `Free ΣHEP` into `ℕ` via `agda-mlir`'s universal property would give an in-Agda semantic check without needing the C runtime.
  - `Static`/`Cutflow`/`VectorIR` have no stated correctness spec. At minimum state: `hists (analyze a)` = the set of paths in `evalStream a es` for any `es`, plus the variation-id analogue.
  - `deadBranchElim` doesn't remove `withVar` / `withSF` / `channel` wrappers around `empty` (check `mkSF` etc.). Whether this is intended should be documented.
  - `exe/Main.agda` is the only executable and has no test. `Tests.agda` is 350 lines with five unrelated topics; split it by module under `test/` (`VariationTests`, `StaticTests`, …) and aggregate from one `AllTests`.
  - Test files are checked via the Makefile list. A new test is not picked up unless added to `TEST_FILES`. Generate the list.
- The C runtime test (`runtime/test_equiv.c`) compares against numbers presumably copied from the Agda oracle by hand. Better: have an Agda exe (or a `--compile` step) emit the event table and expected fills to a file the C test reads, so they cannot drift. Today the two sets of constants must be kept in sync manually.

## 5. State the invariants

Write down, in one `docs/Semantics.md`:
1. Meaning of `∥`, `when`, `branch`, `withSF`, `withVar`, `channel` (a denotation `Analysis → Event → List Fill`, i.e. the Eval algebra, *is* the spec).
2. The SF double-counting invariant (§1.3).
3. Variation semantics (§2.4).
4. Numeric model and what "equivalent to the oracle" means (§1.8).

Right now these are spread across code comments, `Agda.md`, `docs/*.md` and the README, partly contradicting each other (see §6).

## 6. Documentation

- `README.md` is both marketing and reference. The directory table (≈50 rows) duplicates the file tree and is already out of sync (e.g. the mermaid diagram shows "VectorIR → Future: Real MLIR", whereas real MLIR is now the main path and VectorIR the leftover). Replace the table with a short "map" of 5–6 layers and let `make html` (Agda HTML) carry per-module detail.
- `docs/roadmap.md` has stale facts:
  - Says `agda-MLIR` is "Found locally at <an absolute path on the author's machine>".
  - Marks "create `agda-hep-mlir` adapter package" as *next* although the strategy was reversed (submodule hierarchy).
  - Mixes ✅/⬜ for work whose status differs from the code.
- `Agda.md` at repo root (280 lines) is the original design review of `haskell-atlas`. Move it to `docs/Design-notes.md` (or `docs/history/`).
- `docs/TensorPlan.md` and `docs/Tutorial.lagda.md` are the newest and most accurate. Make the tutorial the README's entry point. Note it is literate Agda, but it is not in `Everything` / `make check`, so nothing guarantees the tutorial typechecks. Add it to the test list (the `.lagda.md` needs the `include` path for it).
- Several comments over-claim: "zero holes, zero postulates" appears in file headers (fine, but it is a property of the file, so enforce it with `grep`/`--safe` and drop the prose); "statically tracks variation & SF usage" on `GStep` (false); "provably equal programs" etc. Prefer claims the compiler checks.
- Use of the word "verified" for `rt-test`: it is differential testing (§1.8).

## 7. Build, repo hygiene, tooling

- **`libraries` hard-codes absolute paths** (absolute paths to a local `agda-stdlib` and `agda-categories` checkout). This makes the repo unbuildable for anyone else (and for CI). Options: use `~/.agda/libraries` and document it, vendor `agda-stdlib`/`agda-categories` as submodules like the others, or ship a `libraries.example` and generate `libraries` from env vars (`STDLIB`, `CATEGORIES`) in the Makefile. A Nix flake or a `Dockerfile` would pin Agda 2.7.0.1 and the library versions, and the C test needs `clang` too.
- **No CI.** Add a GitHub Actions workflow (even just `make check rt-test`). The deps have their own `pages.yml`/`check.yml` workflows to copy from.
- **Untracked work.** `git status` shows `runtime/`, `docs/TensorPlan.md`, `docs/Tutorial.lagda.md`, `StaticProofs.agda`, `Jet/Bishop.agda`, `LowerBatch.agda` and `LowerKernel.agda` untracked, but `README.md`, `Everything.agda` and `roadmap.md` already refer to them. HEAD therefore does not contain what its docs claim. Commit them.
- `runtime/test_equiv` is a compiled binary in the working tree and not ignored. Add it (and `runtime/kernel*`, `out.mlir`) to `.gitignore`, or build into `_build/`.
- `html/` (377 generated files) is in the tree (ignored, fine) but `make html` depends on `check`, so rendering docs requires the whole test suite to pass, and right now it can't (§1.1). Split `html` from `check`.
- **Makefile.**
  - `check` re-typechecks `Everything` then each test serially with `+RTS -M…`. Check `HEP.Everything` plus one `test/AllTests.agda` in a single Agda invocation so shared modules are loaded once.
  - `AGDA_FILES`/`TEST_FILES` are partly hand-listed.
  - `clean` removes only `_build` to depth 3, which may not catch the nested `deps/*/_build`.
  - `mlir-compile` has no example input and `out.mlir` isn't produced by any target. Add an `emit` target (small Agda exe that writes `out.mlir`) so `mlir-compile` and the C runtime can be exercised end-to-end.
- `agda-hep.agda-lib` includes `exe` and `test` in the library `include`. Test and exe modules then become importable library modules. Keep only `src` in `include` and pass `-i test` explicitly.
- Flags: `exe/Main.agda` is built with `--guardedness` (needed by `IO`) and is excluded from `--safe`. Fine, but it also means the compiled-binary story (`agda --compile`) isn't in the Makefile.
- The four submodule pins point to unreleased `main` heads over SSH URLs. Use HTTPS URLs so CI and other users can clone, and document the tested commit set. Also note that the dependency set is heavy (`qbs` needs `--lossy-unification`; `agda-reals`/`agda-jet` are large) while the repo only uses small slices of them (see §8).

## 8. Seams that are mostly stubs

- `HEP.QBS.Adapter` imports nothing from `qbs`. It is a record of the same shape as `LikelihoodOps` + `InfoMetrics`. `deps/qbs` is a submodule that isn't used by any module. Either implement an instance or drop the submodule until one exists.
- `HEP.Jet.Adapter` and `HEP.Physics.IRCSafety` define an `IRCSafeAlg` shape that `agda-jet`'s real theorems are repackaged into via a `(collinearSafe × infraredSafe)` pair. The only real instantiation is `Jet.Bishop` (EE-Kt). `IRCSafety` isn't consumed by anything in the DSL. A user cannot say "this observable is IRC-safe" about an `Expr`. This is the big payoff the README implies, and it needs the 4-vector columns of §2.2 first.
- `HEP.Reals.*` / `Jet.FromReals` (converting one OHF record format to another) is plumbing between two of your own libraries. It's fine, but it belongs in `agda-jet` (or `agda-reals`), not here.
- `Stats.Model`'s `linearTemplate` morphing is only one of the standard interpolation codes (HistFactory "code 0"). `profileNLL` has no Barlow–Beeston/MC-stat uncertainty, no data-driven normalisation factors, and no sensible `negLogPois` at `exp ≤ 0`. Document the scope; it's a toy NLL.

## 9. Suggested order of work

1. **Unbreak the build** (§1.1): rename the `fillHist` clash. Commit the untracked files. Add CI after de-hard-coding `libraries` (§7).
2. **Make claims true or remove them** (§1.3, 1.4, §6): fix or document `mergePar`, `Cutflow.onBranch`, the `GStep` comment, and the README diagram and table.
3. **Decide the three conceptual questions** (they drive everything else):
   - one typed `Expr` and a column `Schema` (§2.1, 2.2),
   - SF story (a) vs (b) (§2.4),
   - variation semantics (§2.4).
4. **Collapse the lowering stack** (§3): shared `Plan` (tensor shape + index lookup), one parameterised Kernel/Batch lowering, VectorIR as a debug printer, delete `MLIRBridge`.
5. **Add axes to the AST** (§1.9, 2.3) and delete the `BinTable` side channel and the default `[0,100]`.
6. **Connect the stacks** (§3): `Analysis` output → `StatTemplate`; a 4-vector column type → `Physics.Kinematics`. This is what the project is *for*; one end-to-end example (data → hist → NLL → MLIR) in the tutorial would validate the architecture.
7. **Prove something about the lowering** (§4) and generate the C test vectors from Agda.
8. **Housekeeping** (§6, §7): move `Agda.md`, regroup tests, split `html` from `check`, generate `Everything`, trim submodules that aren't used (`qbs`).

---

## 10. Re-prioritising against the stated goal

Goal (as stated): an ergonomic but powerful high-level library for defining analysis tasks. Category theory is the engine for refactoring, proving and reasoning. It compiles to a fast low-level target for event loops and for training SBI networks. Read that way, the project has three product pillars and everything else is supporting:

1. **Frontend**: the expressive, ergonomic analysis language.
2. **Equational core**: laws and proven rewrites (the "refactoring and proving engine").
3. **Backend**: the compiled kernel, including differentiable pipelines for SBI.

The submodule pillars (`agda-reals`, `agda-jet`, `qbs`) are not on that list. They matter only if they feed one of the three. §8 and §9 should be read with that in mind.

### 10.1 The equational core is the real differentiator, and it is the thinnest part
The repo has *one* proven pass (`deadBranchElim`) and soundness of `simpNat`/`simpBool`. For "category theory as a refactoring engine" that is a seed, not an engine. What's missing is a **named, proven equational theory of `Analysis`**, stated against the Eval denotation (or a Moore-machine semantics). It should include:

- `(Analysis, ∥, empty)` is a commutative monoid, up to output-multiset equivalence.
- `when p (when q a) ≡ when (p ∧ q) a`, and `when p (a ∥ b) ≡ when p a ∥ when p b` (cut fusion and distribution).
- `branch c t f ≡ when c t ∥ when (¬c) f` when the SF context is shared (this relates the two branch forms and justifies the mask-based lowering).
- `channel` is a functor and commutes with `∥`.
- `withSF` commutes with `when`. `withSF k a (withSF k′ b …)` reorders when `k ≠ k′`. Nesting the same `k` is the double-count error.
- `withVar` scoping laws, once variations have semantics (§2.4).

Each law should be a theorem (`_≈_` as an equivalence of denotations) and each optimisation a proven composition of them: cut hoisting, common-subexpression sharing across channels, merging identical-selection channels, factoring a repeated SF out of a fan-out. Then "refactor my analysis" becomes a function you can trust. This is what makes the categorical framing pay off and is much more compelling than any one backend.

To make it tractable, define the denotation once, explicitly, as a streaming fold: `⟦ a ⟧ : Moore Event Output` with `Output` a commutative monoid. That gives you:
- the connection to `Category.Moore` and `Fold` (currently dangling),
- fusion for free: `lmap`/`fanout` laws are the `∥`/`when` laws,
- a precise statement of why chunked/parallel/distributed execution is correct (monoid homomorphism). This is the property SBI data generation and `hadd` both rely on.

### 10.2 Generalise the leaf: histograms → reducers
SBI training needs more than 1D histograms. Per-event feature vectors, summary statistics, weighted sums for losses, and batched tensors for a network are the typical outputs. If the leaf stays `hist1D`, the SBI half of the goal needs a second system.

Replace the leaf with a small `Reducer` notion: an output type with a commutative-monoid structure plus a per-event "fill" expression. Examples:
- `hist axis obs`, `profile`, `sumW`, `count`,
- `collect (features : Vec Expr k)`, which accumulates a `[N × k]` tensor (the training-set output),
- `sumLoss`, which accumulates a differentiable scalar.

Statically this keeps everything you already have (shape from a static pass, one fused loop, monoid-merge across chunks). It also lets the stats layer consume an analysis directly rather than being a separate stack (§3).

### 10.3 Differentiability and the SBI path
- The strongest asset here is `agda-mlir`'s AD. The current AD demo differentiates `profileNLL` w.r.t. θ₀ only, on already-binned yields. For SBI the useful thing is gradients *through* the event pipeline: weights, soft cuts, and learned summary networks of event features. That needs:
  - a real/differentiable interpretation of `Expr` (`f64` with soft `ge`/`when` relaxations, as a separate, clearly-labelled semantics, not a silent change to `when`),
  - the network itself as something the DSL/`ΣHEP` can express, or at least call (`func.call` to an external runtime op, like `hep_hist_accum` today, with a registered derivative).
- Decide early whether training runs *in* the compiled kernel (MLIR) or whether the kernel produces feature tensors consumed by an external framework (JAX/PyTorch). The second is far cheaper and probably what you want first: the DSL's job is the selection/weighting/feature extraction, ending in a `collect` reducer. Differentiability can come later where it earns its keep (soft selections, reweighting, likelihood).
- Noting the §1.8 point again: you will want a *stated* numeric model for the `f64` backend (even just "IEEE, no reassociation", plus a differential test harness). Proofs about ℝ (agda-reals) should be an optional refinement layer on top, not a prerequisite.

### 10.4 Jagged collections are the main frontend feature to add
For the frontend to be "powerful" it has to handle physics objects. Suggested shape:
- Schema has scalar columns and collection columns (`jets : Coll {pt, eta, phi, m}`).
- Collection combinators as typed, first-order AST nodes (not host closures): `filter`, `map`, `sortBy`, `take n`, `count`, `any/all`, `pairs` (combinations), `argmax`, plus reductions (`sum`, `max`).
- Semantics via the list monad / Kleisli structure, which is a legitimate use of the categorical machinery (and gives the equational laws for free: `filter` fusion, `map`/`filter` commuting, etc.).
- Lowering to the flat-values + offsets representation (Arrow-style), with fixed small-N `take`/`pairs` fusing to static loops and masks. This is the vectorisation story that matters in practice, and it is the point where §2.2 (schema) and §10.1 (laws) meet.
- Per-object SFs: an object-level `withSF` that multiplies into the event weight after a reduction. This is the `PhysObj`/`collapsePO` case and the first real test of the SF invariant (§1.3).

### 10.5 Ergonomics
Agda gives you `do`-notation, mixfix operators, instance arguments, records with named fields, and reflection/macros. Use them rather than extending the AST by hand:
- A record `Schema` with named fields and a generated `col` accessor, so analysts write `pt (jets i)` rather than de Bruijn refs.
- Mixfix combinators (`_where_`, `_∣_`, `cut ... then ...`) for cuts and channels.
- `GStep` with real grading, or a proper writer-style monad whose denotation is the AST. Right now the `do` syntax exists but builds only an `Analysis → Analysis` function.
- A pretty-printer for `Analysis` and for rewrite traces ("applied cut-fusion at channel signal"). This is what makes the refactoring engine *usable*, not just correct.
- A small `Examples/` directory that grows into a gallery of real analyses. Each example should be type-checked and have an Eval-vs-C differential test.

### 10.6 Revised phasing
| Phase | Deliverable | Why this order |
|---|---|---|
| A | Fix build, fix §1 items, commit, CI | Trustworthy baseline |
| B | Typed schema + single `Expr`; axes in the AST; one shared `Plan`; collapse lowerings | Removes the structural duplication before adding features |
| C | Moore/streaming denotation + the equational theory + 3–4 proven rewrites with a trace printer | The distinctive part; defines what "correct" means for every later feature |
| D | Jagged collections (§10.4) with laws and lowering | Needed for any real analysis; stress-tests B and C |
| E | Reducer generalisation + `collect` feature tensors → external training; then soft/differentiable semantics and AD through the pipeline | The SBI path, built on a stable semantic core |
| F | Connect stats (`StatTemplate`, likelihood) and, only if needed, reals/IRC refinement | Optional layers |

The submodule work that is already done (`Jet.Bishop`, `Reals.*`, `QBS.Adapter`) does not block or feed Phases A–E. It can stay frozen where it is.

### 10.7 Biggest risks to the stated goal
1. **Laws that hold for `ℕ` but not `f64`.** Reassociation, `ite` near zero, and soft cuts can all break equivalences proven against the exact oracle. State clearly which laws are exact (control-flow and monoid structure, which is most of §10.1) and which are numeric.
2. **Proof burden growing with the AST.** Every new constructor adds cases to every algebra and every law. Keeping the AST small and building features by *derived* forms (as `condSF`, `channelWithCut` already are) is what keeps the equational theory finite.
3. **A single-author, single-language toolchain.** Mitigated by keeping the compiled-kernel boundary narrow (a stable C ABI like `hep_rt.h`, and a documented MLIR dialect) so I/O, training loops and Python bindings don't depend on Agda internals.

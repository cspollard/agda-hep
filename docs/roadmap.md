# Roadmap & Ecosystem Integration Plan

`agda-hep` is designed to stay lightweight and `--without-K --safe` at its core, integrating with four companion repositories as thin, modular adapter layers:

| Layer | Repository | Core Role | Integration Status |
| --- | --- | --- | --- |
| 1. Math Foundations | [`agda-reals`](https://github.com/cspollard/agda-reals.git) | Constructive reals, ordered Heyting fields, internal logic DSLs, elementary analysis | Submodule `deps/agda-reals` |
| 2. Probability & Stats | [`qbs`](https://github.com/cspollard/qbs.git) | Quasi-Borel spaces, measure theory, inference, unbiased estimators, entropy / KL | Submodule `deps/qbs` (interface stub only: no `qbs` import yet) |
| 3. Domain Physics | [`agda-jet`](https://github.com/cspollard/agda-jet.git) | Machine-checked ε-δ IRC safety proofs ($e^+e^-$ $k_t$, hadron $k_t$, C/A, anti-$k_t$) | Submodule `deps/agda-jet` |
| 4. Compiler & ML Backend | [`agda-mlir`](https://github.com/cspollard/agda-mlir.git) | Free cartesian category `Free Σ`, `Syntax.Prog Σ`, CSE, reverse-mode AD, real MLIR emission | Submodule `deps/agda-mlir` |

---

## Current Plan (from `Audit.md` §10.6)

| Phase | Deliverable | Status |
|---|---|---|
| A | Fix build and the correctness items, commit, CI | ✅ Done |
| B | Typed column schema + single `Expr`; axes in the AST; one shared `Plan`; collapse `VectorIR`/`MLIRBridge`/`Lower*` duplication | ✅ Done |
| C | Moore/streaming denotation, proven equational laws for `Analysis`, rewrites with a trace printer; write [`docs/Semantics.md`](Semantics.md) | ✅ Done (open points in §6 there) |
| D | Jagged collections with laws and lowering | ⬜ Next |
| E | Reducer generalisation (`collect` feature tensors for SBI), then differentiable semantics | ⬜ |
| F | Connect stats (`StatTemplate`) and, if needed, reals/IRC refinement | ⬜ |

The phase lists below are the earlier ecosystem-integration plan; where they disagree with this table, this table wins. Phase B replaced `TypedExpr`, `MLIRBridge`, `VectorIR`, `LowerKernel` and `LowerBatch`, which they still name.

The analysis kernels compile and match the oracle (`make rt-test`); the stats kernels do not link yet.

---

## Key Discovery from Inspecting `agda-MLIR`

`agda-MLIR` already implements the exact categorical compiler architecture `agda-hep` wants—so `agda-hep` should **target `agda-MLIR` directly rather than re-implementing SSA/MLIR codegen**:

- **`Syntax.Sig` & `Syntax.Ty`**: pluggable generator signatures (`Σ`) over first-order types (`𝟙`, `‵ t`, `A × B`).
- **`Syntax.Free Σ` & `Syntax.Free.Universal`**: free cartesian category whose universal property generates backend functors automatically.
- **`Codegen.Functor Σ`**: strictly cartesian functor `emitF : Functor (Free Σ) (Code Σ)` with `emit-resp-≈` (provably equal programs yield equal dataflow).
- **`Codegen.Prog`**: lowers effectful programs (`for`, `if`, `while`) directly to MLIR (`scf.for`, `scf.if`, `scf.while`) with CSE (`Codegen.CSE`) and deduplicated string globals.
- **`AD.Full` / `AD.Body` / `AD.Linalg`**: proven-correct reverse-mode automatic differentiation.

### Exact Mapping: `agda-hep` → `agda-MLIR`

| `agda-hep` Construct | `agda-MLIR` Target | Notes |
| --- | --- | --- |
| `Moore` event loop | `Syntax.Prog.for` (`scf.for`) | Single fused pass over columnar event buffers |
| `Analysis._∥_` (SMC fan-out) | Sequencing / pairing in `Free Σ` | Fuses into one `scf.for` loop body; CSE removes duplicate sub-expressions |
| `Selective` `when` / `branch` | `Prog.if` (`scf.if`) or pure `Select` (`arith.select`) | Cost-based choice: short-circuit expensive channels, mask cheap cuts |
| `withSF` (disjoint slot) | Scalar multiply op in `Σ_HEP` | Zero hash maps; register-level multiply |
| `hist1D` / `mergeHist` / `scaleHist` | Dense tensor accum / `linalg` ops | Schema (`[V × C × B × 3]`) comes from `StaticReport` |
| `Static` backend | `Const M` `Selective` homomorphism | Runs *before* lowering to allocate tensors & verify SF disjointness |

---

## Phased Next Steps

### Phase 1 — Typed DSL + Real `agda-MLIR` Backend Adapter *(In Progress — Core Slice Complete)*
1. ✅ Added typed, context-indexed **`TExpr Γ τ`** (`src/HEP/DSL/TypedExpr.agda`) over `BTy` (`scalar | bool | index`) with `ite` (`arith.select`) and closure-free `letIn`, parameterized by `NumOps W`.
2. ✅ Added **`HEP.DSL.Surface`** (`src/HEP/DSL/Surface.agda`) with `ptH`, `nJetsH`, `basicKinH`, `cut`, `channelsWithLabels`, `trigAndPt`, and `GStep` `do`-notation, plus decidable `combineSF!` in `HEP.ScaleFactor`.
3. ✅ Added **`HEP.Backend.MLIRBridge`** (`src/HEP/Backend/MLIRBridge.agda`) mirroring `agda-MLIR`'s `Syntax.Ty.Scalar` and deriving `TensorPlan` / `MLIRBundle` from `StaticReport`.
4. ✅ Superseded: instead of a separate adapter package, `agda-mlir` is a submodule and `HEP.MLIR.*` defines `ΣHEP` and emits real MLIR via `Codegen.Prog` (see below). `MLIRBridge` is now legacy and slated for removal (Audit §3).

### Phase 2 — Verified Optimizations & Inefficiency Scale Factors *(In Progress — Core Slice Complete)*
1. ✅ Added **`HEP.Backend.Cutflow`** (`src/HEP/Backend/Cutflow.agda`) tracking `(passN, failN, passW, failW)` at every `when` cut and `branch` condition so inefficiency SFs are preserved on failure.
2. ✅ Added **`HEP.Transform.Optimize`** (`src/HEP/Transform/Optimize.agda`) with `simpNat`, `simpBool`, `deadBranchElim`, and machine-checked soundness proof `deadBranchElim-sound`.
3. ⬜ Next: systematic hoisting/sharing (lifting unaffected computations out of `withVar` scopes) and cost-guided selection between `scf.if` and `arith.select`.

### Phase 3 — Domain Physics: `agda-reals` + `agda-jet` *(In Progress — Core Interfaces Complete)*
1. ✅ Added ring-parameterized Lorentz 4-vector kinematics **`HEP.Physics.Kinematics`** (`LVec`, `dotMinkowski`, `mass2`, `pt2`, `invMass2`, `deltaR2`) with exact `intRing` tests.
2. ✅ Added abstract IRC-safety certificate interface **`HEP.Physics.IRCSafety`** (`IRCRel`, `IRCSafeAlg`, `IRCSafeObs`, `composeIRC`).
3. ⬜ Next: add adapter modules instantiating `RingOps` with `agda-reals` (plus `sqrt`/`log` for `eta`, `phi`, `mass`, `deltaR`) and `IRCSafeAlg` with `agda-jet` ($e^+e^-$ $k_t$, hadron $k_t$, C/A, anti-$k_t$).
4. ⬜ Evaluate internal categorical logic DSLs in `agda-reals` for constructive cut/predicate specifications.

### Phase 4 — Statistical Inference: `qbs` + `agda-MLIR` AD *(In Progress — Core Interfaces Complete)*
1. ✅ Added **`HEP.Stats.Model`** (`src/HEP/Stats/Model.agda`) with `StatTemplate`, `NuisanceParams`, `linearTemplate`, `LikelihoodOps`, `profileNLL`, and `InfoMetrics`.
2. ⬜ Next: add adapter modules instantiating `LikelihoodOps` and `InfoMetrics` with `qbs` (Bayesian/frequentist inference, entropy/KL sensitivity) and lowering `profileNLL` to `agda-MLIR` for reverse-mode AD gradients w.r.t. `(μ, θ)`.

---

## Next Steps: Submodule & Module-Hierarchy Integration Plan

Rather than splitting out separate thin adapter packages, keep everything in **`agda-hep`** with upstream dependencies vendored as git submodules under `deps/` and the primary pillars separated by the module hierarchy:

```text
agda-hep/
├── deps/
│   ├── agda-reals/   # https://github.com/cspollard/agda-reals.git
│   ├── qbs/          # https://github.com/cspollard/qbs.git
│   ├── agda-jet/     # https://github.com/cspollard/agda-jet.git
│   └── agda-mlir/    # https://github.com/cspollard/agda-mlir.git
└── src/HEP/
    ├── ...           # existing core pillars (Variation, ScaleFactor, Category, DSL, Backend, Transform, Physics, Stats)
    ├── MLIR/         # Sig, LowerAnalysis, LowerStats (real MLIR + AD via deps/agda-mlir)
    ├── Reals/        # RingOps / ordered-field instance & constructive kinematics via deps/agda-reals
    ├── Jet/          # IRCSafeAlg instances (e⁺e⁻ kₜ, hadron kₜ, C/A, anti-kₜ) via deps/agda-jet
    └── QBS/          # LikelihoodOps, InfoMetrics, inference via deps/qbs
```

Integration order:
1. **`deps/agda-mlir` + `deps/agda-reals`** → `HEP.MLIR.*` (`Sig`, `LowerAnalysis`, `LowerStats` for real MLIR emission & reverse-mode AD w.r.t. `(μ, θ)`) and `HEP.Reals.*`.
2. **`deps/agda-jet`** → `HEP.Jet.*` (instantiate `IRCSafeAlg` and derive end-to-end IRC safety via `composeIRC`).
3. **`deps/qbs`** → `HEP.QBS.*` (instantiate `LikelihoodOps` and `InfoMetrics` with quasi-Borel semantics, unbiased estimators, entropy & KL).

### Detailed Wiring Status

1. ✅ **Library manifest (`libraries`, generated)**
   - Generated by `make libraries` (git-ignored, machine-specific). Lists `standard-library-2.3`, `agda-categories`, `deps/agda-reals`, `deps/agda-mlir`, `deps/agda-jet`, `deps/qbs`, and `agda-hep.agda-lib`.
   - Core modules in `src/HEP/{Variation,ScaleFactor,Category,DSL,Backend,Transform,Physics,Stats}` remain `--without-K --safe` and do not import the submodules.
2. ✅ **Pillar 1 — `HEP.MLIR.*` (using `deps/agda-mlir`)**
   - `HEP.MLIR.Sig`, `HEP.MLIR.LowerAnalysis`, `HEP.MLIR.LowerStats`, and `HEP.MLIR.StatsAD` compile scalar `Expr`, full `Analysis` (scalar & width-`B` SoA batch `scf.for` kernels with CSE via `eqHEP`), and `profileNLL` (plus dual-number `(NLL, ∂NLL/∂θ₀)`) into real SSA-named MLIR via `agda-mlir`.
   - Compiled analysis kernels (C view in `runtime/hep_rt.h`; `make rt-test`, pseudo-random events; testing, not proof) agree with `HEP.Backend.Eval` (see [`TensorPlan.md`](TensorPlan.md) and [`Tutorial.lagda.md`](Tutorial.lagda.md)).
   - Verified in `test/MLIRTests.agda` and `test/DeepTests.agda`.
   - ⬜ Next: target `agda-mlir`'s `Signature.Full` / `AD.Full.Deriv.gradient¹` for verified tensor reverse-mode AD.
3. ✅ **Pillar 2 — `HEP.Reals.*` (using `deps/agda-reals`)**
   - `HEP.Reals.Kinematics` (`ringFromOHF`) and concrete `HEP.Reals.Bishop` (`bishopRing`, `ℝ-LVec` kinematics).
   - Verified in `test/PillarTests.agda` and `test/DeepTests.agda`.
   - ⬜ Next: evaluate `agda-reals`'s internal logic DSLs for constructive cut specifications.
4. 🟡 **Pillar 3 — `HEP.Jet.*` (using `deps/agda-jet`)**
   - `HEP.Jet.Adapter` packages `(collinearSafe × infraredSafe)` pairs matching `Jet.Theorems` into `IRCSafeAlg` (verified in `test/PillarTests.agda`).
   - ✅ `HEP.Jet.FromReals` bridges `agda-reals`'s `OrderedHeytingField` and `IsPseudoOrderedLattice` directly to `agda-jet`'s `Algebra.OrderedHeytingField` and `HasMin` (`toJetOHF`, `toJetHasMin`, verified `--without-K --safe`).
   - ✅ `HEP.Jet.Bishop` instantiates `Jet.Theorems.EEKtTheorems.EE-Kt-isIRCSafe` directly over `agda-reals`'s constructive Bishop reals (`--without-K --safe`, verified via `make RAMLIMIT=4G check`).
   - ⬜ Next: construct `ElementaryOps` over Bishop reals to instantiate `GenKt-isIRCSafe` (hadron $k_t$, C/A, anti-$k_t$) and bridge `Jet.Safety.Definitions`'s `IRCSafe` into `HEP.Physics.IRCSafety.IRCSafeAlg`.
5. 🟡 **Pillar 4 — `HEP.QBS.*` (using `deps/qbs`)**
   - `HEP.QBS.Adapter` defines the `QBSStatsKernel` interface only (typechecked in `test/PillarTests.agda`); no instance and no `qbs` import yet.
   - ⬜ Next: instantiate `QBSStatsKernel` with concrete `qbs` distributions and entropy/KL definitions.

---

## Guiding Constraints

- **Keep core light:** `agda-hep`'s core stays dependency-light (`standard-library-2.3` + `agda-categories`, `--without-K --safe`). Heavy integrations live in adapter modules/sub-packages.
- **Separate proofs from fast execution:** Use `agda-reals` for exact mathematical semantics and proofs; lower inner loops to IEEE `f64` via `agda-MLIR`.
- **Keep the effect split:** `Applicative` for fan-out/schemas, `Selective` for cuts & conditional SFs, graded `Monad` only for per-event value-passing.

# Roadmap & Ecosystem Integration Plan

`agda-hep` is designed to stay lightweight and `--without-K --safe` at its core, integrating with four companion repositories as thin, modular adapter layers:

| Layer | Repository | Core Role | Integration Status |
| --- | --- | --- | --- |
| 1. Math Foundations | [`agda-reals`](https://github.com/cspollard/agda-reals.git) | Constructive reals, ordered Heyting fields, internal logic DSLs, elementary analysis | Referenced by `agda-MLIR` (`agda-mlir.agda-lib`); `https://github.com/cspollard/agda-reals.git` |
| 2. Probability & Stats | [`qbs`](https://github.com/cspollard/qbs.git) | Quasi-Borel spaces, measure theory, inference, unbiased estimators, entropy / KL | `https://github.com/cspollard/qbs.git` |
| 3. Domain Physics | [`agda-jet`](https://github.com/cspollard/agda-jet.git) | Machine-checked ε-δ IRC safety proofs ($e^+e^-$ $k_t$, hadron $k_t$, C/A, anti-$k_t$) | `https://github.com/cspollard/agda-jet.git` |
| 4. Compiler & ML Backend | [`agda-mlir`](https://github.com/cspollard/agda-mlir.git) | Free cartesian category `Free Σ`, `Syntax.Prog Σ`, CSE, reverse-mode AD, real MLIR emission | **Found locally** at `<local-path>` |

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

### Phase 1 — Typed DSL + Real `agda-MLIR` Backend Adapter *(Immediate Priority)*
1. Generalize `HEP.DSL.Analysis.Expr` to a **typed, context-indexed AST (`Expr Γ τ`)** over a columnar event schema `Γ` and pluggable numeric carrier `NumOps W` (keeping `ℕ` for fast `refl` tests and `f64`/`Float` for execution).
2. Add **`HEP.DSL.Surface`**: ergonomic user-facing combinators (`cut`, `channel`, `channelsWithLabels`, `ptH`, `etaH`, `lvHs`, `condSF`), automatic decidable `Disjoint` solving for `SFSlots`, and a graded `do`-notation layer strictly for *per-event value-passing* pipelines.
3. Add an optional adapter package/module targeting `agda-MLIR`:
   - Define a HEP generator signature `Σ_HEP : Sig` (4-vector ops, histogram bin lookup/update, SF multiplies).
   - Implement an `AnalysisAlg` lowering `Analysis` → `Syntax.Prog Σ_HEP` using `StaticReport` to size output tensors.
   - Replace the `VectorIR` pseudocode sketch with real MLIR emission via `Codegen.Prog`.

### Phase 2 — Verified Optimizations & Inefficiency Scale Factors
1. Add an explicit `(passW, failW)` channel to `Eval`, `Static`, and the backend algebra so failing a cut retains inefficiency SFs for cutflows and efficiencies (closing the `TODO`s in `haskell-atlas`).
2. Add verified `Analysis → Analysis` transformation algebras preserving `Eval` semantics:
   - Constant folding & dead-branch elimination on `Selective` `when`/`branch`.
   - **Systematic hoisting/sharing** (lifting nominal/unaffected computations out of `withVar` scopes using `StaticReport` dependencies).
   - Cost-guided selection between `scf.if` and `arith.select`.

### Phase 3 — Domain Physics: `agda-reals` + `agda-jet`
1. Parameterize Lorentz 4-vector kinematics (`pt`, `eta`, `phi`, `mass`, `deltaR`) over an ordered Heyting field from `agda-reals` for exact specification/proof semantics (while still compiling to IEEE `f64` via `agda-MLIR`).
2. Evaluate any internal categorical logic DSLs in `agda-reals` for expressing cut/predicate specifications with constructive soundness.
3. Plug in `agda-jet` as a DSL primitive carrying an **IRC-safety witness**, enabling end-to-end proofs that an analysis composed of IRC-safe clustering + observables is itself IRC-safe.

### Phase 4 — Statistical Inference: `qbs` + `agda-MLIR` AD
1. Interpret completed dense `Hist` + `Variation` tensors in `qbs` as statistical models (Poisson likelihoods, nuisance parameters, unbiased estimators, entropy/KL divergence for binning and observable sensitivity).
2. Express likelihoods in `agda-MLIR` to get **reverse-mode AD gradients** with respect to nuisance parameters and physics parameters of interest for free.

---

## Guiding Constraints

- **Keep core light:** `agda-hep`'s core stays dependency-light (`standard-library-2.3` + `agda-categories`, `--without-K --safe`). Heavy integrations live in adapter modules/sub-packages.
- **Separate proofs from fast execution:** Use `agda-reals` for exact mathematical semantics and proofs; lower inner loops to IEEE `f64` via `agda-MLIR`.
- **Keep the effect split:** `Applicative` for fan-out/schemas, `Selective` for cuts & conditional SFs, graded `Monad` only for per-event value-passing.

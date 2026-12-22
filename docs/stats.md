# Statistical Models, Inference & AD

This document covers [`HEP.Stats.Model`](../src/HEP/Stats/Model.agda), the Phase 4 statistical layer designed to connect completed histogram/variation schemas to:

- [`qbs`](https://github.com/cspollard/qbs.git) — quasi-Borel spaces, Bayesian/frequentist inference, unbiased estimators, entropy & KL divergence.
- [`agda-mlir`](https://github.com/cspollard/agda-mlir.git) — reverse-mode automatic differentiation of binned likelihoods with respect to signal strength `μ` and nuisance parameters `θ`.

---

## Core Definitions

- **`StatTemplate nVars nBins W = Variation nVars (Vec W nBins)`** — a nominal yield vector paired with `nVars` systematic variation yield vectors.
- **`NuisanceParams nVars W = Vec W nVars`** — nuisance parameters `θ`, one per systematic variation.
- **`linearTemplate`** — standard ring-only linear morphing:
  $$\mu_b(\theta) = \mu_b^{\mathrm{nom}} + \sum_v \theta_v \cdot (\mu_b^v - \mu_b^{\mathrm{nom}})$$
- **`LikelihoodOps W`** — pluggable kernel supplying `negLogPois` and `negLogGauss` (meant to be instantiated by `agda-reals` for proofs, `qbs` for probabilistic semantics, or `agda-mlir` for compiled likelihoods; only the last has an instance, besides toy ones in tests).
- **`profileNLL`** — binned profile negative log-likelihood summing Poisson terms across bins plus Gaussian nuisance constraints across variations.
- **`InfoMetrics nBins W`** — adapter seam for `entropy` and `klDivergence` (e.g., for binning and observable sensitivity studies via `qbs`).

---

## Current Status

`HEP.Stats.Model` is now lowered verbatim into real SSA-named MLIR via `agda-mlir` (`deps/agda-mlir`):

- [`HEP.MLIR.LowerStats`](../src/HEP/MLIR/LowerStats.agda) — provides `ringMLIR` / `likelihoodMLIR` and lowers `profileNLL` into `Syntax.Free ΣHEP` → `Codegen.Functor.emit` → `Codegen.Emit.render`.
- [`HEP.MLIR.StatsAD`](../src/HEP/MLIR/StatsAD.agda) — provides dual-number `dualRing` / `dualQuadLikelihood` and lowers **`(profileNLL, ∂profileNLL/∂θ₀)`** into real SSA-named MLIR. [`test/DeepTests.agda`](../test/DeepTests.agda) only checks that this type-checks; nothing tests the value or the derivative.
- [`HEP.QBS.Adapter`](../src/HEP/QBS/Adapter.agda) — provides the `QBSStatsKernel` seam keeping `HEP.Stats.Model` independent of `qbs`'s `--lossy-unification` flag.

`LowerStats` calls `@hep_neg_log_*` symbols that nothing implements, so it cannot be linked. `StatsAD` replaces them with a quadratic stand-in, so its output is plain arithmetic (it passed `mlir-opt` when tried on 2026-12-22), but no target compiles or runs it. The `AD` here is a dual-number lowering, not `agda-mlir`'s reverse mode. The likelihood is a toy: linear morphing only and no MC-statistics uncertainties. Nothing yet turns analysis histograms into a `StatTemplate`.

Next steps for the statistical pillar: wire concrete `qbs` distributions into `QBSStatsKernel` and target `agda-mlir`'s `Signature.Full` / `AD.Full.Deriv.gradient¹` for verified tensor reverse-mode AD.

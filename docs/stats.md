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
- **`LikelihoodOps W`** — pluggable kernel supplying `negLogPois` and `negLogGauss` (instantiated with `agda-reals` for proofs, `qbs` for probabilistic semantics, or `agda-MLIR` for compiled differentiable likelihoods).
- **`profileNLL`** — binned profile negative log-likelihood summing Poisson terms across bins plus Gaussian nuisance constraints across variations.
- **`InfoMetrics nBins W`** — adapter seam for `entropy` and `klDivergence` (e.g., for binning and observable sensitivity studies via `qbs`).

---

## Current Status

`HEP.Stats.Model` is currently a **pure, abstract Agda specification** verified against a toy `ℤ` instance in [`test/Tests.agda`](../test/Tests.agda). It is **not** yet lowered to real MLIR or differentiated via `agda-mlir` (nor does `agda-hep` core depend on `agda-mlir`, `agda-reals`, `agda-jet`, or `qbs` yet).

Lowering `linearTemplate` and `profileNLL` into `agda-mlir`'s `Syntax.Free` / `AD` / `Codegen.Prog` (to obtain compiled MLIR and reverse-mode AD gradients w.r.t. `μ` and `θ`) is planned for the `agda-hep-mlir` adapter package described in [`docs/roadmap.md`](roadmap.md).

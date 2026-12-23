{-# OPTIONS --without-K --safe #-}

-- NOTE: this module is an INTERFACE only; it imports nothing from `qbs` and
-- has no instance.
--
-- Pillar 4 adapter seam: integrating `qbs` (`deps/qbs`) with `HEP.Stats.Model`.
--
-- `qbs` supplies quasi-Borel spaces (`QBS.Probability`, `QBS.Statistical`,
-- `QBS.Inference.*`) for higher-order probability, Bayesian/frequentist
-- inference, unbiased estimators, and information-theoretic metrics.
--
-- This module keeps `HEP.Stats.Model` independent of `--lossy-unification`
-- (used by `qbs`), providing a clean record adapter mapping a probabilistic
-- kernel into `LikelihoodOps` and `InfoMetrics`.
--
-- The `qbs` instance of measures and Poisson processes (`docs/Model.md`) is
-- `HEP.QBS.Instance`, not this. Nothing in the pipeline uses this module.
module HEP.QBS.Adapter where

open import Data.Nat.Base using (ℕ)
open import Data.Vec.Base using (Vec)

open import HEP.Physics.Kinematics using (RingOps)
open import HEP.Stats.Model
  using (StatTemplate; NuisanceParams; LikelihoodOps; InfoMetrics; profileNLL)

-- Minimal interface capturing a probabilistic model backend (instantiated from
-- `qbs` distributions such as `QBS.Inference.GaussReal` / discrete Poisson).
record QBSStatsKernel (nBins : ℕ) (W : Set) : Set where
  field
    likelihood : LikelihoodOps W
    metrics    : InfoMetrics nBins W

open QBSStatsKernel public

-- Evaluate a binned profile NLL under any `QBSStatsKernel`.
qbsProfileNLL
  : ∀ {nVars nBins W}
  → QBSStatsKernel nBins W
  → Vec W nBins
  → W
  → StatTemplate nVars nBins W
  → StatTemplate nVars nBins W
  → NuisanceParams nVars W
  → W
qbsProfileNLL k = profileNLL (likelihood k)

-- Convenience projection for KL-divergence sensitivity between signal+bkg
-- and background-only bin templates.
templateKL
  : ∀ {nBins W}
  → QBSStatsKernel nBins W
  → Vec W nBins
  → Vec W nBins
  → W
templateKL k = InfoMetrics.klDivergence (metrics k)

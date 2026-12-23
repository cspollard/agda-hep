{-# OPTIONS --without-K --safe #-}

-- Statistical model, nuisance morphing, and inference interface.
--
-- Designed as the integration seam for:
--   * `qbs` (`https://github.com/cspollard/qbs.git`) — quasi-Borel spaces,
--     probabilistic/Bayesian semantics, unbiased estimators, entropy & KL;
--   * `agda-MLIR` (`https://github.com/cspollard/agda-mlir.git`) — lowering of
--     `profileNLL` and a derivative (`HEP.MLIR.LowerStats`, `StatsAD`).
--
-- A toy, not connected to analyses: nothing builds a `StatTemplate` from a run.
-- For what a likelihood means see `docs/Model.md`. In its terms a template is
-- results at finitely many parameter points, and `linearTemplate` is one choice
-- of interpolation between them: linear, adding the shifts of separate
-- parameters. There is no term for finite simulated samples.
module HEP.Stats.Model where

open import Data.Nat.Base using (ℕ)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; tabulate; zipWith; foldr)

open import HEP.Variation using (Variation; nominal; shiftedVec)
open import HEP.Physics.Kinematics using (RingOps)
open RingOps

-- A binned histogram template with 1 nominal yield vector and `nVars`
-- systematic variation yield vectors.
StatTemplate : ℕ → ℕ → Set → Set
StatTemplate nVars nBins W = Variation nVars (Vec W nBins)

-- Vector of nuisance parameters θ (one per systematic variation).
NuisanceParams : ℕ → Set → Set
NuisanceParams nVars W = Vec W nVars

-- Standard linear morphing of a single bin yield:
--   μ_b(θ) = μ_b^nom + Σ_v θ_v · (μ_b^v - μ_b^nom)
-- Uses only `RingOps`, staying total, `--without-K --safe`, and AD-friendly!
private
  sumVec : ∀ {n W} → RingOps W → Vec W n → W
  sumVec ops = foldr _ (_+R_ ops) (0# ops)

  binDeltaSum
    : ∀ {nVars W}
    → RingOps W
    → W                   -- nominal bin yield
    → Vec W nVars         -- varied bin yields across systematics
    → NuisanceParams nVars W
    → W
  binDeltaSum ops nom varied θs =
    sumVec ops (zipWith (λ θ v → _*R_ ops θ (_-R_ ops v nom)) θs varied)

linearTemplate
  : ∀ {nVars nBins W}
  → RingOps W
  → StatTemplate nVars nBins W
  → NuisanceParams nVars W
  → Vec W nBins
linearTemplate ops tmpl θs =
  let nom = nominal tmpl
      vars = shiftedVec tmpl
  in tabulate (λ b →
       let nb = lookup nom b
           vb = tabulate (λ v → lookup (lookup vars v) b)
       in _+R_ ops nb (binDeltaSum ops nb vb θs))

-- Abstract log-likelihood primitive kernel.
-- Instantiate with:
--   * `agda-reals` for constructive real analysis proofs,
--   * `qbs` for quasi-Borel probabilistic semantics,
--   * `agda-MLIR` for compiled, reverse-mode AD differentiable likelihoods.
record LikelihoodOps (W : Set) : Set where
  field
    ring        : RingOps W
    negLogPois  : W → W → W   -- (observed, expected) ↦ -log Pois(obs | exp)
    negLogGauss : W → W       -- θ ↦ -log N(θ | 0, 1) (e.g. ½ θ²)

open LikelihoodOps public

-- Binned negative log-likelihood (NLL) at given `μ` and `θ` (the name says
-- "profile", but nothing here minimises over `θ`):
--   NLL(data; μ, θ) = Σ_b (-log Pois(data_b | exp_b(μ, θ))) + Σ_v (-log N(θ_v | 0, 1))
profileNLL
  : ∀ {nVars nBins W}
  → LikelihoodOps W
  → Vec W nBins                 -- observed data yields per bin
  → W                           -- signal strength μ (multiplies signal template)
  → StatTemplate nVars nBins W  -- signal template (with systematic variations)
  → StatTemplate nVars nBins W  -- background template (with systematic variations)
  → NuisanceParams nVars W      -- nuisance parameters θ
  → W
profileNLL ops obs μ sigTmpl bkgTmpl θs =
  let r      = ring ops
      sig    = linearTemplate r sigTmpl θs
      bkg    = linearTemplate r bkgTmpl θs
      expVec = zipWith (λ s b → _+R_ r (_*R_ r μ s) b) sig bkg
      pois   = sumVec r (zipWith (negLogPois ops) obs expVec)
      constr = sumVec r (tabulate (λ v → negLogGauss ops (lookup θs v)))
  in _+R_ r pois constr

-- Information-theoretic sensitivity metrics interface (adapter seam for `qbs`).
record InfoMetrics (nBins : ℕ) (W : Set) : Set where
  field
    entropy      : Vec W nBins → W
    klDivergence : Vec W nBins → Vec W nBins → W

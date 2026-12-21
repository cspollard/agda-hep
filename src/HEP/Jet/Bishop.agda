{-# OPTIONS --without-K --safe #-}

-- Concrete instantiation of `agda-jet`'s machine-checked ε-δ IRC safety
-- theorem for e⁺e⁻ Durham kₜ (`Jet.Theorems.EEKtTheorems.EE-Kt-isIRCSafe`)
-- over `agda-reals`'s constructive Bishop reals (`Data.Real.Bishop`).
--
-- This connects Pillars 2 (`agda-reals`) and 3 (`agda-jet`) end-to-end
-- with zero classical axioms, zero holes, and zero postulates.
module HEP.Jet.Bishop where

open import Level using (0ℓ)

open import Data.Real.Bishop using (ℝ; 0ℝ; _<_)
open import Data.Real.Bishop.Instances.Field using (orderedHeytingField)
open import Data.Real.Bishop.Instances.Lattice using (isPseudoOrderedLattice)

import Algebra.OrderedHeytingField as J
import Algebra.OrderedHeytingField.Min as JMin
import Jet.Event as EvMod
import Jet.Theorems as JT
open import HEP.Jet.FromReals using (toJetOHF; toJetHasMin)

-- `agda-jet` ordered Heyting field instance backed by Bishop reals.
bishopJetOHF : J.OrderedHeytingField 0ℓ 0ℓ 0ℓ 0ℓ 0ℓ
bishopJetOHF = toJetOHF orderedHeytingField

-- `agda-jet` continuous lattice minimum backed by Bishop's pointwise `_⊓_`.
bishopHasMin : JMin.HasMin bishopJetOHF
bishopHasMin = toJetHasMin orderedHeytingField isPseudoOrderedLattice

open import Physics.Kinematics.EE bishopJetOHF public using (EE-KinematicSpace)

-- Re-exported `agda-jet` theorems specialized to constructive Bishop reals.
module Theorems = JT bishopJetOHF bishopHasMin

-- Direct headline certificate: for any Q² > 0, y_cut > 0, and HardCut HC over
-- Bishop reals, e⁺e⁻ Durham kₜ is machine-checked ε-δ collinear AND infrared
-- safe.
module EEKtBishop
  (Q²    : ℝ) (0<Q²   : 0ℝ < Q²)
  (y-cut : ℝ) (0<ycut : 0ℝ < y-cut)
  (HC    : EvMod.HardCut bishopJetOHF EE-KinematicSpace) where

  open Theorems.EEKtTheorems Q² 0<Q² y-cut 0<ycut HC public
    using (EE-Kt-isIRCSafe)

{-# OPTIONS --without-K --safe #-}

-- Pillar 2 adapter: instantiating `HEP.Physics.Kinematics.RingOps` from
-- `agda-reals`'s constructive `OrderedHeytingField` (`deps/agda-reals`)!
--
-- This gives exact constructive-real Lorentz 4-vector kinematics
-- (`dotMinkowski`, `mass2`, `pt2`, `invMass2`, `deltaR2`) with zero classical
-- axioms, zero holes, and zero postulates.
module HEP.Reals.Kinematics where

open import Level using (0ℓ)
open import Data.Real.Abstract.Field.Bundles using (OrderedHeytingField)

open import HEP.Physics.Kinematics
  using (RingOps; LVec; addLVec; scaleLVec; dotMinkowski; mass2; pt2; invMass2; deltaR2)

-- Convert any level-0 `OrderedHeytingField` from `agda-reals` into `RingOps`.
ringFromOHF : ∀ {ℓ₁ ℓ₂ ℓ₃} → (F : OrderedHeytingField 0ℓ ℓ₁ ℓ₂ ℓ₃) → RingOps (OrderedHeytingField.Carrier F)
ringFromOHF F = record
  { 0#   = OrderedHeytingField.0# F
  ; 1#   = OrderedHeytingField.1# F
  ; _+R_ = OrderedHeytingField._+_ F
  ; _-R_ = λ x y → OrderedHeytingField._+_ F x (OrderedHeytingField.-_ F y)
  ; _*R_ = OrderedHeytingField._*_ F
  ; negR = OrderedHeytingField.-_ F
  }

-- Direct constructive-real Lorentz kinematics module parameterized by any
-- `agda-reals` ordered Heyting field (e.g., Bishop reals `Data.Real.Bishop`).
module WithRealField {ℓ₁ ℓ₂ ℓ₃} (F : OrderedHeytingField 0ℓ ℓ₁ ℓ₂ ℓ₃) where
  open OrderedHeytingField F using (Carrier)

  ℝ-ring : RingOps Carrier
  ℝ-ring = ringFromOHF F

  ℝ-LVec : Set
  ℝ-LVec = LVec Carrier

  _·ₘ_ : ℝ-LVec → ℝ-LVec → Carrier
  _·ₘ_ = dotMinkowski ℝ-ring

  m² : ℝ-LVec → Carrier
  m² = mass2 ℝ-ring

  pT² : ℝ-LVec → Carrier
  pT² = pt2 ℝ-ring

  m₁₂² : ℝ-LVec → ℝ-LVec → Carrier
  m₁₂² = invMass2 ℝ-ring

  ΔR² : Carrier → Carrier → Carrier → Carrier → Carrier
  ΔR² = deltaR2 ℝ-ring

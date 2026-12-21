{-# OPTIONS --without-K --safe #-}

-- Concrete Bishop constructive-real instantiation of `HEP.Physics.Kinematics`
-- using `deps/agda-reals` (`Data.Real.Bishop`).
--
-- Provides `bishopRing : RingOps ℝ` and exact constructive-real Lorentz
-- 4-vector kinematics (`ℝ-LVec`, `m²`, `pT²`, `m₁₂²`, `ΔR²`) with zero
-- classical axioms, zero holes, and zero postulates.
module HEP.Reals.Bishop where

open import Data.Real.Bishop using (ℝ; 0ℝ; 1ℝ; _+_; _*_; -_)

open import HEP.Physics.Kinematics
  using (RingOps; LVec; zeroLVec; addLVec; scaleLVec; dotMinkowski; mass2; pt2; invMass2; deltaR2)

bishopRing : RingOps ℝ
bishopRing = record
  { 0#   = 0ℝ
  ; 1#   = 1ℝ
  ; _+R_ = _+_
  ; _-R_ = λ x y → x + (- y)
  ; _*R_ = _*_
  ; negR = -_
  }

ℝ-LVec : Set
ℝ-LVec = LVec ℝ

zeroℝ-LVec : ℝ-LVec
zeroℝ-LVec = zeroLVec bishopRing

addℝ-LVec : ℝ-LVec → ℝ-LVec → ℝ-LVec
addℝ-LVec = addLVec bishopRing

scaleℝ-LVec : ℝ → ℝ-LVec → ℝ-LVec
scaleℝ-LVec = scaleLVec bishopRing

_·ₘ_ : ℝ-LVec → ℝ-LVec → ℝ
_·ₘ_ = dotMinkowski bishopRing

m² : ℝ-LVec → ℝ
m² = mass2 bishopRing

pT² : ℝ-LVec → ℝ
pT² = pt2 bishopRing

m₁₂² : ℝ-LVec → ℝ-LVec → ℝ
m₁₂² = invMass2 bishopRing

ΔR² : ℝ → ℝ → ℝ → ℝ → ℝ
ΔR² = deltaR2 bishopRing

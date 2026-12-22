{-# OPTIONS --without-K --safe #-}

-- Checks only that concrete Bishop-real kinematics and the AD lowering of
-- `profileNLL` type-check; nothing here asserts a value.
module DeepTests where

open import Data.String.Base using (String)

open import HEP.Reals.Bishop using (bishopRing; ℝ-LVec; zeroℝ-LVec; m²; m₁₂²)
open import HEP.MLIR.StatsAD using (exampleProfileNLL-dθ-MLIR)

-- Constructive Bishop-real Lorentz vector sanity check:
_ : ℝ-LVec
_ = zeroℝ-LVec

-- Real MLIR emission of `(profileNLL, ∂profileNLL/∂θ₀)`:
sampleStatsAD-MLIR : String
sampleStatsAD-MLIR = exampleProfileNLL-dθ-MLIR

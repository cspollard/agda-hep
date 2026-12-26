{-# OPTIONS --without-K --safe #-}

-- The kernel correctness theorem (`HEP.MLIR.Trial.Correct.update-correct`)
-- re-exported as the specification entry point for `HEP.MLIR.Compile`.
--
-- For any analysis `a` satisfying `Checked a`, one step of the lowered kernel
-- (`HEP.MLIR.Trial.Lower.Kernel.update`) adds to every cell of every computed
-- output at every variation point exactly what `HEP.Semantics.Specification`
-- gives on the truncated event (`truncate (input i)`).
module HEP.MLIR.KernelSpec where

open import HEP.DSL.Analysis using (Analysis)
open import HEP.MLIR.Trial.Statement public using (Checked; Correct)
open import HEP.MLIR.Trial.Correct public using (update-correct)
open import HEP.MLIR.CompileProofs public using (compiled-check; checked-sf; checked-axes; checked-rows)

{-# OPTIONS --without-K --safe #-}

-- End-to-end kernel correctness for `HEP.MLIR.Compile`:
--
-- If `compile name a ≡ inj₂ mlir`, then `a` satisfies `Checked a`
-- (`HEP.MLIR.Trial.CheckProofs.check-to-checked`), and one step of the lowered
-- kernel (`HEP.MLIR.Trial.Lower.Kernel.update`) adds to every cell of every
-- computed output at every variation point exactly what
-- `HEP.Semantics.Specification` gives on the truncated event (`truncate (input i)`).
module HEP.MLIR.KernelSpec where

open import Data.String.Base using (String)
open import Data.Sum.Base using (inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import HEP.DSL.Analysis using (Analysis)
open import HEP.MLIR.Compile using (compile)
open import HEP.MLIR.Trial.Statement public using (Checked; Correct)
open import HEP.MLIR.Trial.Correct public using (update-correct)
open import HEP.MLIR.CompileProofs public
  using (compiled-check; compiled-checked; checked-sf; checked-axes; checked-rows)

compiled-correct : ∀ {Γ} name (a : Analysis Γ) {mlir}
                 → Correct a (compile name a ≡ inj₂ mlir)
compiled-correct name a compiled =
  update-correct a (compiled-checked name a compiled)

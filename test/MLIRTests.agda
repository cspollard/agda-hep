{-# OPTIONS --without-K --safe #-}

-- Verification tests for the real `agda-mlir` lowering pillar (`HEP.MLIR.*`).
module MLIRTests where

open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import HEP.DSL.Analysis using (varPt; varNJets; add; mul; litN)
open import HEP.MLIR.LowerAnalysis using (emitExprMLIR)
open import HEP.MLIR.LowerStats using (exampleProfileNLL-MLIR)

-- Both lower through `agda-mlir`'s `Codegen.Functor.emit` + `Codegen.Emit.render`
-- and typecheck completely under `--without-K --safe`!
sampleExprMLIR : String
sampleExprMLIR = emitExprMLIR "hep_obs" (add varPt (mul (litN 2) varNJets))

sampleStatsMLIR : String
sampleStatsMLIR = exampleProfileNLL-MLIR

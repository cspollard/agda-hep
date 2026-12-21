{-# OPTIONS --without-K --safe #-}

-- Verification tests for the real `agda-mlir` lowering pillar (`HEP.MLIR.*`).
module MLIRTests where

open import Data.Bool.Base using (true; false)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product using (_,_)
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import HEP.DSL.Types using (Event; mkEvent)
open import HEP.DSL.Analysis
  using (Analysis; _∥_; varPt; varNJets; varTrig; varBarrel; add; mul; litN;
         andB; ge; channelWithCut; condSF; withVar; hist1D)
open import HEP.DSL.Surface using (trigAndPt; basicKinH; channelsWithLabels)
open import HEP.Backend.Eval using (FillRecord; mkFill; evalStream)
open import HEP.MLIR.LowerAnalysis using (emitExprMLIR)
open import HEP.MLIR.LowerKernel using (emitAnalysisKernelMLIR)
open import HEP.MLIR.LowerBatch using (BinTable; mkBinSpec; emitBatchKernelMLIR)
open import HEP.MLIR.LowerStats using (exampleProfileNLL-MLIR)

-- All lower through `agda-mlir`'s `Codegen.Functor.emit` / `Codegen.Prog`
-- and typecheck completely under `--without-K --safe`!
sampleExprMLIR : String
sampleExprMLIR = emitExprMLIR "hep_obs" (add varPt (mul (litN 2) varNJets))

sampleBins : BinTable
sampleBins = ("SR/pt" , mkBinSpec 0 300) ∷ ("SR/njets" , mkBinSpec 0 10) ∷ []

sampleKernelMLIR : String
sampleKernelMLIR =
  emitAnalysisKernelMLIR 1024
    (channelsWithLabels (("SR" , trigAndPt 25) ∷ ("CR" , varTrig) ∷ []) basicKinH)

sampleBatchKernelMLIR : String
sampleBatchKernelMLIR =
  emitBatchKernelMLIR 8 128 sampleBins
    (channelsWithLabels (("SR" , trigAndPt 25) ∷ ("CR" , varTrig) ∷ []) basicKinH)

sampleStatsMLIR : String
sampleStatsMLIR = exampleProfileNLL-MLIR

-- Step 5 oracle: exact same 8 synthetic events & analysis as `runtime/test_equiv.c`.
oracleAnalysis : Analysis
oracleAnalysis =
  channelWithCut "signal" (andB varTrig (ge varPt (litN 25)))
    (condSF varBarrel 0 (litN 2) (litN 3)
      ( hist1D "pt" 30 varPt
      ∥ withVar 1 (hist1D "njets" 10 varNJets)
      ))

oracleEvents : List (Event _)
oracleEvents =
    mkEvent 1 10 0 2 true  true
  ∷ mkEvent 1 30 0 3 false true
  ∷ mkEvent 1 30 0 2 true  true
  ∷ mkEvent 1 35 1 2 true  false
  ∷ mkEvent 1 60 0 5 true  true
  ∷ mkEvent 1 20 1 4 true  false
  ∷ mkEvent 1 90 1 1 true  false
  ∷ mkEvent 1 25 1 2 false false
  ∷ []

-- Verified by `refl`: matches the fills accumulated in `runtime/test_equiv.c`.
_ : evalStream oracleAnalysis oracleEvents ≡
      mkFill "signal/pt"    nothing  30 30 2
    ∷ mkFill "signal/njets" (just 1) 10  2 2
    ∷ mkFill "signal/pt"    nothing  30 35 3
    ∷ mkFill "signal/njets" (just 1) 10  2 3
    ∷ mkFill "signal/pt"    nothing  30 60 2
    ∷ mkFill "signal/njets" (just 1) 10  5 2
    ∷ mkFill "signal/pt"    nothing  30 90 3
    ∷ mkFill "signal/njets" (just 1) 10  1 3
    ∷ []
_ = refl

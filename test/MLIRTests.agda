{-# OPTIONS --without-K --safe #-}

-- Verification tests for the real `agda-mlir` lowering pillar (`HEP.MLIR.*`).
module MLIRTests where

open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product using (_,_)
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import HEP.DSL.Types using (fromℕℚ)
open import HEP.DSL.Analysis using (_∥_; add; mul; litN; #_)
open import HEP.DSL.Surface using (channelsWithLabels)
open import HEP.Examples.Toy
open import HEP.Backend.Eval using (mkFill; evalStream)
open import HEP.MLIR.LowerAnalysis
  using (emitExprMLIR; emitAnalysisKernelMLIR; emitBatchKernelMLIR)
open import HEP.MLIR.LowerStats using (exampleProfileNLL-MLIR)

-- All lower through `agda-mlir`'s `Codegen.Functor.emit` / `Codegen.Prog`
-- and typecheck completely under `--without-K --safe`!
sampleExprMLIR : String
sampleExprMLIR = emitExprMLIR {Toy} "hep_obs" (add (# "pt") (mul (litN 2) (# "njets")))

sampleKernelMLIR : String
sampleKernelMLIR =
  emitAnalysisKernelMLIR "hep_scalar"
    (channelsWithLabels (("SR" , trigAndPt 25) ∷ ("CR" , # "pass_trig") ∷ []) basicKinH)

sampleBatchKernelMLIR : String
sampleBatchKernelMLIR =
  emitBatchKernelMLIR 8 "hep_batch"
    (channelsWithLabels (("SR" , trigAndPt 25) ∷ ("CR" , # "pass_trig") ∷ []) basicKinH)

sampleStatsMLIR : String
sampleStatsMLIR = exampleProfileNLL-MLIR

-- Oracle on the eight demo events. `make rt-test` compares the compiled kernels
-- with `Eval` on many more (see `exe/Emit.agda`).
private
  pt-fill njets-fill : _ → _ → _
  pt-fill    x w = mkFill "signal/pt"    nothing  ptAxis    (fromℕℚ x) (fromℕℚ w)
  njets-fill x w = mkFill "signal/njets" (just 1) nJetsAxis (fromℕℚ x) (fromℕℚ w)

_ : evalStream demoAnalysis demoEvents ≡
      pt-fill 30 2 ∷ njets-fill 2 2
    ∷ pt-fill 35 3 ∷ njets-fill 2 3
    ∷ pt-fill 60 2 ∷ njets-fill 5 2
    ∷ pt-fill 90 3 ∷ njets-fill 1 3
    ∷ []
_ = refl

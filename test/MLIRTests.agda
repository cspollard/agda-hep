{-# OPTIONS --without-K --safe #-}

-- Verification tests for the real `agda-mlir` lowering pillar (`HEP.MLIR.*`).
module MLIRTests where

open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product using (_,_)
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import HEP.DSL.Types using (fromℕℚ; toℚ; dec)
open import HEP.DSL.Analysis using (_∥_; add; mul; litN; #_)
open import HEP.DSL.Surface using (channelsWithLabels)
open import HEP.Examples.Toy
open import HEP.DSL.Variations using (Universe)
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
  -- A fill in the nominal universe (`nothing`) or in variation 1.
  pt njets : Universe → _ → _ → _
  pt    u x w = mkFill "signal/pt"    u ptAxis    x (fromℕℚ w)
  njets u x w = mkFill "signal/njets" u nJetsAxis (fromℕℚ x) (fromℕℚ w)

  nom up : Universe
  nom = nothing
  up  = just jes

  n : _ → _
  n = fromℕℚ

_ : evalStream demoAnalysis demoEvents ≡
      pt nom (n 30) 2 ∷ njets nom 2 2
    ∷ pt up (toℚ (dec 375 1)) 2 ∷ njets up 2 2
    ∷ pt nom (n 35) 3 ∷ njets nom 2 3
    ∷ pt up (toℚ (dec 4375 2)) 3 ∷ njets up 2 3
    ∷ pt nom (n 60) 2 ∷ njets nom 5 2
    ∷ pt up (n 75) 2 ∷ njets up 5 2
    -- pt = 20 fails nominally and passes when scaled to 25.
    ∷ pt up (n 25) 3 ∷ njets up 4 3
    ∷ pt nom (n 90) 3 ∷ njets nom 1 3
    ∷ pt up (toℚ (dec 1125 1)) 3 ∷ njets up 1 3
    ∷ []
_ = refl

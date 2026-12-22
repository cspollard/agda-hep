{-# OPTIONS --without-K --safe #-}

-- The way to get MLIR for an analysis: everything a harness calls, or the
-- reasons there is none (`HEP.Backend.Check`).
module HEP.MLIR.Compile where

open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.String.Base using (String) renaming (_++_ to _++ˢ_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Bool.Base using (if_then_else_)

open import HEP.DSL.Analysis using (Analysis)
open import HEP.Backend.Check
open import HEP.Backend.FillsOnce using (refilled)
open import HEP.MLIR.LowerAnalysis using (emitAnalysisKernelMLIR; emitBatchKernelMLIR; emitFinalize)

kernelNameProblems : String → List Problem
kernelNameProblems name = if validKernelName name then [] else badKernelName name ∷ []

batchProblems : Maybe ℕ → List Problem
batchProblems (just zero) = emptyBatch ∷ []
batchProblems _           = []

private
  batched : ∀ {Γ} → Maybe ℕ → String → Analysis Γ → String
  batched nothing  _    _ = ""
  batched (just B) name a = emitBatchKernelMLIR B (name ++ˢ "_batch") a

problems : ∀ {Γ} → Maybe ℕ → String → Analysis Γ → List Problem
problems b name a = kernelNameProblems name ++ batchProblems b ++ check a

-- The histograms whose `Σw²` the kernel sums per fill where a bin means `Σy²`
-- per event (`HEP.Semantics.PerEvent`), because one event may fill them twice.
-- For positive weights the kernel's number is then too small. Not a `Problem`:
-- yields and `Σwx` are right, and the MLIR is emitted.
perFillSumw2 : ∀ {Γ} → Analysis Γ → List String
perFillSumw2 = refilled

-- `compile b name a` is `@name_scalar`, `@name_finalize` and, for `b = just B`,
-- `@name_batch` with `B` events to a chunk.
compile : ∀ {Γ} → Maybe ℕ → String → Analysis Γ → List Problem ⊎ String
compile b name a with problems b name a
... | []       = inj₂ (emitAnalysisKernelMLIR (name ++ˢ "_scalar") a
                        ++ˢ batched b name a
                        ++ˢ emitFinalize (name ++ˢ "_finalize") a)
... | p ∷ ps   = inj₁ (p ∷ ps)

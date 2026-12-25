{-# OPTIONS --without-K --safe #-}

-- The way to get MLIR for an analysis: everything a harness calls, or the
-- reasons there is none (`HEP.Backend.Check`).
module HEP.MLIR.Compile where

open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.String.Base using (String) renaming (_++_ to _++ˢ_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Bool.Base using (if_then_else_)

open import HEP.DSL.Analysis using (Analysis)
open import HEP.Backend.Check
open import HEP.Backend.FillsOnce using (refilled)
open import HEP.MLIR.LowerAnalysis using (emitKernel; emitFinalize)
open import HEP.MLIR.Truncated using (emitTruncated)

kernelNameProblems : String → List Problem
kernelNameProblems name = if validKernelName name then [] else badKernelName name ∷ []

problems : ∀ {Γ} → String → Analysis Γ → List Problem
problems name a = kernelNameProblems name ++ check a

-- The histograms one event may fill twice (`HEP.Backend.FillsOnce`). Their bins
-- are right, as those of the others are (`HEP.MLIR.Kernel.kernel-bin`), but the
-- kernels keep each event's total of them in a scratch to square it. If there
-- are none, no scratch is allocated.
needScratch : ∀ {Γ} → Analysis Γ → List String
needScratch = refilled

-- `compile name a` is the kernel `@name`, `@name_finalize` and, if the schema has
-- collections, `@name_truncated`, which counts the events with more objects than
-- they may have (`HEP.MLIR.Truncated`).
compile : ∀ {Γ} → String → Analysis Γ → List Problem ⊎ String
compile {Γ} name a with problems name a
... | []       = inj₂ (emitKernel name a ++ˢ emitFinalize (name ++ˢ "_finalize") a
                         ++ˢ emitTruncated (name ++ˢ "_truncated") Γ)
... | p ∷ ps   = inj₁ (p ∷ ps)

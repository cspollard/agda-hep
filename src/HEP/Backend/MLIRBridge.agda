{-# OPTIONS --without-K --safe #-}

-- Structural bridge aligning `agda-hep` types and analyses with `agda-MLIR`.
--
-- Mirrors `agda-MLIR`'s `Syntax.Ty` / `Syntax.Sig` types directly inside
-- `agda-hep` so the core stays free of `agda-reals` while making the eventual
-- `agda-hep-mlir` adapter package a trivial 1-file mapping into
-- `Syntax.Free Σ_HEP` and `Syntax.Prog Σ_HEP` (see `docs/roadmap.md`).
module HEP.Backend.MLIRBridge where

open import Data.List.Base using (List; []; _∷_; length)
open import Data.Nat.Base using (ℕ)
open import Data.String.Base using (String)

open import HEP.DSL.TypedExpr using (BTy; scalar; bool; index)
open import HEP.DSL.Analysis using (Analysis)
open import HEP.Backend.Static using (StaticReport; analyze; hists; sfSlots; varIds)
open import HEP.Backend.VectorIR using (VecStmt; lowerAnalysis; emitKernel)

-- Mirror of `agda-MLIR`'s `Syntax.Ty.Scalar` (exact constructor match).
data MLIRScalar : Set where
  i1 i32 i64 index f32 f64 : MLIRScalar

-- 1-to-1 mapping from `HEP.DSL.TypedExpr.BTy` to `agda-MLIR`'s `Scalar`.
toMLIRScalar : BTy → MLIRScalar
toMLIRScalar scalar = f64
toMLIRScalar bool   = i1
toMLIRScalar index  = index

-- Static allocation schema derived from `StaticReport` prior to codegen.
-- Maps directly to `memref<nVars x nHists x maxBins x 3 x f64>` in MLIR.
record TensorPlan : Set where
  constructor mkTensorPlan
  field
    nVariations : ℕ
    nHists      : ℕ
    nSFSlots    : ℕ
    momentsPerBin : ℕ

open TensorPlan public

planFromReport : StaticReport → TensorPlan
planFromReport r = mkTensorPlan
  (Data.Nat.Base.suc (length (varIds r))) -- 1 nominal + n systematic variations
  (length (hists r))
  (length (sfSlots r))
  3                                        -- (sumw, sumw2, sumwx)

-- Complete lowered program bundle ready for `agda-MLIR`'s `Codegen.Prog`.
record MLIRBundle : Set where
  constructor mkBundle
  field
    tensorPlan : TensorPlan
    report     : StaticReport
    kernelIR   : VecStmt
    mlirText   : String

open MLIRBundle public

compileToBundle : Analysis → MLIRBundle
compileToBundle a =
  let rep = analyze a
  in mkBundle (planFromReport rep) rep (lowerAnalysis a) (emitKernel a)

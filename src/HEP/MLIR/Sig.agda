{-# OPTIONS --without-K --safe #-}

-- Concrete HEP generator signature for `agda-mlir` (`deps/agda-mlir`).
--
-- Plugs directly into `agda-mlir`'s:
--   * `Syntax.Free ΣHEP`      (free cartesian category over HEP ops)
--   * `Codegen.Functor ΣHEP`  (strictly cartesian functor `emit : Free ΣHEP → Code ΣHEP`)
--   * `Codegen.Emit`          (real SSA-named MLIR text printer)
--
-- Covers both analysis/physics primitives AND statistical likelihood primitives
-- (`negLogPois`, `negLogGauss`).
module HEP.MLIR.Sig where

open import Data.Bool.Base using (Bool; true; false)
import Data.Bool.Properties as BoolP
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Properties as ℕP
open import Data.Nat.Show using (show)
open import Data.List.Base using ([]; _∷_)
open import Data.String.Base using (String; _++_)
open import Relation.Binary.PropositionalEquality.Core using (refl; cong)
open import Relation.Nullary.Decidable.Core using (yes; no)

open import Linear.Prod using (Prod; ι; _⊗_)
open import Syntax.Ty using (Scalar; i1; i32; f64; index; Ty; scalar; tensor; Obj; 𝟙; ‵_; _×_; _,_)
open import Syntax.Sig using (Sig)
open import Syntax.DecEq using (Dec₂; Het₂; ⌊_⌋)
open import Codegen.Emit using (PrintGen; Names; commaSep)

-- Shorthand MLIR scalar & tensor objects used across `HEP.MLIR.*`.
F64 : Obj
F64 = ‵ scalar f64

I1 : Obj
I1 = ‵ scalar i1

I32 : Obj
I32 = ‵ scalar i32

IDX : Obj
IDX = ‵ scalar index

-- Static-shape SoA columnar batch vectors of width `B`.
BatchF64 : ℕ → Obj
BatchF64 B = ‵ tensor (ι B) f64

BatchI1 : ℕ → Obj
BatchI1 B = ‵ tensor (ι B) i1

batchF64Str : ℕ → String
batchF64Str B = "tensor<" ++ show B ++ "xf64>"

batchI1Str : ℕ → String
batchI1Str B = "tensor<" ++ show B ++ "xi1>"

-- Static-shape dense histogram tensor: `[nVars, nHists, nBins, 3]` of `f64`
-- holding `(sumw, sumw2, sumwx)` per bin.
HistProd : ℕ → ℕ → ℕ → Prod
HistProd nVars nHists nBins = (ι nVars ⊗ ι nHists) ⊗ (ι nBins ⊗ ι 3)

HistTensor : ℕ → ℕ → ℕ → Obj
HistTensor nVars nHists nBins = ‵ tensor (HistProd nVars nHists nBins) f64

histShapeStr : ℕ → ℕ → ℕ → String
histShapeStr nVars nHists nBins =
  "tensor<" ++ show nVars ++ "x" ++ show nHists ++ "x" ++ show nBins ++ "x3xf64>"

-- Open signature of HEP primitive operations in `agda-mlir`.
data ΣHEP : Sig where
  -- Constants
  constF64    : ℕ → ΣHEP 𝟙 F64
  constI1     : Bool → ΣHEP 𝟙 I1
  constI32    : ℕ → ΣHEP 𝟙 I32
  constIdx    : ℕ → ΣHEP 𝟙 IDX
  -- Scalar arithmetic (f64)
  addF64      : ΣHEP (F64 × F64) F64
  subF64      : ΣHEP (F64 × F64) F64
  mulF64      : ΣHEP (F64 × F64) F64
  selectF64   : ΣHEP (I1 × F64 × F64) F64
  -- Predicates
  cmpGeF64    : ΣHEP (F64 × F64) I1
  andI1       : ΣHEP (I1 × I1) I1
  notI1       : ΣHEP I1 I1
  -- Columnar event load, binning, and histogram accumulation
  loadEvent   : ΣHEP IDX (F64 × F64 × I1 × I1)
  binIndex    : (nBins : ℕ) → ΣHEP F64 IDX
  zeroHist    : (nVars nHists nBins : ℕ) → ΣHEP 𝟙 (HistTensor nVars nHists nBins)
  histAccum   : (nVars nHists nBins : ℕ)
              → ΣHEP (HistTensor nVars nHists nBins × IDX × IDX × IDX × I1 × F64 × F64)
                     (HistTensor nVars nHists nBins)
  -- Vectorized SoA batch ops over `tensor<Bxf64>` / `tensor<Bxi1>`
  splatF64       : (B : ℕ) → ℕ → ΣHEP 𝟙 (BatchF64 B)
  splatI1        : (B : ℕ) → Bool → ΣHEP 𝟙 (BatchI1 B)
  addVecF64      : (B : ℕ) → ΣHEP (BatchF64 B × BatchF64 B) (BatchF64 B)
  mulVecF64      : (B : ℕ) → ΣHEP (BatchF64 B × BatchF64 B) (BatchF64 B)
  selectVecF64   : (B : ℕ) → ΣHEP (BatchI1 B × BatchF64 B × BatchF64 B) (BatchF64 B)
  cmpGeVecF64    : (B : ℕ) → ΣHEP (BatchF64 B × BatchF64 B) (BatchI1 B)
  andVecI1       : (B : ℕ) → ΣHEP (BatchI1 B × BatchI1 B) (BatchI1 B)
  notVecI1       : (B : ℕ) → ΣHEP (BatchI1 B) (BatchI1 B)
  loadBatch      : (B : ℕ) → ΣHEP IDX (BatchF64 B × BatchF64 B × BatchI1 B × BatchI1 B)
  histAccumBatch : (B nVars nHists nBins lo hi : ℕ)
                 → ΣHEP (HistTensor nVars nHists nBins × IDX × IDX × BatchI1 B × BatchF64 B × BatchF64 B)
                        (HistTensor nVars nHists nBins)
  -- Statistical likelihood primitives (used by `HEP.MLIR.LowerStats`)
  negLogPois  : ΣHEP (F64 × F64) F64
  negLogGauss : ΣHEP F64 F64

-- Real MLIR dialect printer plugged into `agda-mlir`'s `Codegen.Emit`.
printHEP : PrintGen ΣHEP
printHEP (constF64 n)    _                       (‵ r) =
  (r ++ " = arith.constant " ++ show n ++ ".0 : f64") ∷ []
printHEP (constI1 true)  _                       (‵ r) =
  (r ++ " = arith.constant true : i1") ∷ []
printHEP (constI1 false) _                       (‵ r) =
  (r ++ " = arith.constant false : i1") ∷ []
printHEP (constI32 n)    _                       (‵ r) =
  (r ++ " = arith.constant " ++ show n ++ " : i32") ∷ []
printHEP (constIdx n)    _                       (‵ r) =
  (r ++ " = arith.constant " ++ show n ++ " : index") ∷ []
printHEP addF64          (‵ a , ‵ b)             (‵ r) =
  (r ++ " = arith.addf " ++ a ++ ", " ++ b ++ " : f64") ∷ []
printHEP subF64          (‵ a , ‵ b)             (‵ r) =
  (r ++ " = arith.subf " ++ a ++ ", " ++ b ++ " : f64") ∷ []
printHEP mulF64          (‵ a , ‵ b)             (‵ r) =
  (r ++ " = arith.mulf " ++ a ++ ", " ++ b ++ " : f64") ∷ []
printHEP selectF64       (‵ c , ‵ t , ‵ f)       (‵ r) =
  (r ++ " = arith.select " ++ c ++ ", " ++ t ++ ", " ++ f ++ " : f64") ∷ []
printHEP cmpGeF64        (‵ a , ‵ b)             (‵ r) =
  (r ++ " = arith.cmpf oge, " ++ a ++ ", " ++ b ++ " : f64") ∷ []
printHEP andI1           (‵ a , ‵ b)             (‵ r) =
  (r ++ " = arith.andi " ++ a ++ ", " ++ b ++ " : i1") ∷ []
printHEP notI1           (‵ a)                   (‵ r) =
  (r ++ " = arith.xori " ++ a ++ ", true : i1") ∷ []
printHEP loadEvent       (‵ idx)                 (‵ pt , ‵ nj , ‵ tr , ‵ br) =
  (pt ++ ", " ++ nj ++ ", " ++ tr ++ ", " ++ br
      ++ " = func.call @hep_load_event(" ++ idx ++ ") : (index) -> (f64, f64, i1, i1)") ∷ []
printHEP (binIndex nb)   (‵ obs)                 (‵ r) =
  (r ++ " = func.call @hep_bin_index(" ++ obs ++ ", " ++ show nb ++ ") : (f64, index) -> index") ∷ []
printHEP (zeroHist nv nh nb) _                   (‵ r) =
  let ty = histShapeStr nv nh nb
  in (r ++ " = arith.constant dense<0.0> : " ++ ty) ∷ []
printHEP (histAccum nv nh nb) (‵ h , ‵ v , ‵ hi , ‵ b , ‵ m , ‵ w , ‵ x) (‵ r) =
  let ty = histShapeStr nv nh nb
  in (r ++ " = func.call @hep_hist_accum("
        ++ h ++ ", " ++ v ++ ", " ++ hi ++ ", " ++ b ++ ", "
        ++ m ++ ", " ++ w ++ ", " ++ x
        ++ ") : (" ++ ty ++ ", index, index, index, i1, f64, f64) -> " ++ ty) ∷ []
printHEP (splatF64 B n) _ (‵ r) =
  (r ++ " = arith.constant dense<" ++ show n ++ ".0> : " ++ batchF64Str B) ∷ []
printHEP (splatI1 B true) _ (‵ r) =
  (r ++ " = arith.constant dense<true> : " ++ batchI1Str B) ∷ []
printHEP (splatI1 B false) _ (‵ r) =
  (r ++ " = arith.constant dense<false> : " ++ batchI1Str B) ∷ []
printHEP (addVecF64 B) (‵ a , ‵ b) (‵ r) =
  (r ++ " = arith.addf " ++ a ++ ", " ++ b ++ " : " ++ batchF64Str B) ∷ []
printHEP (mulVecF64 B) (‵ a , ‵ b) (‵ r) =
  (r ++ " = arith.mulf " ++ a ++ ", " ++ b ++ " : " ++ batchF64Str B) ∷ []
printHEP (selectVecF64 B) (‵ c , ‵ t , ‵ f) (‵ r) =
  (r ++ " = arith.select " ++ c ++ ", " ++ t ++ ", " ++ f ++ " : " ++ batchI1Str B ++ ", " ++ batchF64Str B) ∷ []
printHEP (cmpGeVecF64 B) (‵ a , ‵ b) (‵ r) =
  (r ++ " = arith.cmpf oge, " ++ a ++ ", " ++ b ++ " : " ++ batchF64Str B) ∷ []
printHEP (andVecI1 B) (‵ a , ‵ b) (‵ r) =
  (r ++ " = arith.andi " ++ a ++ ", " ++ b ++ " : " ++ batchI1Str B) ∷ []
printHEP (notVecI1 B) (‵ a) (‵ r) =
  (r ++ " = arith.xori " ++ a ++ ", dense<true> : " ++ batchI1Str B) ∷ []
printHEP (loadBatch B) (‵ idx) (‵ pt , ‵ nj , ‵ tr , ‵ br) =
  let bf = batchF64Str B
      bi = batchI1Str B
  in (pt ++ ", " ++ nj ++ ", " ++ tr ++ ", " ++ br
      ++ " = func.call @hep_load_batch_" ++ show B ++ "(" ++ idx
      ++ ") : (index) -> (" ++ bf ++ ", " ++ bf ++ ", " ++ bi ++ ", " ++ bi ++ ")") ∷ []
printHEP (histAccumBatch B nv nh nb lo hi) (‵ h , ‵ v , ‵ hi′ , ‵ m , ‵ w , ‵ x) (‵ r) =
  let ty = histShapeStr nv nh nb
      bf = batchF64Str B
      bi = batchI1Str B
  in (r ++ " = func.call @hep_hist_accum_batch_" ++ show B
        ++ "(" ++ h ++ ", " ++ v ++ ", " ++ hi′ ++ ", " ++ m ++ ", " ++ w ++ ", " ++ x
        ++ ", " ++ show lo ++ ".0, " ++ show hi ++ ".0"
        ++ ") : (" ++ ty ++ ", index, index, " ++ bi ++ ", " ++ bf ++ ", " ++ bf
        ++ ", f64, f64) -> " ++ ty) ∷ []
printHEP negLogPois      (‵ obs , ‵ exp)         (‵ r) =
  (r ++ " = func.call @hep_neg_log_pois(" ++ obs ++ ", " ++ exp ++ ") : (f64, f64) -> f64") ∷ []
printHEP negLogGauss     (‵ θ)                   (‵ r) =
  (r ++ " = func.call @hep_neg_log_gauss(" ++ θ ++ ") : (f64) -> f64") ∷ []

-- Sound decidable equality on `ΣHEP` for `agda-mlir`'s `Codegen.CSE`.
eqHEP : Dec₂ ΣHEP
eqHEP (constF64 m) (constF64 n) with m ℕP.≟ n
... | yes refl = just refl
... | no _     = nothing
eqHEP (constI1 a) (constI1 b) with a BoolP.≟ b
... | yes refl = just refl
... | no _     = nothing
eqHEP (constI32 m) (constI32 n) with m ℕP.≟ n
... | yes refl = just refl
... | no _     = nothing
eqHEP (constIdx m) (constIdx n) with m ℕP.≟ n
... | yes refl = just refl
... | no _     = nothing
eqHEP addF64 addF64             = just refl
eqHEP subF64 subF64             = just refl
eqHEP mulF64 mulF64             = just refl
eqHEP selectF64 selectF64       = just refl
eqHEP cmpGeF64 cmpGeF64         = just refl
eqHEP andI1 andI1               = just refl
eqHEP notI1 notI1               = just refl
eqHEP loadEvent loadEvent       = just refl
eqHEP (binIndex m) (binIndex n) with m ℕP.≟ n
... | yes refl = just refl
... | no _     = nothing
eqHEP (zeroHist v₁ h₁ b₁) (zeroHist v₂ h₂ b₂)
  with v₁ ℕP.≟ v₂ | h₁ ℕP.≟ h₂ | b₁ ℕP.≟ b₂
... | yes refl | yes refl | yes refl = just refl
... | _        | _        | _        = nothing
eqHEP (histAccum v₁ h₁ b₁) (histAccum v₂ h₂ b₂)
  with v₁ ℕP.≟ v₂ | h₁ ℕP.≟ h₂ | b₁ ℕP.≟ b₂
... | yes refl | yes refl | yes refl = just refl
... | _        | _        | _        = nothing
eqHEP (splatF64 B₁ n₁) (splatF64 B₂ n₂)
  with B₁ ℕP.≟ B₂ | n₁ ℕP.≟ n₂
... | yes refl | yes refl = just refl
... | _        | _        = nothing
eqHEP (splatI1 B₁ a) (splatI1 B₂ b)
  with B₁ ℕP.≟ B₂ | a BoolP.≟ b
... | yes refl | yes refl = just refl
... | _        | _        = nothing
eqHEP (addVecF64 B₁) (addVecF64 B₂) with B₁ ℕP.≟ B₂
... | yes refl = just refl
... | no _     = nothing
eqHEP (mulVecF64 B₁) (mulVecF64 B₂) with B₁ ℕP.≟ B₂
... | yes refl = just refl
... | no _     = nothing
eqHEP (selectVecF64 B₁) (selectVecF64 B₂) with B₁ ℕP.≟ B₂
... | yes refl = just refl
... | no _     = nothing
eqHEP (cmpGeVecF64 B₁) (cmpGeVecF64 B₂) with B₁ ℕP.≟ B₂
... | yes refl = just refl
... | no _     = nothing
eqHEP (andVecI1 B₁) (andVecI1 B₂) with B₁ ℕP.≟ B₂
... | yes refl = just refl
... | no _     = nothing
eqHEP (notVecI1 B₁) (notVecI1 B₂) with B₁ ℕP.≟ B₂
... | yes refl = just refl
... | no _     = nothing
eqHEP (loadBatch B₁) (loadBatch B₂) with B₁ ℕP.≟ B₂
... | yes refl = just refl
... | no _     = nothing
eqHEP (histAccumBatch B₁ v₁ h₁ b₁ l₁ u₁) (histAccumBatch B₂ v₂ h₂ b₂ l₂ u₂)
  with B₁ ℕP.≟ B₂ | v₁ ℕP.≟ v₂ | h₁ ℕP.≟ h₂ | b₁ ℕP.≟ b₂ | l₁ ℕP.≟ l₂ | u₁ ℕP.≟ u₂
... | yes refl | yes refl | yes refl | yes refl | yes refl | yes refl = just refl
... | _        | _        | _        | _        | _        | _        = nothing
eqHEP negLogPois negLogPois     = just refl
eqHEP negLogGauss negLogGauss   = just refl
eqHEP _ _                       = nothing

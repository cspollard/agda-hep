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
open import Data.Nat.Base using (ℕ)
open import Data.Nat.Show using (show)
open import Data.List.Base using ([]; _∷_)
open import Data.String.Base using (String; _++_)

open import Syntax.Ty using (Scalar; i1; f64; index; Ty; scalar; Obj; 𝟙; ‵_; _×_; _,_)
open import Syntax.Sig using (Sig)
open import Codegen.Emit using (PrintGen; Names; commaSep)

-- Shorthand MLIR scalar objects used across `HEP.MLIR.*`.
F64 : Obj
F64 = ‵ scalar f64

I1 : Obj
I1 = ‵ scalar i1

IDX : Obj
IDX = ‵ scalar index

-- Open signature of HEP primitive operations in `agda-mlir`.
data ΣHEP : Sig where
  -- Constants
  constF64   : ℕ → ΣHEP 𝟙 F64
  constI1    : Bool → ΣHEP 𝟙 I1
  -- Scalar arithmetic (f64)
  addF64     : ΣHEP (F64 × F64) F64
  subF64     : ΣHEP (F64 × F64) F64
  mulF64     : ΣHEP (F64 × F64) F64
  selectF64  : ΣHEP (I1 × F64 × F64) F64
  -- Predicates
  cmpGeF64   : ΣHEP (F64 × F64) I1
  andI1      : ΣHEP (I1 × I1) I1
  notI1      : ΣHEP I1 I1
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
printHEP negLogPois      (‵ obs , ‵ exp)         (‵ r) =
  (r ++ " = func.call @hep_neg_log_pois(" ++ obs ++ ", " ++ exp ++ ") : (f64, f64) -> f64") ∷ []
printHEP negLogGauss     (‵ θ)                   (‵ r) =
  (r ++ " = func.call @hep_neg_log_gauss(" ++ θ ++ ") : (f64) -> f64") ∷ []

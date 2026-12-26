{-# OPTIONS --without-K --safe #-}

-- Concrete HEP scalar, column-load, binning, and likelihood primitives for
-- `agda-mlir` (`deps/agda-mlir`).
--
-- Kernel control flow (`loop`, `when`) and flat array cells (`get`, `set`,
-- `add`) live in `HEP.MLIR.Trial.Sig`, which extends `ΣHEP` via `old`.
module HEP.MLIR.Sig where

open import Data.Bool.Base using (Bool; true; false)
import Data.Bool.Properties as BoolP
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Properties as ℕP
import Data.String.Properties as StrP
open import Data.Nat.Show using (show)
open import Data.Product.Base using () renaming (_×_ to _×ᵖ_; _,_ to _,ᵖ_)
open import Data.Rational.Base using (_≤ᵇ_)
open import Data.List.Base using (List; []; _∷_) renaming (_++_ to _++ˡ_)
open import Data.String.Base using (String; _++_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Relation.Nullary.Decidable.Core using (yes; no)

open import Syntax.Ty using (i1; f64; index; Ty; scalar; Obj; 𝟙; ‵_; _×_; _,_)
open import Syntax.Sig using (Sig)
open import Syntax.DecEq using (Dec₂; yes!)
open import Codegen.Emit using (PrintGen)

open import HEP.DSL.Types
  using (Decimal; mkDec; natD; showDec; toℚ; Axis; mkAxis; Fields; BTy; num; bool)

-- Shorthand MLIR scalar objects used across `HEP.MLIR.*`.
F64 : Obj
F64 = ‵ scalar f64

I1 : Obj
I1 = ‵ scalar i1

IDX : Obj
IDX = ‵ scalar index

-- The type of a value of type `τ`.
ValTy : BTy → Ty
ValTy num  = scalar f64
ValTy bool = scalar i1

ValObj : BTy → Obj
ValObj τ = ‵ ValTy τ

-- A tuple of values, such as the state of a fold.
TupObj : Fields → Obj
TupObj []              = 𝟙
TupObj ((_ ,ᵖ τ) ∷ fs) = ValObj τ × TupObj fs

-- Open signature of scalar/load/binning/likelihood primitives in `agda-mlir`.
data ΣHEP : Sig where
  -- Constants
  constF      : Decimal → ΣHEP 𝟙 F64
  constB      : Bool → ΣHEP 𝟙 I1
  constIdx    : ℕ → ΣHEP 𝟙 IDX
  -- Elementwise arithmetic and predicates
  addF subF mulF : ΣHEP (F64 × F64) F64
  cmpGeF cmpEqF  : ΣHEP (F64 × F64) I1
  andI orI       : ΣHEP (I1 × I1) I1
  notI           : ΣHEP I1 I1
  selectF        : ΣHEP (I1 × F64 × F64) F64
  selectI        : ΣHEP (I1 × I1 × I1) I1
  -- Columnar loads at the event index
  loadNum     : String → ΣHEP IDX F64
  loadMask    : String → ΣHEP IDX I1
  loadWeight  : ΣHEP IDX F64
  -- A field of object `j`: collection, field
  loadObjNum  : String → String → ΣHEP IDX F64
  loadObjMask : String → String → ΣHEP IDX I1
  -- Uniform binning
  binIndex    : Axis → ΣHEP F64 IDX
  -- Statistical likelihood primitives (used by `HEP.MLIR.LowerStats`)
  negLogPois  : ΣHEP (F64 × F64) F64
  negLogGauss : ΣHEP F64 F64

private
  binary : String → String → String → String → String → String
  binary r op a b ty = r ++ " = " ++ op ++ " " ++ a ++ ", " ++ b ++ " : " ++ ty

  boolStr : Bool → String
  boolStr true  = "true"
  boolStr false = "false"

  boolConst : Bool → String
  boolConst b = "arith.constant " ++ boolStr b

  const : String → String → String → String
  const r v ty = r ++ " = arith.constant " ++ v ++ " : " ++ ty

  -- Uniform binning on `[lo, hi]` with under/overflow clamped into the edge
  -- bins (and NaN into bin 0). Clamping happens in `f64`, so `fptosi` is
  -- always in range. Multiplying before dividing keeps exact edges exact.
  binLines : (r obs n lo hi : String) → List String
  binLines r obs n lo hi =
      binary (r ++ "_d") "arith.subf" obs lo "f64"
    ∷ binary (r ++ "_s") "arith.mulf" (r ++ "_d") n "f64"
    ∷ binary (r ++ "_w") "arith.subf" hi lo "f64"
    ∷ binary (r ++ "_q") "arith.divf" (r ++ "_s") (r ++ "_w") "f64"
    ∷ const (r ++ "_z") "0.0" "f64"
    ∷ const (r ++ "_one") "1.0" "f64"
    ∷ binary (r ++ "_top") "arith.subf" n (r ++ "_one") "f64"
    ∷ binary (r ++ "_a") "arith.maxnumf" (r ++ "_q") (r ++ "_z") "f64"
    ∷ binary (r ++ "_b") "arith.minnumf" (r ++ "_a") (r ++ "_top") "f64"
    ∷ (r ++ "_i = arith.fptosi " ++ r ++ "_b : f64 to i64")
    ∷ (r ++ " = arith.index_cast " ++ r ++ "_i : i64 to index")
    ∷ []

  binArgs : Axis → String ×ᵖ String ×ᵖ String
  binArgs (mkAxis n lo hi) with toℚ hi ≤ᵇ toℚ lo
  ... | true  = showDec (natD 1) ,ᵖ showDec (natD 0) ,ᵖ showDec (natD 1)
  ... | false = showDec (natD n) ,ᵖ showDec lo ,ᵖ showDec hi

  binConsts : (r : String) → Axis → List String
  binConsts r ax =
    let (n ,ᵖ lo ,ᵖ hi) = binArgs ax
    in const (r ++ "_n") n "f64"
     ∷ const (r ++ "_lo") lo "f64"
     ∷ const (r ++ "_hi") hi "f64"
     ∷ []

  column : String → String
  column name = "%col_" ++ name

  objColumn : String → String → String
  objColumn c f = "%obj_" ++ c ++ "." ++ f

  loadF64 : (r src i : String) → List String
  loadF64 r src i = (r ++ " = memref.load " ++ src ++ "[" ++ i ++ "] : memref<?xf64>") ∷ []

  loadBool : (r src i : String) → List String
  loadBool r src i =
      (r ++ "_b = memref.load " ++ src ++ "[" ++ i ++ "] : memref<?xi8>")
    ∷ const (r ++ "_z") "0" "i8"
    ∷ binary r "arith.cmpi ne," (r ++ "_b") (r ++ "_z") "i8"
    ∷ []

-- Real MLIR dialect printer plugged into `agda-mlir`'s `Codegen.Emit`.
printHEP : PrintGen ΣHEP
printHEP (constF d)    _ (‵ r) =
  (r ++ " = arith.constant " ++ showDec d ++ " : f64") ∷ []
printHEP (constB b)    _ (‵ r) = (r ++ " = " ++ boolConst b) ∷ []
printHEP (constIdx n)  _ (‵ r) =
  (r ++ " = arith.constant " ++ show n ++ " : index") ∷ []
printHEP addF   (‵ a , ‵ b) (‵ r) = binary r "arith.addf" a b "f64" ∷ []
printHEP subF   (‵ a , ‵ b) (‵ r) = binary r "arith.subf" a b "f64" ∷ []
printHEP mulF   (‵ a , ‵ b) (‵ r) = binary r "arith.mulf" a b "f64" ∷ []
printHEP cmpGeF (‵ a , ‵ b) (‵ r) = binary r "arith.cmpf oge," a b "f64" ∷ []
printHEP cmpEqF (‵ a , ‵ b) (‵ r) = binary r "arith.cmpf oeq," a b "f64" ∷ []
printHEP andI   (‵ a , ‵ b) (‵ r) = binary r "arith.andi" a b "i1" ∷ []
printHEP orI    (‵ a , ‵ b) (‵ r) = binary r "arith.ori" a b "i1" ∷ []
printHEP notI   (‵ a) (‵ r) =
  (r ++ "_t = " ++ boolConst true)
  ∷ binary r "arith.xori" a (r ++ "_t") "i1" ∷ []
printHEP selectF (‵ c , ‵ t , ‵ f) (‵ r) =
  (r ++ " = arith.select " ++ c ++ ", " ++ t ++ ", " ++ f ++ " : f64") ∷ []
printHEP selectI (‵ c , ‵ t , ‵ f) (‵ r) =
  (r ++ " = arith.select " ++ c ++ ", " ++ t ++ ", " ++ f ++ " : i1") ∷ []
printHEP (loadNum name)  (‵ i) (‵ r) = loadF64 r (column name) i
printHEP (loadMask name) (‵ i) (‵ r) = loadBool r (column name) i
printHEP loadWeight      (‵ i) (‵ r) = loadF64 r "%weight" i
printHEP (loadObjNum c f)  (‵ j) (‵ r) = loadF64 r (objColumn c f) j
printHEP (loadObjMask c f) (‵ j) (‵ r) = loadBool r (objColumn c f) j
printHEP (binIndex ax) (‵ obs) (‵ r) =
  binConsts r ax ++ˡ binLines r obs (r ++ "_n") (r ++ "_lo") (r ++ "_hi")
printHEP negLogPois (‵ obs , ‵ exp) (‵ r) =
  (r ++ " = func.call @hep_neg_log_pois(" ++ obs ++ ", " ++ exp ++ ") : (f64, f64) -> f64") ∷ []
printHEP negLogGauss (‵ θ) (‵ r) =
  (r ++ " = func.call @hep_neg_log_gauss(" ++ θ ++ ") : (f64) -> f64") ∷ []

private
  _≟ᴰ_ : (x y : Decimal) → Maybe (x ≡ y)
  mkDec a m p ≟ᴰ mkDec b n q with a BoolP.≟ b | m ℕP.≟ n | p ℕP.≟ q
  ... | yes refl | yes refl | yes refl = just refl
  ... | _        | _        | _        = nothing

  _≟ˣ_ : (x y : Axis) → Maybe (x ≡ y)
  mkAxis m a b ≟ˣ mkAxis n c d with m ℕP.≟ n | a ≟ᴰ c | b ≟ᴰ d
  ... | yes refl | just refl | just refl = just refl
  ... | _        | _         | _         = nothing

-- Sound decidable equality on `ΣHEP` for `agda-mlir`'s `Codegen.CSE`.
eqHEP : Dec₂ ΣHEP
eqHEP (constF x) (constF y) with x ≟ᴰ y
... | just refl = yes!
... | nothing   = nothing
eqHEP (constB a) (constB b) with a BoolP.≟ b
... | yes refl = yes!
... | no _     = nothing
eqHEP (constIdx m) (constIdx n) with m ℕP.≟ n
... | yes refl = yes!
... | no _     = nothing
eqHEP addF addF = yes!
eqHEP subF subF = yes!
eqHEP mulF mulF = yes!
eqHEP cmpGeF cmpGeF = yes!
eqHEP cmpEqF cmpEqF = yes!
eqHEP andI andI = yes!
eqHEP orI orI = yes!
eqHEP notI notI = yes!
eqHEP selectF selectF = yes!
eqHEP selectI selectI = yes!
eqHEP loadWeight loadWeight = yes!
eqHEP (loadNum a) (loadNum b) with a StrP.≟ b
... | yes refl = yes!
... | no _     = nothing
eqHEP (loadMask a) (loadMask b) with a StrP.≟ b
... | yes refl = yes!
... | no _     = nothing
eqHEP (loadObjNum c f) (loadObjNum d g) with c StrP.≟ d | f StrP.≟ g
... | yes refl | yes refl = yes!
... | _        | _        = nothing
eqHEP (loadObjMask c f) (loadObjMask d g) with c StrP.≟ d | f StrP.≟ g
... | yes refl | yes refl = yes!
... | _        | _        = nothing
eqHEP (binIndex x) (binIndex y) with x ≟ˣ y
... | just refl = yes!
... | nothing   = nothing
eqHEP negLogPois negLogPois     = yes!
eqHEP negLogGauss negLogGauss   = yes!
eqHEP _ _                       = nothing

{-# OPTIONS --without-K --safe #-}

-- A reference model of the scalar/load/binning primitives in `HEP.MLIR.Sig`.
--
-- Numbers are exact (`ℚ`), tensors are functions of their indices, and columns
-- are arrays looked up by name. `HEP.MLIR.Trial.Model` extends this to loops,
-- conditionals, and flat array cells.
module HEP.MLIR.Model where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; not; if_then_else_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _⊓_) renaming (_+_ to _+ℕ_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; _+_; _*_; _-_; _≤ᵇ_)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
open import Data.Unit.Base using (⊤)
open import Relation.Nullary.Decidable.Core using (does)

open import Linear.Prod using (P)
open import Syntax.Ty using (Scalar; i1; f64; index; Ty; scalar; tensor)
open import HEP.DSL.Types using (toℚ; num; bool; ⟦_⟧ᵀ; Axis; mkAxis; ORow; _∷_; [])
open import HEP.Semantics.Output using (binOf)
open import HEP.Core.Ragged using (range)
open import HEP.MLIR.Sig

-- What the kernel's arguments hold.
record Env : Set where
  field
    numCol   : String → ℕ → ℚ
    boolCol  : String → ℕ → Bool
    wgtCol   : ℕ → ℚ
    -- Collections: where each event's objects start, and one array per field.
    offCol   : String → ℕ → ℕ
    objNum   : String → String → ℕ → ℚ
    objBool  : String → String → ℕ → Bool
    -- The likelihood primitives are not modelled; any functions will do.
    nllPois  : ℚ → ℚ → ℚ
    nllGauss : ℚ → ℚ

Sc : Scalar → Set
Sc f64   = ℚ
Sc i1    = Bool
Sc index = ℕ
Sc _     = ⊤

V : Ty → Set
V (scalar s)   = Sc s
V (tensor S s) = P S → Sc s

open import Codegen.Correct ΣHEP V using (SetsCC)
open import Syntax.Free.Universal ΣHEP SetsCC V using (Gens; ⟦_⟧ₒ)

-- The objects of event `i` in a collection that has at most `top`: the first of
-- those it owns.
objectsOf : Env → String → (top : ℕ) → ℕ → List ℕ
objectsOf env c top i = range lo (Env.offCol env c (suc i) ⊓ (lo +ℕ top))
  where lo = Env.offCol env c i

asVal : ∀ τ → ⟦ ValObj τ ⟧ₒ → ⟦ τ ⟧ᵀ
asVal num  x = x
asVal bool x = x

ofVal : ∀ τ → ⟦ τ ⟧ᵀ → ⟦ ValObj τ ⟧ₒ
ofVal num  x = x
ofVal bool x = x

tupVal : ∀ fs → ⟦ TupObj fs ⟧ₒ → ORow fs
tupVal []             _        = []
tupVal ((_ , τ) ∷ fs) (x , xs) = asVal τ x ∷ tupVal fs xs

nonEmpty : Axis → Bool
nonEmpty (mkAxis zero    _ _) = false
nonEmpty (mkAxis (suc _) _ _) = true

gens : Env → Gens
gens env (constF d)        _           = toℚ d
gens env (constB b)        _           = b
gens env (constIdx n)      _           = n
gens env addF              (a , b)     = a + b
gens env subF              (a , b)     = a - b
gens env mulF              (a , b)     = a * b
gens env cmpGeF            (a , b)     = b ≤ᵇ a
gens env cmpEqF            (a , b)     = does (a ℚP.≟ b)
gens env andI              (a , b)     = a ∧ b
gens env orI               (a , b)     = a ∨ b
gens env notI              a           = not a
gens env selectF           (c , t , f) = if c then t else f
gens env selectI           (c , t , f) = if c then t else f
gens env (loadNum x)       i           = Env.numCol env x i
gens env (loadMask x)      i           = Env.boolCol env x i
gens env loadWeight        i           = Env.wgtCol env i
gens env (loadObjNum c f)  j           = Env.objNum env c f j
gens env (loadObjMask c f) j           = Env.objBool env c f j
gens env (binIndex x)      v           = binOf x v
gens env negLogPois        (o , e)     = Env.nllPois env o e
gens env negLogGauss       θ           = Env.nllGauss env θ

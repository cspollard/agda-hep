{-# OPTIONS --without-K --safe #-}

-- Reference pure-Agda evaluation backend algebra.
--
-- Serves as the executable specification (oracle) that future optimized
-- backends (e.g. MLIR / SIMD) must agree with. Uses exact ℕ arithmetic so
-- tests in `test/Tests.agda` can check results by `refl`.
module HEP.Backend.Eval where

open import Data.Bool.Base using (Bool; true; false; _∧_; not)
open import Data.List.Base using (List; []; _∷_; _++_; concatMap)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; _+_; _*_; _≤ᵇ_; _≡ᵇ_)
open import Data.Product using (_×_; _,_)
open import Data.String.Base using (String) renaming (_++_ to _++ₛ_)
open import Function.Base using (_∘_)

open import HEP.DSL.Types using (Event; weight; pt; nJets; passTrig; isBarrel)
open import HEP.DSL.Analysis using (Expr; Analysis)
open import HEP.DSL.Algebra using (ExprAlg; foldExpr; AnalysisAlg; foldAnalysis)

-- Value produced by evaluating an `Expr`.
data Val : Set where
  vNat  : ℕ → Val
  vBool : Bool → Val

asNat : Val → ℕ
asNat (vNat n)      = n
asNat (vBool true)  = 1
asNat (vBool false) = 0

asBool : Val → Bool
asBool (vBool b) = b
asBool (vNat 0)  = false
asBool (vNat _)  = true

-- Expression evaluation algebra for a single event.
evalExprAlg : Event ℕ → ExprAlg Val
evalExprAlg e = record
  { onLitN   = vNat
  ; onPt     = vNat (pt e)
  ; onNJets  = vNat (nJets e)
  ; onAdd    = λ a b → vNat (asNat a + asNat b)
  ; onMul    = λ a b → vNat (asNat a * asNat b)
  ; onLitB   = vBool
  ; onTrig   = vBool (passTrig e)
  ; onBarrel = vBool (isBarrel e)
  ; onGe     = λ a b → vBool (asNat b ≤ᵇ asNat a)
  ; onEqN    = λ a b → vBool (asNat a ≡ᵇ asNat b)
  ; onAnd    = λ a b → vBool (asBool a ∧ asBool b)
  ; onNot    = λ a → vBool (not (asBool a))
  ; onIte    = λ c t f → ifBool (asBool c) t f
  }
  where
    ifBool : Bool → Val → Val → Val
    ifBool true  t _ = t
    ifBool false _ f = f

evalExpr : Event ℕ → Expr → Val
evalExpr e = foldExpr (evalExprAlg e)

-- A single histogram fill emitted by the reference evaluator.
record FillRecord : Set where
  constructor mkFill
  field
    histPath : String
    varId    : Maybe ℕ
    nBins    : ℕ
    value    : ℕ
    fillWgt  : ℕ

open FillRecord public

-- Execution context carried top-down through the Analysis algebra:
-- (event, current channel path, current weight, active variation scope).
record EvalCtx : Set where
  constructor mkCtx
  field
    ctxEvent  : Event ℕ
    ctxPath   : String
    ctxWeight : ℕ
    ctxVar    : Maybe ℕ

open EvalCtx public

EvalM : Set
EvalM = EvalCtx → List FillRecord

private
  joinPath : String → String → String
  joinPath "" name = name
  joinPath p  name = p ++ₛ "/" ++ₛ name

-- Reference evaluation backend as an `AnalysisAlg EvalM`.
evalAlg : AnalysisAlg EvalM
evalAlg = record
  { onEmpty  = λ _ → []
  ; onPar    = λ a b ctx → a ctx ++ b ctx
  ; onChan   = λ label body ctx →
                 body (record ctx { ctxPath = joinPath (ctxPath ctx) label })
  ; onWhen   = λ cond body ctx →
                 ifThen (asBool (evalExpr (ctxEvent ctx) cond)) (body ctx) []
  ; onBranch = λ cond t f ctx →
                 ifThen (asBool (evalExpr (ctxEvent ctx) cond)) (t ctx) (f ctx)
  ; onSF     = λ _ wExpr body ctx →
                 let sfVal = asNat (evalExpr (ctxEvent ctx) wExpr)
                 in body (record ctx { ctxWeight = ctxWeight ctx * sfVal })
  ; onVar    = λ v body ctx →
                 body (record ctx { ctxVar = just v })
  ; onHist1D = λ name nBins obsExpr ctx →
                 mkFill
                   (joinPath (ctxPath ctx) name)
                   (ctxVar ctx)
                   nBins
                   (asNat (evalExpr (ctxEvent ctx) obsExpr))
                   (ctxWeight ctx)
                 ∷ []
  }
  where
    ifThen : ∀ {A : Set} → Bool → A → A → A
    ifThen true  x _ = x
    ifThen false _ y = y

-- Evaluate an Analysis over a single event.
evalEvent : Analysis → Event ℕ → List FillRecord
evalEvent a e = foldAnalysis evalAlg a (mkCtx e "" (weight e) nothing)

-- Evaluate an Analysis over a stream of events.
evalStream : Analysis → List (Event ℕ) → List FillRecord
evalStream a = concatMap (evalEvent a)

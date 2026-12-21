{-# OPTIONS --without-K --safe #-}

-- Reference pure-Agda evaluation backend algebra.
--
-- The executable specification (oracle) that compiled backends must agree
-- with. Exact `ℚ` arithmetic, so tests can check results by `refl`.
module HEP.Backend.Eval where

open import Data.Bool.Base using (Bool; _∧_; _∨_; not; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; concatMap; applyUpTo; filterᵇ; length)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; suc; _∸_)
open import Data.Rational.Base using (ℚ; _+_; _*_; _-_; _≤ᵇ_)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
open import Relation.Nullary.Decidable.Core using (does)

open import HEP.DSL.Types
open import HEP.DSL.Analysis using (Expr; Analysis)
open import HEP.DSL.Algebra using (ExprAlg; foldExpr; AnalysisAlg; foldAnalysis)

-- Expression evaluation algebra for a single row.
evalExprAlg : ∀ {Γ} → Row Γ → ExprAlg Γ ⟦_⟧ᵀ
evalExprAlg row = record
  { onCol  = lookupRow row
  ; onLit  = toℚ
  ; onLitB = λ b → b
  ; onAdd  = _+_
  ; onMul  = _*_
  ; onGe   = λ a b → b ≤ᵇ a
  ; onEqN  = λ a b → does (a ℚP.≟ b)
  ; onAnd  = _∧_
  ; onOr   = _∨_
  ; onNot  = not
  ; onIte  = λ c t f → if c then t else f
  }

evalExpr : ∀ {Γ τ} → Row Γ → Expr Γ τ → ⟦ τ ⟧ᵀ
evalExpr row = foldExpr (evalExprAlg row)

-- Reference binning. The compiled kernels mirror it (`HEP.MLIR.Sig`), but
-- work in `f64`, so values very close to an edge may differ:
-- the number of interior edges at or below `x`.
binOf : Axis → ℚ → ℕ
binOf (mkAxis n lo hi) x =
  if toℚ hi ≤ᵇ toℚ lo
  then 0
  else length (filterᵇ edgeBelow (applyUpTo suc (n ∸ 1)))
  where
    edgeBelow : ℕ → Bool
    edgeBelow k = fromℕℚ k * (toℚ hi - toℚ lo) ≤ᵇ (x - toℚ lo) * fromℕℚ n

-- A single histogram fill emitted by the reference evaluator.
record FillRecord : Set where
  constructor mkFill
  field
    histPath : String
    varId    : Maybe ℕ
    fillAxis : Axis
    value    : ℚ
    fillWgt  : ℚ

open FillRecord public

-- Execution context carried top-down through the Analysis algebra.
record EvalCtx (Γ : Schema) : Set where
  constructor mkCtx
  field
    ctxRow    : Row Γ
    ctxPath   : String
    ctxWeight : ℚ
    ctxVar    : Maybe ℕ

open EvalCtx public

EvalM : Schema → Set
EvalM Γ = EvalCtx Γ → List FillRecord

-- Reference evaluation backend.
evalAlg : ∀ {Γ} → AnalysisAlg Γ (EvalM Γ)
evalAlg = record
  { onEmpty  = λ _ → []
  ; onPar    = λ a b ctx → a ctx ++ b ctx
  ; onChan   = λ label body ctx →
                 body (record ctx { ctxPath = joinPath (ctxPath ctx) label })
  ; onWhen   = λ cond body ctx →
                 if evalExpr (ctxRow ctx) cond then body ctx else []
  ; onBranch = λ cond t f ctx →
                 if evalExpr (ctxRow ctx) cond then t ctx else f ctx
  ; onSF     = λ _ wExpr body ctx →
                 body (record ctx { ctxWeight = ctxWeight ctx * evalExpr (ctxRow ctx) wExpr })
  ; onVar    = λ v body ctx →
                 body (record ctx { ctxVar = just v })
  ; onHist1D = λ name x obs ctx →
                 mkFill
                   (joinPath (ctxPath ctx) name)
                   (ctxVar ctx)
                   x
                   (evalExpr (ctxRow ctx) obs)
                   (ctxWeight ctx)
                 ∷ []
  }

-- Evaluate an Analysis over a single event.
evalEvent : ∀ {Γ} → Analysis Γ → Event Γ → List FillRecord
evalEvent a e = foldAnalysis evalAlg a (mkCtx (row e) "" (weight e) nothing)

-- Evaluate an Analysis over a stream of events.
evalStream : ∀ {Γ} → Analysis Γ → List (Event Γ) → List FillRecord
evalStream a = concatMap (evalEvent a)

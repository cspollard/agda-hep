{-# OPTIONS --without-K --safe #-}

-- Reference pure-Agda evaluation backend algebra.
--
-- The executable specification (oracle) that compiled backends must agree
-- with. Exact `ℚ` arithmetic, so tests can check results by `refl`.
module HEP.Backend.Eval where

open import Data.Bool.Base using (Bool; false; _∧_; _∨_; not; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; concatMap; applyUpTo; filterᵇ; length)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; suc; _∸_; _≡ᵇ_)
open import Data.Rational.Base using (ℚ; _+_; _*_; _-_; _≤ᵇ_)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
open import Relation.Nullary.Decidable.Core using (does)

open import HEP.DSL.Types
open import HEP.DSL.Analysis using (Expr; Analysis)
open import HEP.DSL.Algebra using (ExprAlg; foldExpr; AnalysisAlg; foldAnalysis)
open import HEP.DSL.Variations using (Universe; universes; variations)

-- Is `v` the active variation?
active : Universe → ℕ → Bool
active nothing  _ = false
active (just u) v = u ≡ᵇ v

-- Expression evaluation algebra for a single row under one variation.
evalExprAlg : ∀ {Γ} → Universe → Row Γ → ExprAlg Γ ⟦_⟧ᵀ
evalExprAlg u row = record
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
  ; onVaried = λ v nom shifted → if active u v then shifted else nom
  }

evalExpr : ∀ {Γ τ} → Universe → Row Γ → Expr Γ τ → ⟦ τ ⟧ᵀ
evalExpr u row = foldExpr (evalExprAlg u row)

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
    ctxVar    : Universe

open EvalCtx public

-- Evaluate an expression on the context's row, under its variation.
evalIn : ∀ {Γ τ} → EvalCtx Γ → Expr Γ τ → ⟦ τ ⟧ᵀ
evalIn ctx = evalExpr (ctxVar ctx) (ctxRow ctx)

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
                 if evalIn ctx cond then body ctx else []
  ; onBranch = λ cond t f ctx →
                 if evalIn ctx cond then t ctx else f ctx
  ; onSF     = λ _ wExpr body ctx →
                 body (record ctx { ctxWeight = ctxWeight ctx * evalIn ctx wExpr })
  ; onHist1D = λ name x obs ctx →
                 mkFill
                   (joinPath (ctxPath ctx) name)
                   (ctxVar ctx)
                   x
                   (evalIn ctx obs)
                   (ctxWeight ctx)
                 ∷ []
  }

-- Evaluate over a single event, once per universe in `universes vs`. Every
-- histogram is filled in every universe, tagged with it: a cut or weight that
-- depends on a variation moves events in that variation's copy.
evalUnder : ∀ {Γ} → List ℕ → Analysis Γ → Event Γ → List FillRecord
evalUnder vs a e =
  concatMap (λ u → foldAnalysis evalAlg a (mkCtx (row e) "" (weight e) u))
            (universes vs)

-- Evaluate over a single event, under the variations the analysis mentions.
evalEvent : ∀ {Γ} → Analysis Γ → Event Γ → List FillRecord
evalEvent a = evalUnder (variations a) a

-- Evaluate over a stream of events.
evalStreamUnder : ∀ {Γ} → List ℕ → Analysis Γ → List (Event Γ) → List FillRecord
evalStreamUnder vs a = concatMap (evalUnder vs a)

evalStream : ∀ {Γ} → Analysis Γ → List (Event Γ) → List FillRecord
evalStream a = evalStreamUnder (variations a) a

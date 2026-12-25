{-# OPTIONS --without-K --safe #-}

-- Reference pure-Agda evaluation backend algebra.
--
-- A direct evaluator: the fills of an event, computed by one fold over the
-- syntax. It is not the specification. That is
-- `HEP.Semantics.Specification`, and `HEP.Semantics.Meaning.Eval` proves that
-- this gives the fills it says. Exact `ℚ` arithmetic, so tests can check results
-- by `refl`.
module HEP.Backend.Eval where

open import Data.Bool.Base using (Bool; false; _∧_; _∨_; not; if_then_else_)
open import Data.List.Base
  using (List; []; _∷_; [_]; _++_; concatMap; foldl)
open import Data.Product.Base using (_×_; _,_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; suc; _∸_; _≡ᵇ_)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _*_; _-_; _≤ᵇ_)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
open import Relation.Nullary.Decidable.Core using (does)

open import HEP.DSL.Types
open import HEP.DSL.Analysis using (Expr; Exprs; Analysis)
open import HEP.DSL.Arrow using (_⇒_; readArr)
open import HEP.Core.Algebra using (algebra; cata)
open import HEP.DSL.Algebra using (ExprAlg; foldExpr; foldExprs; AnalysisAlg; foldAnalysis)
open import HEP.DSL.Param using (Param)
open import HEP.DSL.Variations using (Universe; universes; variations)

open import HEP.Semantics.Generators using (gen)
open import HEP.Semantics.Weighted using (W)
open import HEP.Semantics.Output using (records; fills)
open import HEP.Semantics.Expr public
open import HEP.Semantics.Output public
  using (module FillRecord; FillRecord; mkFill; histPath; varId; fillAxis; value; fillWgt; binOf)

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
-- The context of a row that a generator gives: its channels and its weight.
rowCtx : ∀ {Γ Δ} → EvalCtx Γ → W × Row Δ → EvalCtx Δ
rowCtx ctx ((p , w) , r) =
  mkCtx r (foldl joinPath (ctxPath ctx) p) (ctxWeight ctx * w) (ctxVar ctx)

evalAlg : AnalysisAlg EvalM
evalAlg = record
  { onEmpty = λ _ → []
  ; onPar   = λ a b ctx → a ctx ++ b ctx
  ; onLeaf  = λ l ctx →
                concatMap (fills (ctxVar ctx))
                  (records (ctxVar ctx) l ([ ctxPath ctx ] , ctxWeight ctx) (ctxRow ctx))
  -- The body, added up over the rows the generator gives.
  ; onAct   = λ g _ body ctx →
                concatMap (λ y → body (rowCtx ctx y)) (gen (ctxVar ctx) g (ctxRow ctx))
  }

-- Evaluate over a single event, once per universe in `universes vs`. Every
-- histogram is filled in every universe, tagged with it: a cut or weight that
-- depends on a variation moves events in that variation's copy.
evalUnder : ∀ {Γ} → List Param → Analysis Γ → Event Γ → List FillRecord
evalUnder vs a e =
  concatMap (λ u → foldAnalysis evalAlg a (mkCtx (row e) "" (weight e) u))
            (universes vs)

-- Evaluate over a single event, under the variations the analysis mentions.
evalEvent : ∀ {Γ} → Analysis Γ → Event Γ → List FillRecord
evalEvent a = evalUnder (variations a) a

-- Evaluate over a stream of events.
evalStreamUnder : ∀ {Γ} → List Param → Analysis Γ → List (Event Γ) → List FillRecord
evalStreamUnder vs a = concatMap (evalUnder vs a)

evalStream : ∀ {Γ} → Analysis Γ → List (Event Γ) → List FillRecord
evalStream a = evalStreamUnder (variations a) a

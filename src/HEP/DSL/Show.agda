{-# OPTIONS --without-K --safe #-}

-- Pretty printer for expressions and analyses (for humans; no backend
-- consumes this text).
module HEP.DSL.Show where

open import Data.Bool.Base using (if_then_else_)
open import Data.Nat.Show using (show)
open import Data.String.Base using (String; _++_)
import Data.String.Properties as StrP
open import Relation.Nullary.Decidable.Core using (does)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Algebra
open import HEP.DSL.Arrow using (showArr)
open import HEP.DSL.Expr public using (showExprAlg; showExpr)

-- Each node renders itself at a given indentation.
showAlg : AnalysisAlg (λ _ → String → String)
showAlg = record
  { onEmpty  = λ _ → ""
  ; onPar    = λ a b i → a i ++ b i
  ; onChan   = λ s a i → block i ("channel " ++ s) (a (deeper i))
  ; onGuard  = λ c a i → block i ("where " ++ showExpr c) (a (deeper i))
  ; onTally  = λ n c i → i ++ "count " ++ showExpr c ++ named n (showExpr c) ++ "\n"
  ; onSF     = λ k w a i → block i ("sf " ++ show k ++ " " ++ showExpr w) (a (deeper i))
  ; onHist1D = λ s x e i →
                 i ++ "hist " ++ s ++ " [" ++ show (nBins x) ++ ", "
                   ++ showDec (axLo x) ++ ", " ++ showDec (axHi x) ++ "] "
                   ++ showExpr e ++ "\n"
  ; onEach   = λ c es a i →
                 block i ("each " ++ refName c ++ bound es) (a (deeper i))
  ; onLet    = λ es a i → block i ("let " ++ foldExprs showExprAlg es) (a (deeper i))
  ; onArr    = λ f a i → block i ("along " ++ showArr f) (a (deeper i))
  }
  where
    -- The row's name, if it is not the printed cut.
    named : String → String → String
    named n c = if does (n StrP.≟ c) then "" else " as " ++ n

    bound : ∀ {Γ vs} → Exprs Γ vs → String
    bound done = ""
    bound es@(_ ≔ _ ⨾ _) = " with " ++ foldExprs showExprAlg es

    deeper : String → String
    deeper i = i ++ "  "
    block : String → String → String → String
    block i header body = i ++ header ++ "\n" ++ body

showAnalysis : ∀ {Γ} → Analysis Γ → String
showAnalysis a = foldAnalysis showAlg a ""

{-# OPTIONS --without-K --safe #-}

-- Pretty printer for expressions and analyses (for humans; no backend
-- consumes this text).
module HEP.DSL.Show where

open import Data.String.Base using (String; _++_)

open import HEP.DSL.Analysis
open import HEP.DSL.Algebra using (AnalysisAlg; foldAnalysis)
open import HEP.DSL.Generators using (headerᵍ; showˡ)
open import HEP.DSL.Expr public using (showExprAlg; showExpr)

-- Each node renders itself at a given indentation.
showAlg : AnalysisAlg (λ _ → String → String)
showAlg = record
  { onEmpty = λ _ → ""
  ; onPar   = λ a b i → a i ++ b i
  ; onLeaf  = λ l i → showˡ i l
  ; onAct   = λ g _ a i → i ++ headerᵍ g ++ "\n" ++ a (i ++ "  ")
  }

showAnalysis : ∀ {Γ} → Analysis Γ → String
showAnalysis a = foldAnalysis showAlg a ""

{-# OPTIONS --without-K --safe #-}

-- Pretty printer for expressions and analyses (for humans; no backend
-- consumes this text).
module HEP.DSL.Show where

open import Data.Bool.Base using (true; false)
open import Data.Nat.Show using (show)
open import Data.String.Base using (String; _++_)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Algebra

showExprAlg : ExprAlg (λ _ _ → String) (λ _ _ → String)
showExprAlg = record
  { onCol  = refName
  ; onLit  = showDec
  ; onLitB = λ { true → "true" ; false → "false" }
  ; onAdd  = λ a b → "(" ++ a ++ " + " ++ b ++ ")"
  ; onMul  = λ a b → "(" ++ a ++ " * " ++ b ++ ")"
  ; onGe   = λ a b → "(" ++ a ++ " >= " ++ b ++ ")"
  ; onEqN  = λ a b → "(" ++ a ++ " == " ++ b ++ ")"
  ; onAnd  = λ a b → "(" ++ a ++ " && " ++ b ++ ")"
  ; onOr   = λ a b → "(" ++ a ++ " || " ++ b ++ ")"
  ; onNot  = λ a → "!" ++ a
  ; onIte  = λ c t f → "(" ++ c ++ " ? " ++ t ++ " : " ++ f ++ ")"
  ; onVaried = λ v a b → "vary[" ++ show v ++ "](" ++ a ++ " -> " ++ b ++ ")"
  ; onFold = λ c items start step result →
               "fold(" ++ refName c ++ "; " ++ items ++ "; " ++ start ++ "; " ++ step
                 ++ "; " ++ result ++ ")"
  ; onDone = ""
  ; onBind = λ n a rest → n ++ " = " ++ a ++ ", " ++ rest
  }

showExpr : ∀ {Γ τ} → Expr Γ τ → String
showExpr = foldExpr showExprAlg

-- Each node renders itself at a given indentation.
showAlg : AnalysisAlg (λ _ → String → String)
showAlg = record
  { onEmpty  = λ _ → ""
  ; onPar    = λ a b i → a i ++ b i
  ; onChan   = λ s a i → block i ("channel " ++ s) (a (deeper i))
  ; onGuard  = λ c a i → block i ("where " ++ showExpr c) (a (deeper i))
  ; onTally  = λ c i → i ++ "count " ++ showExpr c ++ "\n"
  ; onSF     = λ k w a i → block i ("sf " ++ show k ++ " " ++ showExpr w) (a (deeper i))
  ; onHist1D = λ s x e i →
                 i ++ "hist " ++ s ++ " [" ++ show (nBins x) ++ ", "
                   ++ showDec (axLo x) ++ ", " ++ showDec (axHi x) ++ "] "
                   ++ showExpr e ++ "\n"
  ; onEach   = λ c es a i →
                 block i ("each " ++ refName c ++ bound es) (a (deeper i))
  ; onLet    = λ es a i → block i ("let " ++ foldExprs showExprAlg es) (a (deeper i))
  }
  where
    bound : ∀ {Γ vs} → Exprs Γ vs → String
    bound done = ""
    bound es@(_ ≔ _ ⨾ _) = " with " ++ foldExprs showExprAlg es

    deeper : String → String
    deeper i = i ++ "  "
    block : String → String → String → String
    block i header body = i ++ header ++ "\n" ++ body

showAnalysis : ∀ {Γ} → Analysis Γ → String
showAnalysis a = foldAnalysis showAlg a ""

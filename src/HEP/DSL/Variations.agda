{-# OPTIONS --without-K --safe #-}

-- Which systematic variations an analysis depends on: the shifts it names. They
-- fix the points it is run at by default: nominal, then each shift alone.
module HEP.DSL.Variations where

open import Data.List.Base using (List; []; _∷_; map)

open import HEP.DSL.Types using (Schema)
open import HEP.DSL.Analysis
open import HEP.DSL.Algebra using (AnalysisAlg; foldAnalysis)
open import HEP.DSL.Generators using (varsˡ; varsᵍ)
open import HEP.DSL.Point using (Point; Shift; nominal; atShift; unionˢ)
open import HEP.DSL.Uses public using (exprVarsAlg; exprVars; exprsVars)

-- The points of a run: nominal, and then the others.
universes : List Point → List Point
universes πs = nominal ∷ πs

variationsAlg : AnalysisAlg (λ _ → List Shift)
variationsAlg = record
  { onEmpty = []
  ; onPar   = unionˢ
  ; onLeaf  = λ l → unionˢ (varsˡ l) []
  ; onAct   = λ g _ vs → unionˢ (varsᵍ g) vs
  }

variations : ∀ {Γ} → Analysis Γ → List Shift
variations = foldAnalysis variationsAlg

-- The default points other than nominal: each shift alone.
defaultPoints : ∀ {Γ} → Analysis Γ → List Point
defaultPoints a = map atShift (variations a)

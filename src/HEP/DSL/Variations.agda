{-# OPTIONS --without-K --safe #-}

-- Which systematic variations an analysis depends on: the parameters it names.
-- This fixes the set of "universes" it is run in: nominal, then one for each
-- parameter, shifted alone.
module HEP.DSL.Variations where

open import Data.List.Base using (List; []; _∷_; map)
open import Data.Maybe.Base using (Maybe; just; nothing)

open import HEP.DSL.Types using (Schema)
open import HEP.DSL.Analysis
open import HEP.DSL.Algebra using (AnalysisAlg; foldAnalysis)
open import HEP.DSL.Generators using (varsˡ; varsᵍ)
open import HEP.DSL.Param using (Param; unionᵖ)
open import HEP.DSL.Uses public using (exprVarsAlg; exprVars; exprsVars)

-- The parameter an evaluation shifts; `nothing` is nominal.
Universe : Set
Universe = Maybe Param

universes : List Param → List Universe
universes vs = nothing ∷ map just vs

variationsAlg : AnalysisAlg (λ _ → List Param)
variationsAlg = record
  { onEmpty = []
  ; onPar   = unionᵖ
  ; onLeaf  = λ l → unionᵖ (varsˡ l) []
  ; onAct   = λ g _ vs → unionᵖ (varsᵍ g) vs
  }

variations : ∀ {Γ} → Analysis Γ → List Param
variations = foldAnalysis variationsAlg

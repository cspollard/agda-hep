{-# OPTIONS --without-K --safe #-}

-- Which systematic variations an analysis depends on. This fixes the set of
-- "universes" it is run in: nominal, then one per variation.
module HEP.DSL.Variations where

open import Data.List.Base using (List; []; _∷_; map; foldr)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; _≡ᵇ_)

open import HEP.DSL.Types using (Schema)
open import HEP.DSL.Analysis
open import HEP.DSL.Algebra using (AnalysisAlg; foldAnalysis)
open import HEP.DSL.Generators using (varsˡ; varsᵍ)
open import HEP.DSL.Uses public using (unionℕ; exprVarsAlg; exprVars; exprsVars)

-- The variation an evaluation runs under; `nothing` is nominal.
Universe : Set
Universe = Maybe ℕ

universes : List ℕ → List Universe
universes vs = nothing ∷ map just vs

variationsAlg : AnalysisAlg (λ _ → List ℕ)
variationsAlg = record
  { onEmpty = []
  ; onPar   = unionℕ
  ; onLeaf  = λ l → unionℕ (varsˡ l) []
  ; onAct   = λ g _ vs → unionℕ (varsᵍ g) vs
  }

variations : ∀ {Γ} → Analysis Γ → List ℕ
variations = foldAnalysis variationsAlg

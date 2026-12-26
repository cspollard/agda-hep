{-# OPTIONS --without-K --safe #-}

-- Declarations (`HEP.DSL.Blocks`) against the analysis they are for: the one
-- meant if there is none, and what may be wrong with one.
module HEP.Backend.Declared where

open import Data.Bool.Base using (Bool; true; false; _∧_; not)
open import Data.Bool.ListAction using (any)
open import Data.List.Base using (List; []; _∷_; [_]; _++_; map; concatMap; filterᵇ)
open import Data.Nat.Base using (_≡ᵇ_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.String.Base using (String)
open import Relation.Nullary.Decidable.Core using (does)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Blocks
open import HEP.DSL.Dependence using (sameHist)
open import HEP.DSL.Generators
open import HEP.DSL.Output using (tallyᵒ)
open import HEP.DSL.Variations using (universes)
open import HEP.Backend.Plan using (planOf; planHists; planVars)
open import HEP.Semantics.Written using (size)

open FreeAnalyses using (leaf; act)

-- Every bin of every histogram, at every point that is run by default, alone:
-- what histograms keep without a declaration.
standard : ∀ {Γ inputs} → Analysis Γ → Declaration Family inputs
standard a =
  [ independent (concatMap (λ u → map (λ (h , x) → bins u h x) (planHists p))
                           (universes (planVars p))) ]
  where p = planOf a

-- The paths under which an analysis keeps values, with their fields. A cutflow
-- row is not among them.
keptNames : ∀ {Γ} → String → Analysis Γ → List (String × Fields)
keptNames q empty     = []
keptNames q (a ∥ b)   = keptNames q a ++ keptNames q b
keptNames q (leaf (observeᵍ _ tallyᵒ _))  = []
keptNames q (leaf (observeᵍ {zs} n _ _)) = [ joinPath q n , zs ]
keptNames q (act g a) = keptNames (belowᵍ q g) a

data DeclarationProblem : Set where
  notKept : (path : String) → DeclarationProblem  -- no values with these fields
  noCells : (path : String) → DeclarationProblem  -- an axis has no bins

declarationProblems : ∀ {Γ F inputs} → Analysis Γ → Declaration F inputs → List DeclarationProblem
declarationProblems a D =
  map (λ q → notKept (name q)) (filterᵇ (λ q → not (any (names q) (keptNames "" a))) qs)
    ++ map (λ q → noCells (name q)) (filterᵇ (λ q → size (cells q) ≡ᵇ 0) qs)
  where
    qs = concatMap members D

    names : ∀ {inputs} → Integrals inputs → String × Fields → Bool
    names q (h , zs) = sameHist h (name q) ∧ does (zs ≟ᶠˢ ys q)

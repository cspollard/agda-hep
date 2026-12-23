{-# OPTIONS --without-K --safe #-}

-- `Analysis` into the core. Channel paths become part of the histogram site,
-- and the cutflow is nothing but extra emissions: one beside every cut, to the
-- row that cut has in `cutSites`. `HEP.Semantics.Core` proves that this agrees
-- with the reference evaluator and the reference cutflow.
module HEP.Core.Elaborate where

open import Data.List.Base using (length)
open import Data.Nat.Base using (ℕ; suc; _+_)
open import Data.Product.Base using (_,_)
open import Data.String.Base using (String)

open import HEP.DSL.Types using (Schema; joinPath)
open import HEP.DSL.Analysis
open import HEP.Backend.Cutflow using (cutSites)
open import HEP.Core.Program
open import HEP.Core.Rename using (renameᵖ)
open import HEP.DSL.Arrow using (valuesOf; columnsOf)

-- `elaborateAt p n a`: `a` at channel path `p`, with its cuts in rows `n`, …
elaborateAt : ∀ {Γ} → String → ℕ → Analysis Γ → Program Γ
elaborateAt p n empty         = skip
elaborateAt p n (a ∥ b)       =
  elaborateAt p n a & elaborateAt p (n + length (cutSites p a)) b
elaborateAt p n (channel s a) = elaborateAt (joinPath p s) n a
elaborateAt p n (guard c a)   = onlyIf c (elaborateAt p n a)
elaborateAt p n (tally _ c)   = put counts n c
elaborateAt p n (withSF k w a) = scale w (elaborateAt p n a)
elaborateAt p n (hist1D h x e) = put moments (joinPath p h , x) e
elaborateAt p n (each c es a)  = forObjects c es (elaborateAt p n a)
elaborateAt p n (bind es a)    = define es (elaborateAt p n a)
-- The core has no arrows: bind the arrow's scalar columns and rename.
elaborateAt p n (along f a)    =
  define (valuesOf f) (renameᵖ (columnsOf f) (elaborateAt p n a))

elaborate : ∀ {Γ} → Analysis Γ → Program Γ
elaborate = elaborateAt "" 0

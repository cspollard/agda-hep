{-# OPTIONS --without-K --safe #-}

-- `Analysis` into the core. Channel paths become part of the histogram site,
-- and the cutflow is nothing but extra emissions: one beside every cut, to the
-- row that cut has in `cutSites`. `HEP.Semantics.Core` proves that this agrees
-- with the evaluator and the cutflow evaluator.
module HEP.Core.Elaborate where

open import Data.List.Base using (length)
open import Data.Nat.Base using (ℕ; suc; _+_)
open import Data.Product.Base using (_,_)
open import Data.String.Base using (String)

open import HEP.DSL.Types using (Schema; joinPath)
open import HEP.DSL.Analysis
open import HEP.DSL.Sites using (cutSites)
open import HEP.Core.Program
open import HEP.Core.Rename using (renameᵖ)
open import HEP.DSL.Arrow using (valuesOf; columnsOf)
open import HEP.DSL.Generators

open FreeAnalyses using (leaf; act)

-- A generator, around the program of what comes after it.
elaborateᵍ : ∀ {Γ Δ} → Gen Γ Δ → Program Δ → Program Γ
elaborateᵍ (withinᵍ _)  k = k
elaborateᵍ (keepᵍ c)    k = onlyIf c k
elaborateᵍ (weighᵍ _ w) k = scale w k
-- The core has no arrows: bind the arrow's scalar columns and rename.
elaborateᵍ (arrᵍ f)     k = define (valuesOf f) (renameᵖ (columnsOf f) k)
elaborateᵍ (eachᵍ c es) k = forObjects c es k
elaborateᵍ (bindᵍ es)   k = define es k

-- A leaf at channel path `p`, its rows from number `n`. The core has only the
-- accumulations of histograms and cutflow rows, so a value for a written output
-- is not lowered: `check` refuses it (`HEP.Backend.Check`), and
-- `HEP.Semantics.Meaning.Core.core-meaning` says that nothing is emitted for it.
elaborateˡ : ∀ {Γ} → String → ℕ → Leaf Γ → Program Γ
elaborateˡ p n (histᵍ h x e) = put moments (joinPath p h , x) e
elaborateˡ p n (tallyᵍ _ c)  = put counts n c
elaborateˡ p n (foldᵍ _ _ _) = skip

-- `elaborateAt p n a`: `a` at channel path `p`, with its cuts in rows `n`, …
elaborateAt : ∀ {Γ} → String → ℕ → Analysis Γ → Program Γ
elaborateAt p n empty     = skip
elaborateAt p n (a ∥ b)   =
  elaborateAt p n a & elaborateAt p (n + length (cutSites p a)) b
elaborateAt p n (leaf l)  = elaborateˡ p n l
elaborateAt p n (act g a) = elaborateᵍ g (elaborateAt (belowᵍ p g) n a)

elaborate : ∀ {Γ} → Analysis Γ → Program Γ
elaborate = elaborateAt "" 0

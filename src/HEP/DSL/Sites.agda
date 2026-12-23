{-# OPTIONS --without-K --safe #-}

-- The rows of a cutflow, read off the syntax.
module HEP.DSL.Sites where

open import Data.List.Base using (List; []; _++_; map; foldl)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties
  using (++-commutativeMonoid)
open import Data.Product.Base using (_×_; _,_)
open import Data.Product.Properties using (≡-dec)
open import Data.String.Base using (String)
import Data.String.Properties as StrP
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; cong₂)

open import HEP.DSL.Types using (Schema; joinPath)
open import HEP.DSL.Analysis
open import HEP.DSL.Generators
  using (belowᵍ; rowNamesˡ; renameˡ-rows; renameᵍ; underᵍ; renameᵍ-path)
open import HEP.DSL.Rename
import HEP.DSL.PathFold

open FreeAnalyses using (_≈ᵗ_; leaf; act)

-- A cutflow row is identified by its channel path and name.
_≟ᵏ_ : DecidableEquality (String × String)
_≟ᵏ_ = ≡-dec StrP._≟_ StrP._≟_

private
  module Rows = HEP.DSL.PathFold (++-commutativeMonoid {A = String × String})
                                 (λ p l → map (p ,_) (rowNamesˡ l))

-- The cuts of `a`, placed at channel path `p`, as (path, name), in the
-- order of its cutflow (`HEP.Semantics.Dependence.cutflow-sites`). Kernels use
-- the position in this list as the cut's row.
cutSites : ∀ {Γ} → String → Analysis Γ → List (String × String)
cutSites p a = Rows.fold a p

-- The laws of analyses keep the rows, up to order.
cutSites-≈ᵗ : ∀ {Γ} {a b : Analysis Γ} → a ≈ᵗ b → ∀ p → cutSites p a ↭ cutSites p b
cutSites-≈ᵗ = Rows.fold-≈ᵗ

private variable
  Γ Δ : Schema

-- A renaming keeps the names of the rows.
cutSites-rename : (ρ : Ren Γ Δ) (a : Analysis Δ) → ∀ p
                → cutSites p (renameᵃ ρ a) ≡ cutSites p a
cutSites-rename ρ empty     p = refl
cutSites-rename ρ (a ∥ b)   p =
  cong₂ _++_ (cutSites-rename ρ a p) (cutSites-rename ρ b p)
cutSites-rename ρ (leaf l)  p = cong (map (p ,_)) (renameˡ-rows ρ l)
cutSites-rename ρ (act g a) p =
  trans (cong (λ q → cutSites (foldl joinPath p q) (renameᵃ (underᵍ (renameᵍ ρ g)) a))
              (renameᵍ-path ρ g))
        (cutSites-rename (underᵍ (renameᵍ ρ g)) a (belowᵍ p g))

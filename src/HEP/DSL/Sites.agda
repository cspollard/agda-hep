{-# OPTIONS --without-K --safe #-}

-- The rows of a cutflow, read off the syntax.
module HEP.DSL.Sites where

open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Product.Properties using (≡-dec)
open import Data.String.Base using (String)
import Data.String.Properties as StrP
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong₂)

open import HEP.DSL.Types using (Schema; joinPath)
open import HEP.DSL.Analysis
open import HEP.DSL.Rename

-- A cutflow row is identified by its channel path and name.
_≟ᵏ_ : DecidableEquality (String × String)
_≟ᵏ_ = ≡-dec StrP._≟_ StrP._≟_

-- The cuts of `a`, placed at channel path `p`, as (path, name), in the
-- order of its cutflow (`HEP.Semantics.Dependence.cutflow-sites`). Kernels use
-- the position in this list as the cut's row.
cutSites : ∀ {Γ} → String → Analysis Γ → List (String × String)
cutSites p empty          = []
cutSites p (a ∥ b)        = cutSites p a ++ cutSites p b
cutSites p (channel s a)  = cutSites (joinPath p s) a
cutSites p (guard c a)    = cutSites p a
cutSites p (tally n c)    = (p , n) ∷ []
cutSites p (withSF k w a) = cutSites p a
cutSites p (hist1D n x e) = []
cutSites p (each c es a)  = cutSites p a
cutSites p (bind es a)    = cutSites p a
cutSites p (along f a)    = cutSites p a

private variable
  Γ Δ : Schema

-- A renaming keeps the names of the rows.
cutSites-rename : (ρ : Ren Γ Δ) (a : Analysis Δ) → ∀ p
                → cutSites p (renameᵃ ρ a) ≡ cutSites p a
cutSites-rename ρ empty          p = refl
cutSites-rename ρ (a ∥ b)        p =
  cong₂ _++_ (cutSites-rename ρ a p) (cutSites-rename ρ b p)
cutSites-rename ρ (channel s a)  p = cutSites-rename ρ a (joinPath p s)
cutSites-rename ρ (guard c a)    p = cutSites-rename ρ a p
cutSites-rename ρ (tally n c)    p = refl
cutSites-rename ρ (withSF k w a) p = cutSites-rename ρ a p
cutSites-rename ρ (hist1D n x e) p = refl
cutSites-rename ρ (each {fs} {vs} c es a) p =
  cutSites-rename (innerʳ fs (underʳ vs ρ)) a p
cutSites-rename ρ (bind {vs} es a) p = cutSites-rename (underʳ vs ρ) a p
cutSites-rename ρ (along f a)    p = refl

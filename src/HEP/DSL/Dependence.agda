{-# OPTIONS --without-K --safe #-}

-- What a systematic variation can change, read off the syntax.
--
-- A variation that no expression of an analysis depends on leaves every
-- well-behaved fold over it unchanged, and one that no cut or scale factor
-- depends on leaves unchanged every fold that ignores observables
-- (`HEP.Semantics.Dependence`). Backends need not compute such copies again.
--
-- An analysis does not depend on a variation that `variations` does not list
-- (`mentions-unlisted`), so the universes left out need not be run.
--
-- A variation `v` reaches the histogram at path `h` if the part of the analysis
-- that fills `h` (`slice`) depends on `v`.
module HEP.DSL.Dependence where

open import Data.Bool.Base using (Bool; false; _∨_; if_then_else_)
open import Data.Bool.ListAction using (any)
open import Data.Bool.Properties using (∨-commutativeMonoid)
open import Data.List.Base using (List; []; _∷_; map; fromMaybe)
open import Data.List.Membership.Propositional using (_∉_)
open import Data.Nat.Base using (ℕ; _≡ᵇ_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.String.Base using (String)
import Data.String.Properties as StrP
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong₂)
open import Relation.Nullary.Decidable.Core using (does)

open import HEP.DSL.Types using (Schema; joinPath)
open import HEP.DSL.Analysis
open import HEP.DSL.Generators
  using ( Leaf; belowᵍ; usesᵍ; histNameˡ; selectsˡ; observesˡ; varsˡ; varsᵍ
        ; usesᵍ-unlisted; selectsˡ-unlisted; observesˡ-unlisted)
open import HEP.DSL.Uses public using (uses; usesAll)
open import HEP.DSL.Uses using (unionℕ-∈ˡ; unionℕ-∈ʳ)
open import HEP.DSL.Variations using (variations)
import HEP.DSL.PathFold

open FreeAnalyses using (_≈ᵗ_; leaf; act)

sameHist : String → String → Bool
sameHist p h = does (p StrP.≟ h)

-- The histograms a leaf fills, placed at channel path `p`.
pathsˡ : ∀ {Γ} → String → Leaf Γ → List String
pathsˡ p l = map (joinPath p) (fromMaybe (histNameˡ l))

private
  module Filling (h : String) =
    HEP.DSL.PathFold ∨-commutativeMonoid (λ p l → any (λ q → sameHist q h) (pathsˡ p l))

-- Does `a`, placed at channel path `p`, fill the histogram `h` anywhere?
fills : ∀ {Γ} → String → String → Analysis Γ → Bool
fills h p a = Filling.fold h a p

fills-≈ᵗ : ∀ {Γ} {a b : Analysis Γ} → a ≈ᵗ b → ∀ h p → fills h p a ≡ fills h p b
fills-≈ᵗ q h = Filling.fold-≈ᵗ h q

-- Does a cut or scale factor anywhere in `a` depend on `v`? These decide which
-- events are kept and with what weight. A cut may read a bound value, so those
-- count as cuts.
selects : ∀ {Γ} → ℕ → Analysis Γ → Bool
selects v empty     = false
selects v (a ∥ b)   = selects v a ∨ selects v b
selects v (leaf l)  = selectsˡ v l
selects v (act g a) = usesᵍ v g ∨ selects v a

-- Does an observable anywhere in `a` depend on `v`?
observes : ∀ {Γ} → ℕ → Analysis Γ → Bool
observes v empty     = false
observes v (a ∥ b)   = observes v a ∨ observes v b
observes v (leaf l)  = observesˡ v l
observes v (act g a) = observes v a

-- Does any expression of `a` depend on `v`?
mentions : ∀ {Γ} → ℕ → Analysis Γ → Bool
mentions v a = selects v a ∨ observes v a

private
  unlisted : ∀ {Γ} v (a : Analysis Γ) → v ∉ variations a
           → selects v a ≡ false × observes v a ≡ false
  unlisted v empty     _ = refl , refl
  unlisted v (a ∥ b)   n =
    let sa , oa = unlisted v a (n ∘ unionℕ-∈ˡ (variations a) (variations b))
        sb , ob = unlisted v b (n ∘ unionℕ-∈ʳ (variations a) (variations b))
    in cong₂ _∨_ sa sb , cong₂ _∨_ oa ob
  unlisted v (leaf l)  n =
    let n′ = n ∘ unionℕ-∈ˡ (varsˡ l) []
    in selectsˡ-unlisted v l n′ , observesˡ-unlisted v l n′
  unlisted v (act g a) n =
    let sa , oa = unlisted v a (n ∘ unionℕ-∈ʳ (varsᵍ g) (variations a))
    in cong₂ _∨_ (usesᵍ-unlisted v g (n ∘ unionℕ-∈ˡ (varsᵍ g) (variations a))) sa , oa

mentions-unlisted : ∀ {Γ} v (a : Analysis Γ) → v ∉ variations a → mentions v a ≡ false
mentions-unlisted v a n = cong₂ _∨_ (proj₁ (unlisted v a n)) (proj₂ (unlisted v a n))

-- The part of `a` that fills the histogram `h`: the other fills are removed,
-- with the steps that lead only to them.
slice : ∀ {Γ} → String → String → Analysis Γ → Analysis Γ
slice h p empty     = empty
slice h p (a ∥ b)   = slice h p a ∥ slice h p b
slice h p (leaf l)  = if any (λ q → sameHist q h) (pathsˡ p l) then leaf l else empty
slice h p (act g a) =
  if fills h (belowᵍ p g) a then act g (slice h (belowᵍ p g) a) else empty

-- Can variation `v` change histogram `h` of `a`?
reaches : ∀ {Γ} → Analysis Γ → ℕ → String → Bool
reaches a v h = mentions v (slice h "" a)

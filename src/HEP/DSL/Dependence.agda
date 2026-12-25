{-# OPTIONS --without-K --safe #-}

-- What a systematic variation can change, read off the syntax.
--
-- A point at which no expression of an analysis uses a variation leaves every
-- well-behaved fold over it unchanged, and one at which no cut or scale factor
-- does leaves unchanged every fold that ignores observables
-- (`HEP.Semantics.Dependence`). Backends need not compute such copies again.
--
-- At a point where no shift that `variations` lists is active, an analysis is
-- nominal (`mentions-unlisted`), so points that shift nothing listed need not be
-- run.
--
-- A point reaches the histogram at path `h` if the part of the analysis that
-- fills `h` (`slice`) depends on it.
module HEP.DSL.Dependence where

open import Data.Bool.Base using (Bool; false; _∨_; if_then_else_)
open import Data.Bool.ListAction using (any)
open import Data.Bool.Properties using (∨-commutativeMonoid)
open import Data.List.Base using (List; []; _∷_; map; fromMaybe)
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
open import HEP.DSL.Point using (Point; Idle; idleˡ; idleʳ)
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

-- Does a cut or scale factor anywhere in `a` depend on `π`? These decide which
-- events are kept and with what weight. A cut may read a bound value, so those
-- count as cuts.
selects : ∀ {Γ} → Point → Analysis Γ → Bool
selects π empty     = false
selects π (a ∥ b)   = selects π a ∨ selects π b
selects π (leaf l)  = selectsˡ π l
selects π (act g a) = usesᵍ π g ∨ selects π a

-- Does an observable anywhere in `a` depend on `π`?
observes : ∀ {Γ} → Point → Analysis Γ → Bool
observes π empty     = false
observes π (a ∥ b)   = observes π a ∨ observes π b
observes π (leaf l)  = observesˡ π l
observes π (act g a) = observes π a

-- Does any expression of `a` depend on `π`?
mentions : ∀ {Γ} → Point → Analysis Γ → Bool
mentions π a = selects π a ∨ observes π a

private
  unlisted : ∀ {Γ} π (a : Analysis Γ) → Idle π (variations a)
           → selects π a ≡ false × observes π a ≡ false
  unlisted π empty     _ = refl , refl
  unlisted π (a ∥ b)   n =
    let sa , oa = unlisted π a (idleˡ (variations a) (variations b) n)
        sb , ob = unlisted π b (idleʳ (variations a) (variations b) n)
    in cong₂ _∨_ sa sb , cong₂ _∨_ oa ob
  unlisted π (leaf l)  n =
    let n′ = idleˡ (varsˡ l) [] n
    in selectsˡ-unlisted π l n′ , observesˡ-unlisted π l n′
  unlisted π (act g a) n =
    let sa , oa = unlisted π a (idleʳ (varsᵍ g) (variations a) n)
    in cong₂ _∨_ (usesᵍ-unlisted π g (idleˡ (varsᵍ g) (variations a) n)) sa , oa

mentions-unlisted : ∀ {Γ} π (a : Analysis Γ) → Idle π (variations a) → mentions π a ≡ false
mentions-unlisted π a n = cong₂ _∨_ (proj₁ (unlisted π a n)) (proj₂ (unlisted π a n))

-- The part of `a` that fills the histogram `h`: the other fills are removed,
-- with the steps that lead only to them.
slice : ∀ {Γ} → String → String → Analysis Γ → Analysis Γ
slice h p empty     = empty
slice h p (a ∥ b)   = slice h p a ∥ slice h p b
slice h p (leaf l)  = if any (λ q → sameHist q h) (pathsˡ p l) then leaf l else empty
slice h p (act g a) =
  if fills h (belowᵍ p g) a then act g (slice h (belowᵍ p g) a) else empty

-- Can the point `π` change histogram `h` of `a`?
reaches : ∀ {Γ} → Analysis Γ → Point → String → Bool
reaches a π h = mentions π (slice h "" a)

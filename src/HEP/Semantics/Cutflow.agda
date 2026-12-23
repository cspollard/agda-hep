{-# OPTIONS --without-K --safe #-}

-- When two analyses have the same cutflow. `_≋_` (`HEP.Semantics`) is about
-- fills and does not see cutflows.
--
-- `a ≋ᶠ b`: in every context, so in every universe, `HEP.Backend.Cutflow` gives
-- the same entries in the same order. A row is identified by its position, so
-- `∥` is commutative only up to the order of the rows (`∥-comm-rows`).
module HEP.Semantics.Cutflow where

open import Data.List.Base using (List; _++_)
open import Data.List.Properties using (++-assoc; ++-identityʳ; concatMap-cong)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties
  using (++-comm)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Arrow using (_⇒_)
open import HEP.DSL.Algebra using (foldAnalysis)
open import Data.List.Base using () renaming (_++_ to _++ˡ_)
open import HEP.DSL.Variations using (universes)
open import HEP.Backend.Cutflow

private variable
  Γ : Schema
  a a′ b b′ c : Analysis Γ

cutflow : Analysis Γ → CutCtx Γ → List CutEntry
cutflow a = foldAnalysis cutflowAlg a

infix 3 _≋ᶠ_

record _≋ᶠ_ {Γ} (a b : Analysis Γ) : Set where
  constructor mk≋ᶠ
  field
    rows-at : ∀ ctx → cutflow a ctx ≡ cutflow b ctx

open _≋ᶠ_ public

≋ᶠ-refl : a ≋ᶠ a
≋ᶠ-refl = mk≋ᶠ λ _ → refl

≋ᶠ-sym : a ≋ᶠ b → b ≋ᶠ a
≋ᶠ-sym p = mk≋ᶠ λ ctx → sym (rows-at p ctx)

≋ᶠ-trans : a ≋ᶠ b → b ≋ᶠ c → a ≋ᶠ c
≋ᶠ-trans p q = mk≋ᶠ λ ctx → trans (rows-at p ctx) (rows-at q ctx)

∥-congᶠ : a ≋ᶠ a′ → b ≋ᶠ b′ → (a ∥ b) ≋ᶠ (a′ ∥ b′)
∥-congᶠ p q = mk≋ᶠ λ ctx → cong₂ _++_ (rows-at p ctx) (rows-at q ctx)

channel-congᶠ : ∀ s → a ≋ᶠ b → channel s a ≋ᶠ channel s b
channel-congᶠ s p = mk≋ᶠ λ ctx → rows-at p _

guard-congᶠ : ∀ (q : Expr Γ bool) → a ≋ᶠ b → guard q a ≋ᶠ guard q b
guard-congᶠ q p = mk≋ᶠ λ ctx → rows-at p _

withSF-congᶠ : ∀ k (w : Expr Γ num) → a ≋ᶠ b → withSF k w a ≋ᶠ withSF k w b
withSF-congᶠ k w p = mk≋ᶠ λ ctx → rows-at p _

bind-congᶠ : ∀ {vs} (es : Exprs Γ vs) {a b : Analysis (vars vs ++ˡ Γ)}
           → a ≋ᶠ b → bind es a ≋ᶠ bind es b
bind-congᶠ es p = mk≋ᶠ λ ctx → rows-at p _

along-congᶠ : ∀ {Δ} (f : Γ ⇒ Δ) {a b : Analysis Δ} → a ≋ᶠ b → along f a ≋ᶠ along f b
along-congᶠ f p = mk≋ᶠ λ ctx → rows-at p _

∥-assocᶠ : ((a ∥ b) ∥ c) ≋ᶠ (a ∥ (b ∥ c))
∥-assocᶠ {a = a} {b} {c} =
  mk≋ᶠ λ ctx → ++-assoc (cutflow a ctx) (cutflow b ctx) (cutflow c ctx)

∥-identityˡᶠ : (empty ∥ a) ≋ᶠ a
∥-identityˡᶠ = mk≋ᶠ λ _ → refl

∥-identityʳᶠ : (a ∥ empty) ≋ᶠ a
∥-identityʳᶠ {a = a} = mk≋ᶠ λ ctx → ++-identityʳ (cutflow a ctx)

-- Swapping the sides of `∥` reorders the rows.
∥-comm-rows : (a b : Analysis Γ) → ∀ ctx → cutflow (a ∥ b) ctx ↭ cutflow (b ∥ a) ctx
∥-comm-rows a b ctx = ++-comm (cutflow a ctx) (cutflow b ctx)

-- Hence the same cutflow of every event, under any list of variations.
≋ᶠ-cutflowUnder : a ≋ᶠ b → ∀ vs e → cutflowUnder vs a e ≡ cutflowUnder vs b e
≋ᶠ-cutflowUnder p vs e = concatMap-cong (λ u → rows-at p _) (universes vs)

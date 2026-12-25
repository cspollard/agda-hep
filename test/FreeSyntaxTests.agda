{-# OPTIONS --without-K --safe #-}

-- The notation of the DSL is the generators and leaves of the free presheaf, a
-- step is a term over the same generators, a chain of generators is a step, and
-- moving an analysis along an arrow is one of them. All by `refl`, except that
-- chains act as `actˢ` does, and what an evaluator does with an arrow, which are
-- lemmas (`HEP.DSL.Step.chain-actˢ`, `HEP.Semantics.eval-arr`).
module FreeSyntaxTests where

open import Data.Maybe.Base using (nothing)
open import Data.Product.Base using (_,_)
open import Function.Base using (_∋_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Generators
open import HEP.DSL.Arrow using (_⇒_)
open import HEP.DSL.Step
open import HEP.DSL.Point using (Point)
open import HEP.Backend.Eval using (⟦_⟧⇒)
open import HEP.Semantics using (⟦_⟧; eval-arr)
open import HEP.Backend.Eval using (mkCtx)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_)

open FreeAnalyses using (leaf; act; actˢ; _⇒ˢ_; none; _⊕_)

private variable
  Γ Δ Θ : Schema

-- A flow that passes nothing on is an analysis.
_ : Flow Γ nothing ≡ Analysis Γ
_ = refl

_ : (Analysis Γ ∋ empty) ≡ none
_ = refl

_ : (a b : Analysis Γ) → (a ∥ b) ≡ (a ⊕ b)
_ = λ a b → refl

_ : ∀ s (a : Analysis Γ) → channel s a ≡ act (withinᵍ s) a
_ = λ s a → refl

_ : (c : Expr Γ bool) (a : Analysis Γ) → guard c a ≡ act (keepᵍ c) a
_ = λ c a → refl

_ : ∀ k (w : Expr Γ num) a → withSF k w a ≡ act (weighᵍ k w) a
_ = λ k w a → refl

_ : ∀ {m fs vs} (c : Ref Γ (objs m fs)) (es : Exprs Γ vs) a → each c es a ≡ act (eachᵍ c es) a
_ = λ c es a → refl

_ : ∀ {vs} (es : Exprs Γ vs) a → bind es a ≡ act (bindᵍ es) a
_ = λ es a → refl

_ : ∀ n x (e : Expr Γ num) → hist1D n x e ≡ leaf (histᵍ n x e)
_ = λ n x e → refl

_ : ∀ n (c : Expr Γ bool) → tally n c ≡ leaf (tallyᵍ n c)
_ = λ n c → refl

_ : (f : Γ ⇒ Δ) (a : Analysis Δ) → along f a ≡ act (arrᵍ f) a
_ = λ f a → refl

_ : (c : Expr Γ bool) (w : Expr Γ num)
  → whereˢ c ⨾ weighˢ "id" w ≡ chain (keepᵍ c ◅ weighᵍ "id" w ◅ ε)
_ = λ c w → refl

_ : (k : Γ ⇒ˢ Δ) (a : Analysis Δ) → chain k ⨾ a ≡ actˢ k a
_ = chain-actˢ

-- An arrow's transport, for fills.
_ : (f : Γ ⇒ Δ) (a : Analysis Δ) → ∀ r p w u
  → ⟦ arrˢ f ⨾ a ⟧ (mkCtx r p w u) ≡ ⟦ a ⟧ (mkCtx (⟦ f ⟧⇒ u r) p w u)
_ = λ f a r p w u → eval-arr f a r p w u

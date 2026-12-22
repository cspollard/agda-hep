{-# OPTIONS --without-K --safe #-}

-- THE meaning (`docs/Meaning.md`): `mean u a` gives, for an event, a bag of
-- records in the universe `u`. A record holds values, never expressions.
--
--   * `mean` is `HEP.Category.FreePresheaf.Extend.interpret` in the presheaf of
--     observations, so it is a natural transformation: `natural` is transport,
--     along any chain of generators.
--   * `Image`: every homomorphism out of bags of records gives an output, and it
--     is the same to apply it to `mean` or to compute with it on the leaves.
--     `reducing` makes such a homomorphism from a reducer.
--   * What each generator does, on the nose: `mean-keep`, `mean-weigh`,
--     `mean-arr`, `mean-within`, `mean-over`.
--
-- That the evaluators are images of `mean` is in `HEP.Semantics.Mean.Eval`,
-- `…Cutflow` and `…Core`.
--
-- Bags are the standard library's lists up to `_↭_`.
module HEP.Semantics.Mean where

open import Algebra.Bundles using (CommutativeMonoid)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; [_]; _++_; map; concatMap)
import Data.List.Properties as LP
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties
  using (++-commutativeMonoid)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 1ℚ; _*_)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)

open import Categories.Category.Core using (Category)
open import Categories.Functor.Core using (Functor)
open import Categories.NaturalTransformation using (_∘ʳ_)
open import Categories.NaturalTransformation.Core using (_∘ᵥ_)

open import HEP.Category.CMon
open import HEP.Core.Reducer using (Reducer; module Reduce)
open import HEP.DSL.Types
open import HEP.DSL.Analysis using (Expr)
open import HEP.DSL.Arrow using (_⇒_)
open import HEP.DSL.Variations using (Universe)
open import HEP.Backend.Eval using (evalExpr)
open import HEP.Semantics.Arrow using (⟦_⟧⇒)
open import HEP.Semantics.Weighted
open import HEP.Semantics.Generators
open import HEP.Semantics.Observe

private variable
  Γ Δ : Schema
  fs  : Fields
  A   : Set

data Record : Set where
  filled : List String → String → Axis → (value weight : ℚ) → Record
  ticked : List String → String → (passed : Bool) → (weight : ℚ) → Record

Bag : CommutativeMonoid 0ℓ 0ℓ
Bag = ++-commutativeMonoid {A = Record}

records : Universe → Leaf Γ → W → Row Γ → List Record
records u (hist n x e) (p , w) r = [ filled p n x (evalExpr u r e) w ]
records u (tally n c)  (p , w) r = [ ticked p n (evalExpr u r c) w ]

module Mean (u : Universe) = Extend (Output.outputs Bag u) (records u)

open Output Bag using (add)

-- `mean` is opaque: unfolded, it is a large term of the categorical
-- constructions, and type checking proofs about analyses becomes many times
-- slower. Its equations are here and under "One generator" below. To evaluate
-- it, say `opaque unfolding mean`.
opaque
  mean : Universe → Term Γ → W → Row Γ → List Record
  mean u = Mean.interpret u

  mean-none : ∀ u w (r : Row Γ) → mean u none w r ≡ []
  mean-none u w r = refl

  mean-⊕ : ∀ u (a b : Term Γ) w r → mean u (a ⊕ b) w r ≡ mean u a w r ++ mean u b w r
  mean-⊕ u a b w r = refl

  mean-leaf : ∀ u (l : Leaf Γ) w r → mean u (leaf l) w r ≡ records u l w r
  mean-leaf u l w r = refl

------------------------------------------------------------------------
-- Transport
------------------------------------------------------------------------

opaque
  unfolding mean

  -- Naturality, along any chain of generators: the meaning after `k` is the
  -- meaning, added up over the rows that `k` gives.
  transport : ∀ u (k : Γ ⇒ˢ Δ) (a : Term Δ) → ∀ w r
            → mean u (actˢ k a) w r ↭ add (mean u a) w (Functor.₁ (𝕄 u) k r)
  transport u k a = Mean.natural u k a

  -- Equal terms mean the same.
  mean-≈ᵗ : ∀ u {a b : Term Γ} → a ≈ᵗ b → ∀ w r → mean u a w r ↭ mean u b w r
  mean-≈ᵗ u p = Mean.interpret-cong u p

------------------------------------------------------------------------
-- One generator, on the nose
------------------------------------------------------------------------

opaque
  unfolding mean

  act-mean : ∀ u (g : Gen Γ Δ) (a : Term Δ) w r
           → mean u (act g a) w r ≡ add (mean u a) w (gen u g r)
  act-mean u g a w r =
    cong (add (mean u a) w)
         (trans (∘-extend (λ x → [ 𝟏 , x ]) (gen u g) r) (extend-unit (gen u g r)))

private
  add-single : (o : W → A → List Record) → ∀ w v (x : A) → add o w [ v , x ] ≡ o (w · v) x
  add-single o w v x = LP.++-identityʳ _

  add-𝟏 : (o : W → A → List Record) → ∀ w (x : A) → add o w [ 𝟏 , x ] ≡ o w x
  add-𝟏 o w x = trans (add-single o w 𝟏 x) (cong (λ z → o z x) (·-identityʳ w))

  add-ones : ∀ {B : Set} (o : W → A → List Record) (f : B → A) → ∀ w xs
           → add o w (map (λ x → 𝟏 , f x) xs) ≡ concatMap (λ x → o w (f x)) xs
  add-ones o f w []       = refl
  add-ones o f w (x ∷ xs) =
    cong₂ _++_ (cong (λ z → o z (f x)) (·-identityʳ w)) (add-ones o f w xs)

mean-keep : ∀ u (c : Expr Γ bool) a w r
          → mean u (act (keep c) a) w r ≡ (if evalExpr u r c then mean u a w r else [])
mean-keep u c a w r = trans (act-mean u (keep c) a w r) (either (evalExpr u r c))
  where
    either : ∀ b → add (mean u a) w (if b then [ 𝟏 , r ] else []) ≡ (if b then mean u a w r else [])
    either true  = add-𝟏 (mean u a) w r
    either false = refl

mean-weigh : ∀ u (v : Expr Γ num) a p w r
           → mean u (act (weigh v) a) (p , w) r ≡ mean u a (p , w * evalExpr u r v) r
mean-weigh u v a p w r =
  trans (act-mean u (weigh v) a (p , w) r)
    (trans (add-single (mean u a) (p , w) ([] , evalExpr u r v) r)
           (cong (λ q → mean u a (q , w * evalExpr u r v) r) (LP.++-identityʳ p)))

mean-within : ∀ u s (a : Term Γ) p w r
            → mean u (act (within s) a) (p , w) r ≡ mean u a (p ++ [ s ] , w) r
mean-within u s a p w r =
  trans (act-mean u (within s) a (p , w) r)
    (trans (add-single (mean u a) (p , w) ([ s ] , 1ℚ) r)
           (cong (λ v → mean u a (p ++ [ s ] , v) r) (ℚP.*-identityʳ w)))

mean-arr : ∀ u (f : Γ ⇒ Δ) (a : Term Δ) w r
         → mean u (act (arr f) a) w r ≡ mean u a w (⟦ f ⟧⇒ u r)
mean-arr u f a w r = trans (act-mean u (arr f) a w r) (add-𝟏 (mean u a) w (⟦ f ⟧⇒ u r))

mean-over : ∀ u (c : Ref Γ (objs fs)) (a : Term (inner fs Γ)) w r
          → mean u (act (over c) a) w r
            ≡ concatMap (λ o → mean u a w (innerRow o r)) (lookupRow r c)
mean-over u c a w r =
  trans (act-mean u (over c) a w r)
        (add-ones (mean u a) (λ o → innerRow o r) w (lookupRow r c))

------------------------------------------------------------------------
-- Every homomorphism out of bags of records
------------------------------------------------------------------------

module Image {X : CommutativeMonoid 0ℓ 0ℓ} (h : Category._⇒_ CMon Bag X) (u : Universe) where
  private module X = CommutativeMonoid X
  module AtLeaves = Extend (Output.outputs X u) (λ l w r → ⟦ h ⟧ʰ (records u l w r))

  opaque
    unfolding mean

    image : (a : Term Γ) → ∀ w r → ⟦ h ⟧ʰ (mean u a w r) X.≈ AtLeaves.interpret a w r
    image = AtLeaves.unique ((Post.post h ∘ʳ Functor.op (𝕄 u)) ∘ᵥ Mean.meaning u)
                            (λ _ _ _ → X.refl)

-- Reducing the records of a bag does not depend on their order.
reducing : (R : Reducer) (f : Record → Reducer.State R)
         → Category._⇒_ CMon Bag (Reduce.commutativeMonoid R)
reducing R f = hom {Bag} {Reduce.commutativeMonoid R}
  (Reduce.reduce R f) (Reduce.reduce-↭ R f) refl (Reduce.reduce-++ R f)

{-# OPTIONS --without-K --safe #-}

-- THE meaning (`docs/Meaning.md`): `mean u a` gives, for an event, a bag of
-- records in the universe `u`. A record holds values, never expressions.
--
--   * `mean` is `HEP.Category.FreePresheaf.Extend.interpret` in the presheaf of
--     observations, so it is a natural transformation: `natural` is transport,
--     along any chain of generators. `transport` says it up to order, and
--     `transport-exact` on the nose, which lists allow.
--   * `Image`: every homomorphism out of bags of records gives an output, and it
--     is the same to apply it to `mean` or to compute with it on the leaves.
--     `reducing` makes such a homomorphism from a reducer.
--   * What each generator does, on the nose: `mean-within`, `mean-keep`,
--     `mean-weigh`, `mean-arr`, `mean-each`, `mean-bind`.
--
-- That the evaluators are images of `mean` is in `HEP.Semantics.Mean.Eval`,
-- `…Cutflow` and `…Core`, and what renaming does to it in `…Mean.Rename`.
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
open import Data.Product.Base using (_×_; _,_)
open import Data.List.Base using () renaming (_++_ to _++ˡ_)
open import Data.Rational.Base using (ℚ; 1ℚ; _*_)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
open import Level using (0ℓ)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)

open import Categories.Category.Core using (Category)
open import Categories.Functor.Core using (Functor)
open import Categories.NaturalTransformation using (_∘ʳ_)
open import Categories.NaturalTransformation.Core using (_∘ᵥ_)

open import HEP.Category.CMon
open import HEP.Core.Reducer using (Reducer; module Reduce)
open import HEP.DSL.Types
open import HEP.DSL.Analysis hiding (add)
open import HEP.DSL.Generators
open import HEP.DSL.Arrow using (_⇒_)
open import HEP.DSL.Variations using (Universe)
open import HEP.Backend.Eval using (evalExpr; evalExprs; ⟦_⟧⇒)
open import HEP.Semantics.Weighted
open import HEP.Semantics.Generators
open import HEP.Semantics.Observe
open FreeAnalyses using (_≈ᵗ_; _⇒ˢ_; actˢ; leaf; act; module Extend)

private variable
  Γ Δ : Schema
  fs vs : Fields
  A   : Set

data Record : Set where
  filled : List String → String → Axis → (value weight : ℚ) → Record
  ticked : List String → String → (passed : Bool) → (weight : ℚ) → Record

Bag : CommutativeMonoid 0ℓ 0ℓ
Bag = ++-commutativeMonoid {A = Record}

records : Universe → Leaf Γ → W → Row Γ → List Record
records u (histᵍ n x e) (p , w) r = [ filled p n x (evalExpr u r e) w ]
records u (tallyᵍ n c)  (p , w) r = [ ticked p n (evalExpr u r c) w ]

module Mean (u : Universe) = Extend (Output.outputs Bag u) (records u)

open Output Bag using (add)

-- `mean` is opaque: unfolded, it is a large term of the categorical
-- constructions, and type checking proofs about analyses becomes many times
-- slower. Its equations are here and under "One generator" below. To evaluate
-- it, say `opaque unfolding mean`.
opaque
  mean : Universe → Analysis Γ → W → Row Γ → List Record
  mean u = Mean.interpret u

  mean-none : ∀ u w (r : Row Γ) → mean u empty w r ≡ []
  mean-none u w r = refl

  mean-∥ : ∀ u (a b : Analysis Γ) w r → mean u (a ∥ b) w r ≡ mean u a w r ++ mean u b w r
  mean-∥ u a b w r = refl

  mean-leaf : ∀ u (l : Leaf Γ) w r → mean u (leaf l) w r ≡ records u l w r
  mean-leaf u l w r = refl

------------------------------------------------------------------------
-- Transport
------------------------------------------------------------------------

opaque
  unfolding mean

  -- Naturality, along any chain of generators: the meaning after `k` is the
  -- meaning, added up over the rows that `k` gives.
  transport : ∀ u (k : Γ ⇒ˢ Δ) (a : Analysis Δ) → ∀ w r
            → mean u (actˢ k a) w r ↭ add (mean u a) w (Functor.₁ (𝕄 u) k r)
  transport u k a = Mean.natural u k a

  -- Equal terms mean the same.
  mean-≈ᵗ : ∀ u {a b : Analysis Γ} → a ≈ᵗ b → ∀ w r → mean u a w r ↭ mean u b w r
  mean-≈ᵗ u p = Mean.interpret-cong u p

------------------------------------------------------------------------
-- One generator, on the nose
------------------------------------------------------------------------

opaque
  unfolding mean

  act-mean : ∀ u (g : Gen Γ Δ) (a : Analysis Δ) w r
           → mean u (act g a) w r ≡ add (mean u a) w (gen u g r)
  act-mean u g a w r =
    cong (add (mean u a) w)
         (trans (∘-extend (λ x → [ 𝟏 , x ]) (gen u g) r) (extend-unit (gen u g r)))

-- Adding up lists is `concatMap`.
add-concatMap : (o : W → A → List Record) → ∀ w (m : Weighted A)
              → add o w m ≡ concatMap (λ (v , x) → o (w · v) x) m
add-concatMap o w []            = refl
add-concatMap o w ((v , x) ∷ m) = cong (o (w · v) x ++_) (add-concatMap o w m)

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

-- Adding up over an extension is adding up twice. `HEP.Semantics.Observe` has
-- this for any commutative monoid, up to its equality.
add-extend-exact : ∀ {B : Set} (o : W → B → List Record) (f : A → Weighted B) → ∀ w m
                 → add o w (extend f m) ≡ add (λ v x → add o v (f x)) w m
add-extend-exact o f w m =
  trans (add-concatMap o w (extend f m))
    (trans (concatMap-concatMap m)
      (trans (LP.concatMap-cong one m) (sym (add-concatMap _ w m))))
  where
    h = λ (v , y) → o (w · v) y

    concatMap-concatMap : ∀ xs → concatMap h (extend f xs)
                          ≡ concatMap (λ (v , x) → concatMap h (stamp v (f x))) xs
    concatMap-concatMap []             = refl
    concatMap-concatMap ((v , x) ∷ xs) =
      trans (LP.concatMap-++ h (stamp v (f x)) (extend f xs))
            (cong (concatMap h (stamp v (f x)) ++_) (concatMap-concatMap xs))

    one : ∀ ((v , x) : W × _) → concatMap h (stamp v (f x)) ≡ add o (w · v) (f x)
    one (v , x) =
      trans (LP.concatMap-map h _ (f x))
        (trans (LP.concatMap-cong (λ (v′ , y) → cong (λ z → o z y) (sym (·-assoc w v v′))) (f x))
               (sym (add-concatMap o (w · v) (f x))))

-- So transport holds on the nose, order and all.
transport-exact : ∀ u (k : Γ ⇒ˢ Δ) (a : Analysis Δ) → ∀ w r
                → mean u (actˢ k a) w r ≡ add (mean u a) w (Functor.₁ (𝕄 u) k r)
transport-exact u ε       a w r = sym (add-𝟏 (mean u a) w r)
transport-exact u (g ◅ k) a w r =
  trans (act-mean u g (actˢ k a) w r)
    (trans (cong-add (gen u g r))
      (trans (sym (add-extend-exact (mean u a) (Functor.₁ (𝕄 u) k) w (gen u g r)))
             (cong (add (mean u a) w) (sym (𝕄-◅ u g k r)))))
  where
    cong-add : ∀ m → add (mean u (actˢ k a)) w m
                     ≡ add (λ v x → add (mean u a) v (Functor.₁ (𝕄 u) k x)) w m
    cong-add []            = refl
    cong-add ((v , x) ∷ m) = cong₂ _++_ (transport-exact u k a _ x) (cong-add m)

mean-within : ∀ u s (a : Analysis Γ) p w r
            → mean u (channel s a) (p , w) r ≡ mean u a (p ++ [ s ] , w) r
mean-within u s a p w r =
  trans (act-mean u (withinᵍ s) a (p , w) r)
    (trans (add-single (mean u a) (p , w) ([ s ] , 1ℚ) r)
           (cong (λ v → mean u a (p ++ [ s ] , v) r) (ℚP.*-identityʳ w)))

mean-keep : ∀ u (c : Expr Γ bool) a w r
          → mean u (guard c a) w r ≡ (if evalExpr u r c then mean u a w r else [])
mean-keep u c a w r = trans (act-mean u (keepᵍ c) a w r) (either (evalExpr u r c))
  where
    either : ∀ b → add (mean u a) w (if b then [ 𝟏 , r ] else []) ≡ (if b then mean u a w r else [])
    either true  = add-𝟏 (mean u a) w r
    either false = refl

mean-weigh : ∀ u k (v : Expr Γ num) a p w r
           → mean u (withSF k v a) (p , w) r ≡ mean u a (p , w * evalExpr u r v) r
mean-weigh u k v a p w r =
  trans (act-mean u (weighᵍ k v) a (p , w) r)
    (trans (add-single (mean u a) (p , w) ([] , evalExpr u r v) r)
           (cong (λ q → mean u a (q , w * evalExpr u r v) r) (LP.++-identityʳ p)))

mean-arr : ∀ u (f : Γ ⇒ Δ) (a : Analysis Δ) w r
         → mean u (along f a) w r ≡ mean u a w (⟦ f ⟧⇒ u r)
mean-arr u f a w r = trans (act-mean u (arrᵍ f) a w r) (add-𝟏 (mean u a) w (⟦ f ⟧⇒ u r))

mean-each : ∀ u (c : Ref Γ (objs fs)) (es : Exprs Γ vs) (a : Analysis (inner fs (vars vs ++ˡ Γ))) w r
          → mean u (each c es a) w r
            ≡ concatMap (λ o → mean u a w (innerRow o (bindRow (evalExprs u r es) r)))
                        (lookupRow r c)
mean-each u c es a w r =
  trans (act-mean u (eachᵍ c es) a w r)
        (add-ones (mean u a) (λ o → innerRow o (bindRow (evalExprs u r es) r)) w (lookupRow r c))

mean-bind : ∀ u (es : Exprs Γ vs) (a : Analysis (vars vs ++ˡ Γ)) w r
          → mean u (bind es a) w r ≡ mean u a w (bindRow (evalExprs u r es) r)
mean-bind u es a w r =
  trans (act-mean u (bindᵍ es) a w r) (add-𝟏 (mean u a) w (bindRow (evalExprs u r es) r))

------------------------------------------------------------------------
-- Every homomorphism out of bags of records
------------------------------------------------------------------------

module Image {X : CommutativeMonoid 0ℓ 0ℓ} (h : Category._⇒_ CMon Bag X) (u : Universe) where
  private module X = CommutativeMonoid X
  module AtLeaves = Extend (Output.outputs X u) (λ l w r → ⟦ h ⟧ʰ (records u l w r))

  opaque
    unfolding mean

    image : (a : Analysis Γ) → ∀ w r → ⟦ h ⟧ʰ (mean u a w r) X.≈ AtLeaves.interpret a w r
    image = AtLeaves.unique ((Post.post h ∘ʳ Functor.op (𝕄 u)) ∘ᵥ Mean.meaning u)
                            (λ _ _ _ → X.refl)

-- Reducing the records of a bag does not depend on their order.
reducing : (R : Reducer) (f : Record → Reducer.State R)
         → Category._⇒_ CMon Bag (Reduce.commutativeMonoid R)
reducing R f = hom {Bag} {Reduce.commutativeMonoid R}
  (Reduce.reduce R f) (Reduce.reduce-↭ R f) refl (Reduce.reduce-++ R f)

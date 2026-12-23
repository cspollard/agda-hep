{-# OPTIONS --without-K --safe #-}

-- THE meaning (`docs/Semantics.md`): `meaning u a` gives, for an event, a bag of
-- records in the universe `u`. A record holds values, never expressions.
--
--   * `meaning` is `HEP.Category.FreePresheaf.Extend.interpret` in the presheaf of
--     observations, so it is a natural transformation: `natural` is transport,
--     along any chain of generators. `transport` says it up to order, and
--     `transport-exact` on the nose, which lists allow.
--   * `Image`: every homomorphism out of bags of records gives an output, and it
--     is the same to apply it to `meaning` or to compute with it on the leaves.
--     `reducing` makes such a homomorphism from a reducer.
--   * What each generator does, on the nose: `meaning-within`, `meaning-keep`,
--     `meaning-weigh`, `meaning-arr`, `meaning-each`, `meaning-bind`.
--
-- That the evaluators are images of `meaning` is in `HEP.Semantics.Meaning.Eval`,
-- `…Cutflow` and `…Core`, and what renaming does to it in `…Meaning.Rename`.
--
-- Bags are the standard library's lists up to `_↭_`.
module HEP.Semantics.Meaning where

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
open import HEP.Semantics.Expr using (evalExpr; evalExprs; ⟦_⟧⇒)
open import HEP.Semantics.Weighted
open import HEP.Semantics.Generators
open import HEP.Semantics.Observe
open import HEP.Semantics.Output public using (Record; filled; ticked; records)
open FreeAnalyses using (_≈ᵗ_; _⇒ˢ_; actˢ; leaf; act; module Extend)

private variable
  Γ Δ : Schema
  fs vs : Fields
  A   : Set

Bag : CommutativeMonoid 0ℓ 0ℓ
Bag = ++-commutativeMonoid {A = Record}

module Meaning (u : Universe) = Extend (Output.outputs Bag u) (records u)

open Output Bag using (add)

-- `meaning` is opaque: unfolded, it is a large term of the categorical
-- constructions, and type checking proofs about analyses becomes many times
-- slower. Its equations are here and under "One generator" below. To evaluate
-- it, say `opaque unfolding meaning`.
opaque
  meaning : Universe → Analysis Γ → W → Row Γ → List Record
  meaning u = Meaning.interpret u

  meaning-none : ∀ u w (r : Row Γ) → meaning u empty w r ≡ []
  meaning-none u w r = refl

  meaning-∥ : ∀ u (a b : Analysis Γ) w r → meaning u (a ∥ b) w r ≡ meaning u a w r ++ meaning u b w r
  meaning-∥ u a b w r = refl

  meaning-leaf : ∀ u (l : Leaf Γ) w r → meaning u (leaf l) w r ≡ records u l w r
  meaning-leaf u l w r = refl

------------------------------------------------------------------------
-- Transport
------------------------------------------------------------------------

opaque
  unfolding meaning

  -- Naturality, along any chain of generators: the meaning after `k` is the
  -- meaning, added up over the rows that `k` gives.
  transport : ∀ u (k : Γ ⇒ˢ Δ) (a : Analysis Δ) → ∀ w r
            → meaning u (actˢ k a) w r ↭ add (meaning u a) w (Functor.₁ (𝕄 u) k r)
  transport u k a = Meaning.natural u k a

  -- Equal terms mean the same.
  meaning-≈ᵗ : ∀ u {a b : Analysis Γ} → a ≈ᵗ b → ∀ w r → meaning u a w r ↭ meaning u b w r
  meaning-≈ᵗ u p = Meaning.interpret-cong u p

------------------------------------------------------------------------
-- One generator, on the nose
------------------------------------------------------------------------

opaque
  unfolding meaning

  act-meaning : ∀ u (g : Gen Γ Δ) (a : Analysis Δ) w r
           → meaning u (act g a) w r ≡ add (meaning u a) w (gen u g r)
  act-meaning u g a w r =
    cong (add (meaning u a) w)
         (trans (∘-extend (λ x → [ 𝟏 , x ]) (gen u g) r) (extend-unit (gen u g r)))

-- Adding up lists is `concatMap`.
add-concatMap : (o : W → A → List Record) → ∀ w (m : Weighted A)
              → add o w m ≡ concatMap (λ (v , x) → o (w · v) x) m
add-concatMap o w []            = refl
add-concatMap o w ((v , x) ∷ m) = cong (o (w · v) x ++_) (add-concatMap o w m)

-- A generator's action, added up as lists.
meaning-act : ∀ u (g : Gen Γ Δ) (a : Analysis Δ) w r
           → meaning u (act g a) w r
             ≡ concatMap (λ (v , x) → meaning u a (w · v) x) (gen u g r)
meaning-act u g a w r =
  trans (act-meaning u g a w r) (add-concatMap (meaning u a) w (gen u g r))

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
                → meaning u (actˢ k a) w r ≡ add (meaning u a) w (Functor.₁ (𝕄 u) k r)
transport-exact u ε       a w r = sym (add-𝟏 (meaning u a) w r)
transport-exact u (g ◅ k) a w r =
  trans (act-meaning u g (actˢ k a) w r)
    (trans (cong-add (gen u g r))
      (trans (sym (add-extend-exact (meaning u a) (Functor.₁ (𝕄 u) k) w (gen u g r)))
             (cong (add (meaning u a) w) (sym (𝕄-◅ u g k r)))))
  where
    cong-add : ∀ m → add (meaning u (actˢ k a)) w m
                     ≡ add (λ v x → add (meaning u a) v (Functor.₁ (𝕄 u) k x)) w m
    cong-add []            = refl
    cong-add ((v , x) ∷ m) = cong₂ _++_ (transport-exact u k a _ x) (cong-add m)

meaning-within : ∀ u s (a : Analysis Γ) p w r
            → meaning u (channel s a) (p , w) r ≡ meaning u a (p ++ [ s ] , w) r
meaning-within u s a p w r =
  trans (act-meaning u (withinᵍ s) a (p , w) r)
    (trans (add-single (meaning u a) (p , w) ([ s ] , 1ℚ) r)
           (cong (λ v → meaning u a (p ++ [ s ] , v) r) (ℚP.*-identityʳ w)))

meaning-keep : ∀ u (c : Expr Γ bool) a w r
          → meaning u (guard c a) w r ≡ (if evalExpr u r c then meaning u a w r else [])
meaning-keep u c a w r = trans (act-meaning u (keepᵍ c) a w r) (either (evalExpr u r c))
  where
    either : ∀ b → add (meaning u a) w (if b then [ 𝟏 , r ] else []) ≡ (if b then meaning u a w r else [])
    either true  = add-𝟏 (meaning u a) w r
    either false = refl

meaning-weigh : ∀ u k (v : Expr Γ num) a p w r
           → meaning u (withSF k v a) (p , w) r ≡ meaning u a (p , w * evalExpr u r v) r
meaning-weigh u k v a p w r =
  trans (act-meaning u (weighᵍ k v) a (p , w) r)
    (trans (add-single (meaning u a) (p , w) ([] , evalExpr u r v) r)
           (cong (λ q → meaning u a (q , w * evalExpr u r v) r) (LP.++-identityʳ p)))

meaning-arr : ∀ u (f : Γ ⇒ Δ) (a : Analysis Δ) w r
         → meaning u (along f a) w r ≡ meaning u a w (⟦ f ⟧⇒ u r)
meaning-arr u f a w r = trans (act-meaning u (arrᵍ f) a w r) (add-𝟏 (meaning u a) w (⟦ f ⟧⇒ u r))

meaning-each : ∀ u (c : Ref Γ (objs fs)) (es : Exprs Γ vs) (a : Analysis (inner fs (vars vs ++ˡ Γ))) w r
          → meaning u (each c es a) w r
            ≡ concatMap (λ o → meaning u a w (innerRow o (bindRow (evalExprs u r es) r)))
                        (lookupRow r c)
meaning-each u c es a w r =
  trans (act-meaning u (eachᵍ c es) a w r)
        (add-ones (meaning u a) (λ o → innerRow o (bindRow (evalExprs u r es) r)) w (lookupRow r c))

meaning-bind : ∀ u (es : Exprs Γ vs) (a : Analysis (vars vs ++ˡ Γ)) w r
          → meaning u (bind es a) w r ≡ meaning u a w (bindRow (evalExprs u r es) r)
meaning-bind u es a w r =
  trans (act-meaning u (bindᵍ es) a w r) (add-𝟏 (meaning u a) w (bindRow (evalExprs u r es) r))

------------------------------------------------------------------------
-- Every homomorphism out of bags of records
------------------------------------------------------------------------

module Image {X : CommutativeMonoid 0ℓ 0ℓ} (h : Category._⇒_ CMon Bag X) (u : Universe) where
  private module X = CommutativeMonoid X
  module AtLeaves = Extend (Output.outputs X u) (λ l w r → ⟦ h ⟧ʰ (records u l w r))

  opaque
    unfolding meaning

    image : (a : Analysis Γ) → ∀ w r → ⟦ h ⟧ʰ (meaning u a w r) X.≈ AtLeaves.interpret a w r
    image = AtLeaves.unique ((Post.post h ∘ʳ Functor.op (𝕄 u)) ∘ᵥ Meaning.interpretation u)
                            (λ _ _ _ → X.refl)

-- Reducing the records of a bag does not depend on their order.
reducing : (R : Reducer) (f : Record → Reducer.State R)
         → Category._⇒_ CMon Bag (Reduce.commutativeMonoid R)
reducing R f = hom {Bag} {Reduce.commutativeMonoid R}
  (Reduce.reduce R f) (Reduce.reduce-↭ R f) refl (Reduce.reduce-++ R f)

{-# OPTIONS --without-K --safe #-}

-- Folds over the objects of an event, as algebras.
--
-- An algebra of the list functor `X ↦ 1 + X × A` is a starting state and a
-- step; `cata` is the fold it determines, taking the objects in order, which is
-- what a loop does. Every `fold` of the expression language denotes such an
-- algebra, so the laws here hold of all of them.
module HEP.Core.Algebra where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; map; foldl; filterᵇ)
open import Data.List.Properties using (foldl-++)
open import Data.List.Relation.Binary.Permutation.Propositional
  using (_↭_; refl; prep; swap; trans)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; cong; cong₂) renaming (trans to ≡-trans)

open import HEP.Core.Reducer using (Reducer; module Reduce)

private
  variable
    A B S T : Set

record Algebra (A S : Set) : Set where
  constructor algebra
  field
    start : S
    next  : S → A → S

open Algebra public

cata : Algebra A S → List A → S
cata alg = foldl (next alg) (start alg)

-- Algebras that agree on their start and steps fold alike.
cata-cong : ∀ {a b : Algebra A S} → start a ≡ start b → (∀ s x → next a s x ≡ next b s x)
          → ∀ xs → cata a xs ≡ cata b xs
cata-cong {a = algebra z f} {algebra _ g} refl p = go z
  where
    go : ∀ s xs → foldl f s xs ≡ foldl g s xs
    go s []       = refl
    go s (x ∷ xs) = ≡-trans (go (f s x) xs) (cong (λ t → foldl g t xs) (p s x))

-- A fold continues where it left off.
cata-++ : ∀ (alg : Algebra A S) xs ys
        → cata alg (xs ++ ys) ≡ cata (algebra (cata alg xs) (next alg)) ys
cata-++ alg = foldl-++ (next alg) (start alg)

-- Mapping the objects first is a change of step.
cata-map : ∀ (alg : Algebra B S) (f : A → B) xs
         → cata alg (map f xs) ≡ cata (algebra (start alg) (λ s x → next alg s (f x))) xs
cata-map alg f = go (start alg)
  where
    go : ∀ s xs → foldl (next alg) s (map f xs) ≡ foldl (λ t x → next alg t (f x)) s xs
    go s []       = refl
    go s (x ∷ xs) = go (next alg s (f x)) xs

-- Skipping objects is a change of step.
cata-filter : ∀ (alg : Algebra A S) (keep : A → Bool) xs
            → cata (algebra (start alg) (λ s x → if keep x then next alg s x else s)) xs
              ≡ cata alg (filterᵇ keep xs)
cata-filter alg keep = go (start alg)
  where
    go : ∀ s xs → foldl (λ t x → if keep x then next alg t x else t) s xs
                  ≡ foldl (next alg) s (filterᵇ keep xs)
    go s []       = refl
    go s (x ∷ xs) with keep x
    ... | true  = go (next alg s x) xs
    ... | false = go s xs

-- Fusion: a homomorphism of algebras commutes with the fold.
fusion : ∀ (a : Algebra A S) (b : Algebra A T) (h : S → T)
       → h (start a) ≡ start b → (∀ s x → h (next a s x) ≡ next b (h s) x)
       → ∀ xs → h (cata a xs) ≡ cata b xs
fusion (algebra s₀ f) (algebra t₀ g) h refl p = go s₀
  where
    go : ∀ s xs → h (foldl f s xs) ≡ foldl g (h s) xs
    go s []       = refl
    go s (x ∷ xs) = ≡-trans (go (f s x) xs) (cong (λ t → foldl g t xs) (p s x))

-- Two folds over the same objects are one fold.
_⊗_ : Algebra A S → Algebra A T → Algebra A (S × T)
a ⊗ b = algebra (start a , start b)
                (λ st x → next a (proj₁ st) x , next b (proj₂ st) x)

cata-⊗ : ∀ (a : Algebra A S) (b : Algebra A T) xs → cata (a ⊗ b) xs ≡ (cata a xs , cata b xs)
cata-⊗ a b = go (start a) (start b)
  where
    go : ∀ s t xs → foldl (next (a ⊗ b)) (s , t) xs
                    ≡ (foldl (next a) s xs , foldl (next b) t xs)
    go s t []       = refl
    go s t (x ∷ xs) = go (next a s x) (next b t x) xs

-- If two steps may be swapped, the order of the objects does not matter.
cata-↭ : ∀ (alg : Algebra A S)
       → (∀ s x y → next alg (next alg s x) y ≡ next alg (next alg s y) x)
       → ∀ {xs ys} → xs ↭ ys → cata alg xs ≡ cata alg ys
cata-↭ alg commutes p = go p (start alg)
  where
    go : ∀ {xs ys} → xs ↭ ys → ∀ s → foldl (next alg) s xs ≡ foldl (next alg) s ys
    go refl         s = refl
    go (prep x p)   s = go p (next alg s x)
    go (swap {ys = ys} x y p) s =
      ≡-trans (go p _) (cong (λ t → foldl (next alg) t ys) (commutes s x y))
    go (trans p q)  s = ≡-trans (go p s) (go q s)

------------------------------------------------------------------------
-- Commutative monoids are a special case
------------------------------------------------------------------------

module _ (R : Reducer) where
  open Reducer R
  open Reduce R

  summing : (A → State) → Algebra A State
  summing f = algebra ε (λ s x → s ∙ f x)

  cata-summing : ∀ (f : A → State) xs → cata (summing f) xs ≡ reduce f xs
  cata-summing f xs =
    ≡-trans (reduce-foldl (next (summing f)) (λ s → s) f (λ _ _ → refl) xs ε)
            (identityˡ _)

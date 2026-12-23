{-# OPTIONS --without-K --safe #-}

-- The monad of steps (`docs/Categories.md` §2): bags of weighted values, here
-- lists read up to order. Weights multiply and are never added together, since
-- `Σw²` is not a function of the merged weight.
module HEP.Category.Bag where

open import Data.List.Base using (List; []; _∷_; _++_; map; concatMap)
import Data.List.Properties as LP
open import Data.List.Relation.Binary.Permutation.Propositional
  using (_↭_; refl; prep; swap; ↭-reflexive; module PermutationReasoning)
  renaming (trans to trans↭)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties
  using (++⁺; ++⁺ˡ; shifts)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ; 1ℚ; _*_)
import Data.Rational.Properties as ℚP
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; subst₂)

open import HEP.Core.Reducer

private variable
  A X Y Z : Set

------------------------------------------------------------------------
-- Loops, up to order
------------------------------------------------------------------------

concatMap-[] : (xs : List X) → concatMap (λ _ → [] {A = A}) xs ≡ []
concatMap-[] []       = refl
concatMap-[] (_ ∷ xs) = concatMap-[] xs

concatMap-cong-↭ : {f g : X → List A} → (∀ x → f x ↭ g x) → ∀ xs → concatMap f xs ↭ concatMap g xs
concatMap-cong-↭ p []       = refl
concatMap-cong-↭ p (x ∷ xs) = ++⁺ (p x) (concatMap-cong-↭ p xs)

-- and in the list looped over.
concatMap⁺ : (f : X → List A) {xs ys : List X} → xs ↭ ys → concatMap f xs ↭ concatMap f ys
concatMap⁺ f refl         = refl
concatMap⁺ f (prep x p)   = ++⁺ˡ (f x) (concatMap⁺ f p)
concatMap⁺ f (swap x y p) =
  trans↭ (++⁺ˡ (f x) (++⁺ˡ (f y) (concatMap⁺ f p))) (shifts (f x) (f y))
concatMap⁺ f (trans↭ p q) = trans↭ (concatMap⁺ f p) (concatMap⁺ f q)

concatMap-++-↭ : (h t : X → List A) (xs : List X)
               → concatMap (λ x → h x ++ t x) xs ↭ concatMap h xs ++ concatMap t xs
concatMap-++-↭ h t []       = refl
concatMap-++-↭ h t (x ∷ xs) = begin
  (h x ++ t x) ++ concatMap (λ x → h x ++ t x) xs
    ↭⟨ ++⁺ˡ (h x ++ t x) (concatMap-++-↭ h t xs) ⟩
  (h x ++ t x) ++ concatMap h xs ++ concatMap t xs
    ≡⟨ LP.++-assoc (h x) (t x) _ ⟩
  h x ++ t x ++ concatMap h xs ++ concatMap t xs
    ↭⟨ ++⁺ˡ (h x) (shifts (t x) (concatMap h xs)) ⟩
  h x ++ concatMap h xs ++ t x ++ concatMap t xs
    ≡⟨ sym (LP.++-assoc (h x) (concatMap h xs) _) ⟩
  (h x ++ concatMap h xs) ++ t x ++ concatMap t xs ∎
  where open PermutationReasoning

-- Two independent loops may be swapped.
loops-swap : (f : X → Y → A) (xs : List X) (ys : List Y)
           → concatMap (λ x → map (f x) ys) xs
             ↭ concatMap (λ y → map (λ x → f x y) xs) ys
loops-swap f xs []       = ↭-reflexive (concatMap-[] xs)
loops-swap f xs (y ∷ ys) = begin
  concatMap (λ x → f x y ∷ map (f x) ys) xs
    ↭⟨ concatMap-++-↭ (λ x → f x y ∷ []) (λ x → map (f x) ys) xs ⟩
  concatMap (λ x → f x y ∷ []) xs ++ concatMap (λ x → map (f x) ys) xs
    ↭⟨ ++⁺ (↭-reflexive (single xs)) (loops-swap f xs ys) ⟩
  map (λ x → f x y) xs ++ concatMap (λ y → map (λ x → f x y) xs) ys ∎
  where
    open PermutationReasoning
    single : ∀ xs → concatMap (λ x → f x y ∷ []) xs ≡ map (λ x → f x y) xs
    single []       = refl
    single (x ∷ xs) = cong (f x y ∷_) (single xs)

------------------------------------------------------------------------
-- The monad
------------------------------------------------------------------------

M : Set → Set
M X = List (ℚ × X)

ret : X → M X
ret x = (1ℚ , x) ∷ []

scale : ℚ → M X → M X
scale w = map (λ (v , y) → (w * v , y))

infixl 1 _>>=_
_>>=_ : M X → (X → M Y) → M Y
m >>= k = concatMap (λ (w , x) → scale w (k x)) m

scale-1 : (m : M X) → scale 1ℚ m ≡ m
scale-1 []            = refl
scale-1 ((w , x) ∷ m) = cong₂ _∷_ (cong (_, x) (ℚP.*-identityˡ w)) (scale-1 m)

scale-scale : ∀ v w (m : M X) → scale v (scale w m) ≡ scale (v * w) m
scale-scale v w []            = refl
scale-scale v w ((u , x) ∷ m) =
  cong₂ _∷_ (cong (_, x) (sym (ℚP.*-assoc v w u))) (scale-scale v w m)

>>=-identityˡ : (x : X) (k : X → M Y) → (ret x >>= k) ≡ k x
>>=-identityˡ x k = trans (LP.++-identityʳ _) (scale-1 (k x))

>>=-identityʳ : (m : M X) → (m >>= ret) ≡ m
>>=-identityʳ []            = refl
>>=-identityʳ ((w , x) ∷ m) =
  cong₂ _∷_ (cong (_, x) (ℚP.*-identityʳ w)) (>>=-identityʳ m)

>>=-++ : (m n : M X) (k : X → M Y) → ((m ++ n) >>= k) ≡ (m >>= k) ++ (n >>= k)
>>=-++ m n k = LP.concatMap-++ _ m n

scale->>= : ∀ v (m : M X) (k : X → M Y) → (scale v m >>= k) ≡ scale v (m >>= k)
scale->>= v []            k = refl
scale->>= v ((w , x) ∷ m) k =
  trans (cong₂ _++_ (sym (scale-scale v w (k x))) (scale->>= v m k))
        (sym (LP.map-++ _ (scale w (k x)) (m >>= k)))

>>=-assoc : (m : M X) (k : X → M Y) (l : Y → M Z)
          → ((m >>= k) >>= l) ≡ (m >>= λ x → k x >>= l)
>>=-assoc []            k l = refl
>>=-assoc ((w , x) ∷ m) k l =
  trans (>>=-++ (scale w (k x)) (m >>= k) l)
        (cong₂ _++_ (scale->>= w (k x) l) (>>=-assoc m k l))

-- The monad is commutative: independent steps may run in either order.
private
  pairs : (m : M X) (n : M Y)
        → (m >>= λ x → n >>= λ y → ret (x , y))
          ≡ concatMap (λ (v , x) → map (λ (w , y) → (v * w , (x , y))) n) m
  pairs m n = LP.concatMap-cong (λ (v , x) → inner v x n) m
    where
      inner : ∀ v x (n : M _)
            → scale v (n >>= λ y → ret (x , y))
              ≡ map (λ (w , y) → (v * w , (x , y))) n
      inner v x []            = refl
      inner v x ((w , y) ∷ n) =
        cong₂ _∷_ (cong (λ z → (v * z , (x , y))) (ℚP.*-identityʳ w)) (inner v x n)

  pairs′ : (m : M X) (n : M Y)
         → (n >>= λ y → m >>= λ x → ret (x , y))
           ≡ concatMap (λ (w , y) → map (λ (v , x) → (v * w , (x , y))) m) n
  pairs′ m n = LP.concatMap-cong (λ (w , y) → inner w y m) n
    where
      inner : ∀ w y (m : M _)
            → scale w (m >>= λ x → ret (x , y))
              ≡ map (λ (v , x) → (v * w , (x , y))) m
      inner w y []            = refl
      inner w y ((v , x) ∷ m) =
        cong₂ _∷_ (cong (_, (x , y)) (trans (cong (w *_) (ℚP.*-identityʳ v))
                                            (ℚP.*-comm w v)))
                  (inner w y m)

>>=-comm : (m : M X) (n : M Y)
         → (m >>= λ x → n >>= λ y → ret (x , y))
           ↭ (n >>= λ y → m >>= λ x → ret (x , y))
>>=-comm m n =
  subst₂ _↭_ (sym (pairs m n)) (sym (pairs′ m n))
    (loops-swap (λ (v , x) (w , y) → (v * w , (x , y))) m n)

------------------------------------------------------------------------
-- Observations: the algebras of the monad are the reducers
------------------------------------------------------------------------

module Observe (R : Reducer) where
  open Reducer R
  open Reduce R

  observe : (X → State) → M X → State
  observe f = reduce (λ (w , x) → act w (f x))

  private
    act-reduce : ∀ w (g : A → State) xs
               → act w (reduce g xs) ≡ reduce (λ x → act w (g x)) xs
    act-reduce w g []       = act-ε w
    act-reduce w g (x ∷ xs) =
      trans (act-∙ w _ _) (cong (act w (g x) ∙_) (act-reduce w g xs))

  observe-ret : (f : X → State) (x : X) → observe f (ret x) ≡ f x
  observe-ret f x = trans (identityʳ _) (act-one (f x))

  -- Observing after a step is observing the pulled-back observable.
  observe->>= : (f : Y → State) (m : M X) (k : X → M Y)
              → observe f (m >>= k) ≡ observe (λ x → observe f (k x)) m
  observe->>= f m k =
    trans (reduce-concatMap _ _ m) (reduce-cong (λ (w , x) → one w (k x)) m)
    where
      one : ∀ w (n : M _) → reduce (λ (v , y) → act v (f y)) (scale w n)
                            ≡ act w (observe f n)
      one w n =
        trans (reduce-map _ _ n)
          (trans (reduce-cong (λ (v , y) → sym (act-act w v (f y))) n)
                 (sym (act-reduce w _ n)))

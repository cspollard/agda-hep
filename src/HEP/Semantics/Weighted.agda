{-# OPTIONS --without-K --safe #-}

-- The monad of weighted lists: what a step gives. A step writes a channel path
-- and a weight beside each value. Composition joins paths and multiplies
-- weights.
--
-- The monad is a `KleisliTriple` of agda-categories on `Sets`. Ours is this one:
-- neither library has a writer over a list monad with its laws.
-- `HEP.Category.Bag` has the laws for weights alone, without paths.
module HEP.Semantics.Weighted where

open import Data.List.Base using (List; []; _∷_; [_]; _++_; map; concatMap)
import Data.List.Properties as LP
open import Data.Product.Base using (_×_; _,_; map₁)
open import Data.Rational.Base using (ℚ; 1ℚ; _*_)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
open import Function.Base using (_∘_)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)

open import Categories.Category.Instance.Sets using (Sets)
open import Categories.Monad.Construction.Kleisli using (KleisliTriple)

private variable
  A B C : Set

-- A channel path, outermost first, and a weight.
W : Set
W = List String × ℚ

infixl 7 _·_
_·_ : W → W → W
(p , v) · (q , w) = p ++ q , v * w

𝟏 : W
𝟏 = [] , 1ℚ

·-assoc : ∀ u v w → (u · v) · w ≡ u · (v · w)
·-assoc (p , x) (q , y) (r , z) = cong₂ _,_ (LP.++-assoc p q r) (ℚP.*-assoc x y z)

·-identityˡ : ∀ w → 𝟏 · w ≡ w
·-identityˡ (p , x) = cong (p ,_) (ℚP.*-identityˡ x)

·-identityʳ : ∀ w → w · 𝟏 ≡ w
·-identityʳ (p , x) = cong₂ _,_ (LP.++-identityʳ p) (ℚP.*-identityʳ x)

Weighted : Set → Set
Weighted A = List (W × A)

stamp : W → Weighted A → Weighted A
stamp w = map (map₁ (w ·_))

extend : (A → Weighted B) → Weighted A → Weighted B
extend f = concatMap λ (w , a) → stamp w (f a)

private
  stamp-stamp : ∀ u v (m : Weighted A) → stamp u (stamp v m) ≡ stamp (u · v) m
  stamp-stamp u v m = trans (sym (LP.map-∘ m))
                            (LP.map-cong (λ (w , a) → cong (_, a) (sym (·-assoc u v w))) m)

  stamp-𝟏 : (m : Weighted A) → stamp 𝟏 m ≡ m
  stamp-𝟏 m = trans (LP.map-cong (λ (w , a) → cong (_, a) (·-identityˡ w)) m) (LP.map-id m)

  extend-stamp : (f : A → Weighted B) → ∀ w m → extend f (stamp w m) ≡ stamp w (extend f m)
  extend-stamp f w m = trans (LP.concatMap-map _ _ m)
    (trans (LP.concatMap-cong (λ (v , a) → sym (stamp-stamp w v (f a))) m)
           (sym (LP.map-concatMap _ _ m)))

extend-extend : (f : A → Weighted B) (g : B → Weighted C)
              → ∀ m → extend (extend g ∘ f) m ≡ extend g (extend f m)
extend-extend f g []            = refl
extend-extend f g ((w , a) ∷ m) =
  trans (cong₂ _++_ (sym (extend-stamp g w (f a))) (extend-extend f g m))
        (sym (LP.concatMap-++ _ (stamp w (f a)) (extend f m)))

extend-unit : (m : Weighted A) → extend (λ a → [ 𝟏 , a ]) m ≡ m
extend-unit m =
  trans (LP.concatMap-cong (λ (w , a) → cong (λ v → [ v , a ]) (·-identityʳ w)) m)
        (LP.concatMap-pure m)

weighted : KleisliTriple (Sets 0ℓ)
weighted = record
  { F₀ = Weighted ; unit = λ a → [ 𝟏 , a ] ; extend = extend
  ; identityʳ = λ {_} {_} {f} a → trans (LP.++-identityʳ _) (stamp-𝟏 (f a))
  ; identityˡ = extend-unit
  ; assoc = λ {_} {_} {_} {f} {g} m → extend-extend f g m
  ; sym-assoc = λ {_} {_} {_} {f} {g} m → sym (extend-extend f g m)
  ; extend-≈ = λ p → LP.concatMap-cong (λ (w , a) → cong (stamp w) (p a)) }

-- One entry, extended.
extend-one : (f : A → Weighted B) (a : A) → extend f [ 𝟏 , a ] ≡ f a
extend-one f a = trans (LP.++-identityʳ _) (stamp-𝟏 (f a))

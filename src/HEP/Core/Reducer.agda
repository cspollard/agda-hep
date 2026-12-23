{-# OPTIONS --without-K --safe #-}

-- Reducers: what an analysis sums its data into.
--
-- A reducer is a commutative monoid of states together with an action of the
-- weights on it. The data are a bag, so reducing them is the homomorphism out
-- of the free commutative monoid: it commutes with splitting the data into
-- chunks and does not depend on their order. Both facts are proved here, once
-- for every reducer.
module HEP.Core.Reducer where

open import Algebra.Bundles using (CommutativeMonoid)
import Algebra.Properties.CommutativeSemigroup as CSemigroup
open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Base using (List; []; _∷_; _++_; foldr; foldl; map; concatMap; filterᵇ)
open import Data.List.Relation.Binary.Permutation.Propositional
  using (_↭_; refl; prep; swap; trans)
open import Data.Nat.Base as ℕ using (ℕ)
import Data.Nat.Properties as ℕP
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_)
import Data.Rational.Properties as ℚP
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; cong; cong₂; isEquivalence)
  renaming (trans to ≡-trans)

open import HEP.Category.Fold
  using (BinMoments; mkMoments; NumOps; addMoments; scaleMoments; emptyMoments; sumw; sumwx)

record Reducer : Set₁ where
  infixr 5 _∙_
  field
    State     : Set
    ε         : State
    _∙_       : State → State → State
    act       : ℚ → State → State
    assoc     : ∀ a b c → (a ∙ b) ∙ c ≡ a ∙ (b ∙ c)
    identityˡ : ∀ a → ε ∙ a ≡ a
    comm      : ∀ a b → a ∙ b ≡ b ∙ a
    -- The weights act by monoid homomorphisms.
    act-∙     : ∀ w a b → act w (a ∙ b) ≡ act w a ∙ act w b
    act-ε     : ∀ w → act w ε ≡ ε
    act-one   : ∀ a → act 1ℚ a ≡ a
    act-act   : ∀ v w a → act v (act w a) ≡ act (v * w) a

module Reduce (R : Reducer) where
  open Reducer R

  identityʳ : ∀ a → a ∙ ε ≡ a
  identityʳ a = ≡-trans (comm a ε) (identityˡ a)

  reduce : ∀ {A : Set} → (A → State) → List A → State
  reduce f = foldr (λ x s → f x ∙ s) ε

  -- Chunked and distributed execution: reduce the parts, then combine.
  reduce-++ : ∀ {A : Set} (f : A → State) xs ys
            → reduce f (xs ++ ys) ≡ reduce f xs ∙ reduce f ys
  reduce-++ f []       ys = sym (identityˡ _)
  reduce-++ f (x ∷ xs) ys =
    ≡-trans (cong (f x ∙_) (reduce-++ f xs ys)) (sym (assoc (f x) _ _))

  private
    exchange : ∀ x y z → x ∙ (y ∙ z) ≡ y ∙ (x ∙ z)
    exchange x y z =
      ≡-trans (sym (assoc x y z))
        (≡-trans (cong (_∙ z) (comm x y)) (assoc y x z))

  -- The order of the data does not matter.
  reduce-↭ : ∀ {A : Set} (f : A → State) {xs ys} → xs ↭ ys → reduce f xs ≡ reduce f ys
  reduce-↭ f refl        = refl
  reduce-↭ f (prep x p)  = cong (f x ∙_) (reduce-↭ f p)
  reduce-↭ f (swap {ys = ys} x y p) =
    ≡-trans (cong (λ s → f x ∙ (f y ∙ s)) (reduce-↭ f p))
            (exchange (f x) (f y) (reduce f ys))
  reduce-↭ f (trans p q) = ≡-trans (reduce-↭ f p) (reduce-↭ f q)

  -- A reduction over nested data is a reduction of reductions.
  reduce-concatMap : ∀ {A B : Set} (f : B → State) (g : A → List B) xs
                   → reduce f (concatMap g xs) ≡ reduce (λ x → reduce f (g x)) xs
  reduce-concatMap f g []       = refl
  reduce-concatMap f g (x ∷ xs) =
    ≡-trans (reduce-++ f (g x) (concatMap g xs))
            (cong (reduce f (g x) ∙_) (reduce-concatMap f g xs))

  reduce-map : ∀ {A B : Set} (f : B → State) (g : A → B) xs
             → reduce f (map g xs) ≡ reduce (λ x → f (g x)) xs
  reduce-map f g []       = refl
  reduce-map f g (x ∷ xs) = cong (f (g x) ∙_) (reduce-map f g xs)

  reduce-zero : ∀ {A : Set} {f : A → State} → (∀ x → f x ≡ ε)
              → ∀ xs → reduce f xs ≡ ε
  reduce-zero p []       = refl
  reduce-zero p (x ∷ xs) = ≡-trans (cong₂ _∙_ (p x) (reduce-zero p xs)) (identityˡ ε)

  -- Two sums over the same data are one sum.
  reduce-∙ : ∀ {A : Set} (f g : A → State) xs
           → reduce (λ x → f x ∙ g x) xs ≡ reduce f xs ∙ reduce g xs
  reduce-∙ f g []       = sym (identityˡ ε)
  reduce-∙ f g (x ∷ xs) =
    ≡-trans (cong ((f x ∙ g x) ∙_) (reduce-∙ f g xs))
      (≡-trans (assoc (f x) _ _)
        (≡-trans (cong (f x ∙_) (exchange (g x) (reduce f xs) (reduce g xs)))
                 (sym (assoc (f x) _ _))))

  -- A loop that adds `g x` at each step has added the reduction of `g`.
  reduce-foldl : ∀ {A O : Set} (step : O → A → O) (read : O → State) (g : A → State)
               → (∀ o x → read (step o x) ≡ read o ∙ g x)
               → ∀ xs o → read (foldl step o xs) ≡ read o ∙ reduce g xs
  reduce-foldl step read g p []       o = sym (identityʳ (read o))
  reduce-foldl step read g p (x ∷ xs) o =
    ≡-trans (reduce-foldl step read g p xs (step o x))
      (≡-trans (cong (_∙ reduce g xs) (p o x)) (assoc (read o) (g x) _))

  -- A homomorphism of reducers commutes with reduction.
  reduce-hom : ∀ {A : Set} {S′ : Set} (_⊕_ : S′ → S′ → S′) (e : S′) (h : State → S′)
             → h ε ≡ e → (∀ a b → h (a ∙ b) ≡ h a ⊕ h b) → (f : A → State)
             → ∀ xs → h (reduce f xs) ≡ foldr (λ x s → h (f x) ⊕ s) e xs
  reduce-hom _⊕_ e h z m f []       = z
  reduce-hom _⊕_ e h z m f (x ∷ xs) =
    ≡-trans (m (f x) (reduce f xs)) (cong (h (f x) ⊕_) (reduce-hom _⊕_ e h z m f xs))

  -- Sums over two collections may be taken in either order.
  reduce-swap : ∀ {A B : Set} (f : A → B → State) xs ys
              → reduce (λ x → reduce (f x) ys) xs
                ≡ reduce (λ y → reduce (λ x → f x y) xs) ys
  reduce-swap f []       ys = sym (reduce-zero (λ _ → refl) ys)
  reduce-swap f (x ∷ xs) ys =
    ≡-trans (cong (reduce (f x) ys ∙_) (reduce-swap f xs ys))
            (sym (reduce-∙ (f x) (λ y → reduce (λ x′ → f x′ y) xs) ys))

  -- If only one element of a duplicate-free list contributes, that is the sum.
  reduce-only : ∀ {A : Set} (g : A → State) {x xs} → Unique xs → x ∈ xs
              → (∀ y → y ∈ xs → y ≢ x → g y ≡ ε) → reduce g xs ≡ g x
  reduce-only g {x} (fresh ∷ u) (here refl) none =
    ≡-trans (cong (g x ∙_) (zeroes _ (λ y m → none y (there m)) fresh)) (identityʳ _)
    where
      zeroes : ∀ ys → (∀ y → y ∈ ys → y ≢ x → g y ≡ ε) → All (x ≢_) ys
             → reduce g ys ≡ ε
      zeroes [] _ [] = refl
      zeroes (y ∷ ys) z (d ∷ ds) =
        ≡-trans (cong₂ _∙_ (z y (here refl) (λ e → d (sym e)))
                           (zeroes ys (λ y′ m → z y′ (there m)) ds))
                (identityˡ ε)
  reduce-only g {x} (fresh ∷ u) (there {x = y} m) none =
    ≡-trans (cong₂ _∙_ (none y (here refl) (All.lookup fresh m))
                       (reduce-only g u m (λ y′ m′ → none y′ (there m′))))
            (identityˡ _)

  -- Data that contribute nothing can be dropped.
  reduce-filter : ∀ {A : Set} (f : A → State) (keep : A → Bool)
                → (∀ x → keep x ≡ false → f x ≡ ε)
                → ∀ xs → reduce f xs ≡ reduce f (filterᵇ keep xs)
  reduce-filter f keep z []       = refl
  reduce-filter f keep z (x ∷ xs) with keep x in eq
  ... | true  = cong (f x ∙_) (reduce-filter f keep z xs)
  ... | false =
    ≡-trans (cong₂ _∙_ (z x eq) (reduce-filter f keep z xs)) (identityˡ _)

  reduce-cong : ∀ {A : Set} {f g : A → State} → (∀ x → f x ≡ g x)
              → ∀ xs → reduce f xs ≡ reduce g xs
  reduce-cong p []       = refl
  reduce-cong p (x ∷ xs) = cong₂ _∙_ (p x) (reduce-cong p xs)

  -- The same laws, packaged as the usual structure.
  commutativeMonoid : CommutativeMonoid 0ℓ 0ℓ
  commutativeMonoid = record
    { Carrier = State
    ; _≈_     = _≡_
    ; _∙_     = _∙_
    ; ε       = ε
    ; isCommutativeMonoid = record
      { isMonoid = record
        { isSemigroup = record
          { isMagma = record { isEquivalence = isEquivalence ; ∙-cong = cong₂ _∙_ }
          ; assoc   = assoc
          }
        ; identity = identityˡ , identityʳ
        }
      ; comm = comm
      }
    }
    where open import Data.Product.Base using (_,_)

------------------------------------------------------------------------
-- Plain weighted sums
------------------------------------------------------------------------

sumℚ : Reducer
sumℚ = record
  { State = ℚ ; ε = 0ℚ ; _∙_ = _+_ ; act = _*_
  ; assoc = ℚP.+-assoc ; identityˡ = ℚP.+-identityˡ ; comm = ℚP.+-comm
  ; act-∙ = ℚP.*-distribˡ-+ ; act-ε = ℚP.*-zeroʳ ; act-one = ℚP.*-identityˡ
  ; act-act = λ v w a → sym (ℚP.*-assoc v w a)
  }

------------------------------------------------------------------------
-- Histogram bins: the moments `(Σw, Σw², Σwx)`
------------------------------------------------------------------------

ℚOps : NumOps ℚ
ℚOps = record { zero# = 0ℚ ; one# = 1ℚ ; _+W_ = _+_ ; _*W_ = _*_ }

open BinMoments

private
  cong₃ : ∀ {A B C D : Set} (f : A → B → C → D) {a a′ b b′ c c′}
        → a ≡ a′ → b ≡ b′ → c ≡ c′ → f a b c ≡ f a′ b′ c′
  cong₃ f refl refl refl = refl

  open CSemigroup
    (CommutativeMonoid.commutativeSemigroup ℚP.*-1-commutativeMonoid)
    using (interchange)

  -- `(v v) ((w w) a) ≡ ((v w) (v w)) a`
  squares : ∀ v w a → (v * v) * ((w * w) * a) ≡ ((v * w) * (v * w)) * a
  squares v w a =
    ≡-trans (sym (ℚP.*-assoc (v * v) (w * w) a)) (cong (_* a) (interchange v v w w))

momentsR : Reducer
momentsR = record
  { State = BinMoments ℚ
  ; ε     = emptyMoments ℚOps
  ; _∙_   = addMoments ℚOps
  -- Scaling every weight by `s` scales `Σw²` by `s²`.
  ; act   = scaleMoments ℚOps
  ; assoc = λ a b c → cong₃ mkMoments
      (ℚP.+-assoc (sumw a) (sumw b) (sumw c))
      (ℚP.+-assoc (sumw2 a) (sumw2 b) (sumw2 c))
      (ℚP.+-assoc (sumwx a) (sumwx b) (sumwx c))
  ; identityˡ = λ a → cong₃ mkMoments
      (ℚP.+-identityˡ (sumw a)) (ℚP.+-identityˡ (sumw2 a)) (ℚP.+-identityˡ (sumwx a))
  ; comm = λ a b → cong₃ mkMoments
      (ℚP.+-comm (sumw a) (sumw b))
      (ℚP.+-comm (sumw2 a) (sumw2 b))
      (ℚP.+-comm (sumwx a) (sumwx b))
  ; act-∙ = λ s a b → cong₃ mkMoments
      (ℚP.*-distribˡ-+ s (sumw a) (sumw b))
      (ℚP.*-distribˡ-+ (s * s) (sumw2 a) (sumw2 b))
      (ℚP.*-distribˡ-+ s (sumwx a) (sumwx b))
  ; act-ε = λ s → cong₃ mkMoments (ℚP.*-zeroʳ s) (ℚP.*-zeroʳ (s * s)) (ℚP.*-zeroʳ s)
  ; act-one = λ a → cong₃ mkMoments
      (ℚP.*-identityˡ (sumw a)) (ℚP.*-identityˡ (sumw2 a)) (ℚP.*-identityˡ (sumwx a))
  ; act-act = λ v w a → cong₃ mkMoments
      (sym (ℚP.*-assoc v w (sumw a)))
      (squares v w (sumw2 a))
      (sym (ℚP.*-assoc v w (sumwx a)))
  }

-- What is kept of one event's total in a bin, `y`: `(y, y², Σwx)`. The fills'
-- own squares are discarded.
endBin : BinMoments ℚ → BinMoments ℚ
endBin y = mkMoments (sumw y) (sumw y * sumw y) (sumwx y)

------------------------------------------------------------------------
-- Cut counts: `(passN, failN, passW, failW)`
------------------------------------------------------------------------

record Counts : Set where
  constructor mkCounts
  field
    nPass nFail : ℕ
    wPass wFail : ℚ

open Counts public

private
  cong₄ : ∀ {A B C D E : Set} (f : A → B → C → D → E) {a a′ b b′ c c′ d d′}
        → a ≡ a′ → b ≡ b′ → c ≡ c′ → d ≡ d′ → f a b c d ≡ f a′ b′ c′ d′
  cong₄ f refl refl refl refl = refl

-- The raw event numbers ignore weights; the weighted ones are scaled.
countsR : Reducer
countsR = record
  { State = Counts
  ; ε     = mkCounts 0 0 0ℚ 0ℚ
  ; _∙_   = λ a b → mkCounts (nPass a ℕ.+ nPass b) (nFail a ℕ.+ nFail b)
                             (wPass a + wPass b) (wFail a + wFail b)
  ; act   = λ s a → mkCounts (nPass a) (nFail a) (s * wPass a) (s * wFail a)
  ; assoc = λ a b c → cong₄ mkCounts
      (ℕP.+-assoc (nPass a) (nPass b) (nPass c))
      (ℕP.+-assoc (nFail a) (nFail b) (nFail c))
      (ℚP.+-assoc (wPass a) (wPass b) (wPass c))
      (ℚP.+-assoc (wFail a) (wFail b) (wFail c))
  ; identityˡ = λ a → cong₄ mkCounts refl refl
      (ℚP.+-identityˡ (wPass a)) (ℚP.+-identityˡ (wFail a))
  ; comm = λ a b → cong₄ mkCounts
      (ℕP.+-comm (nPass a) (nPass b))
      (ℕP.+-comm (nFail a) (nFail b))
      (ℚP.+-comm (wPass a) (wPass b))
      (ℚP.+-comm (wFail a) (wFail b))
  ; act-∙ = λ s a b → cong₄ mkCounts refl refl
      (ℚP.*-distribˡ-+ s (wPass a) (wPass b))
      (ℚP.*-distribˡ-+ s (wFail a) (wFail b))
  ; act-ε = λ s → cong₄ mkCounts refl refl (ℚP.*-zeroʳ s) (ℚP.*-zeroʳ s)
  ; act-one = λ a → cong₄ mkCounts refl refl
      (ℚP.*-identityˡ (wPass a)) (ℚP.*-identityˡ (wFail a))
  ; act-act = λ v w a → cong₄ mkCounts refl refl
      (sym (ℚP.*-assoc v w (wPass a))) (sym (ℚP.*-assoc v w (wFail a)))
  }

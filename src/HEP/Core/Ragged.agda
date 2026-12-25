{-# OPTIONS --without-K --safe #-}

-- Collections as ragged arrays: one flat array per field, and offsets saying
-- which part of them each event owns. This is how the kernels receive them.
module HEP.Core.Ragged where

open import Data.Bool.Base using (Bool; if_then_else_)
open import Data.List.Base
  using (List; []; _∷_; _++_; map; concat; take; length; applyUpTo)
open import Data.List.Properties using (length-++; ++-identityʳ; map-applyUpTo)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _⊓_)
open import Data.Nat.Properties using ([m+n]∸[m+o]≡n∸o; +-assoc; m+n∸m≡n; ⊓-comm; ∸-distribʳ-⊓)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ)
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)

open import HEP.DSL.Types

-- The indices `lo, lo+1, …, hi-1`.
range : ℕ → ℕ → List ℕ
range lo hi = applyUpTo (lo +_) (hi ∸ lo)

-- Object `j` of a collection whose field arrays are looked up by name.
objectAt : ∀ fs → (String → ℕ → ℚ) → (String → ℕ → Bool) → ℕ → ORow fs
objectAt []                nums bools j = []
objectAt ((n , num)  ∷ fs) nums bools j = nums n j ∷ objectAt fs nums bools j
objectAt ((n , bool) ∷ fs) nums bools j = bools n j ∷ objectAt fs nums bools j

-- The first `m` of a range of indices is a range.
range-take : ∀ m lo hi → take m (range lo hi) ≡ range lo (hi ⊓ (lo + m))
range-take m lo hi =
  trans (take-applyUpTo (lo +_) m (hi ∸ lo))
        (cong (applyUpTo (lo +_)) (trans (sym (cong (_⊓ (hi ∸ lo)) (m+n∸m≡n lo m)))
          (trans (⊓-comm (lo + m ∸ lo) (hi ∸ lo)) (sym (∸-distribʳ-⊓ lo hi (lo + m))))))
  where
    take-applyUpTo : ∀ {A : Set} (f : ℕ → A) m n → take m (applyUpTo f n) ≡ applyUpTo f (m ⊓ n)
    take-applyUpTo f zero    n       = refl
    take-applyUpTo f (suc m) zero    = refl
    take-applyUpTo f (suc m) (suc n) = cong (f 0 ∷_) (take-applyUpTo (λ k → f (suc k)) m n)

------------------------------------------------------------------------
-- Rows read from columns looked up by name
------------------------------------------------------------------------

scalarsFrom : (String → ℚ) → (String → Bool) → ∀ Γ → Row (scalars Γ)
scalarsFrom nums bools []                        = []
scalarsFrom nums bools (column n (val num)  ∷ Γ) = nums n ∷ scalarsFrom nums bools Γ
scalarsFrom nums bools (column n (val bool) ∷ Γ) = bools n ∷ scalarsFrom nums bools Γ
scalarsFrom nums bools (column _ (objs _ _)   ∷ Γ) = scalarsFrom nums bools Γ

-- What the body of a `sum` reads: object fields by `ons`/`obools`, event
-- columns by `nums`/`bools`.
innerFrom : (ons : String → ℚ) (obools : String → Bool)
            (nums : String → ℚ) (bools : String → Bool)
          → ∀ fs Γ → Row (inner fs Γ)
innerFrom ons obools nums bools []                Γ = scalarsFrom nums bools Γ
innerFrom ons obools nums bools ((n , num)  ∷ fs) Γ = ons n ∷ innerFrom ons obools nums bools fs Γ
innerFrom ons obools nums bools ((n , bool) ∷ fs) Γ = obools n ∷ innerFrom ons obools nums bools fs Γ

-- A row agrees with columns looked up by name.
record Agrees {Γ} (nums : String → ℚ) (bools : String → Bool) (r : Row Γ) : Set where
  field
    agreeNum  : ∀ (c : Ref Γ (val num)) → nums (refName c) ≡ lookupRow r c
    agreeBool : ∀ (c : Ref Γ (val bool)) → bools (refName c) ≡ lookupRow r c

open Agrees

private
  drop-head : ∀ {Γ c x nums bools} {r : Row Γ}
            → Agrees {c ∷ Γ} nums bools (x ∷ r) → Agrees nums bools r
  drop-head a = record
    { agreeNum  = λ c → agreeNum a (there c)
    ; agreeBool = λ c → agreeBool a (there c)
    }

scalarRow-from : ∀ {nums bools} Γ (r : Row Γ) → Agrees nums bools r
               → scalarRow Γ r ≡ scalarsFrom nums bools Γ
scalarRow-from []                        []      a = refl
scalarRow-from (column n (val num)  ∷ Γ) (x ∷ r) a =
  cong₂ _∷_ (sym (agreeNum a here)) (scalarRow-from Γ r (drop-head a))
scalarRow-from (column n (val bool) ∷ Γ) (x ∷ r) a =
  cong₂ _∷_ (sym (agreeBool a here)) (scalarRow-from Γ r (drop-head a))
scalarRow-from (column n (objs _ _)   ∷ Γ) (x ∷ r) a = scalarRow-from Γ r (drop-head a)

innerRow-from : ∀ {nums bools} fs {Γ} (ons : String → ℕ → ℚ) obools j (r : Row Γ)
              → Agrees nums bools r
              → innerRow (objectAt fs ons obools j) r
                ≡ innerFrom (λ n → ons n j) (λ n → obools n j) nums bools fs Γ
innerRow-from []                {Γ} ons obools j r a = scalarRow-from Γ r a
innerRow-from ((n , num)  ∷ fs)     ons obools j r a =
  cong (_ ∷_) (innerRow-from fs ons obools j r a)
innerRow-from ((n , bool) ∷ fs)     ons obools j r a =
  cong (_ ∷_) (innerRow-from fs ons obools j r a)

private
  lookup-scalarsNum : ∀ nums bools Γ (c : Ref (scalars Γ) (val num))
                    → lookupRow (scalarsFrom nums bools Γ) c ≡ nums (refName c)
  lookup-scalarsNum nums bools (column n (val num)  ∷ Γ) here      = refl
  lookup-scalarsNum nums bools (column n (val num)  ∷ Γ) (there c) =
    lookup-scalarsNum nums bools Γ c
  lookup-scalarsNum nums bools (column n (val bool) ∷ Γ) (there c) =
    lookup-scalarsNum nums bools Γ c
  lookup-scalarsNum nums bools (column _ (objs _ _)   ∷ Γ) c         =
    lookup-scalarsNum nums bools Γ c

  lookup-scalarsBool : ∀ nums bools Γ (c : Ref (scalars Γ) (val bool))
                     → lookupRow (scalarsFrom nums bools Γ) c ≡ bools (refName c)
  lookup-scalarsBool nums bools (column n (val bool) ∷ Γ) here      = refl
  lookup-scalarsBool nums bools (column n (val bool) ∷ Γ) (there c) =
    lookup-scalarsBool nums bools Γ c
  lookup-scalarsBool nums bools (column n (val num)  ∷ Γ) (there c) =
    lookup-scalarsBool nums bools Γ c
  lookup-scalarsBool nums bools (column _ (objs _ _)   ∷ Γ) c         =
    lookup-scalarsBool nums bools Γ c

lookup-innerNum : ∀ ons obools nums bools fs Γ (c : Ref (inner fs Γ) (val num))
                → lookupRow (innerFrom ons obools nums bools fs Γ) c
                  ≡ (if ofObject fs c then ons (refName c) else nums (refName c))
lookup-innerNum ons obools nums bools []                Γ c = lookup-scalarsNum nums bools Γ c
lookup-innerNum ons obools nums bools ((n , num)  ∷ fs) Γ here = refl
lookup-innerNum ons obools nums bools ((n , num)  ∷ fs) Γ (there c) =
  lookup-innerNum ons obools nums bools fs Γ c
lookup-innerNum ons obools nums bools ((n , bool) ∷ fs) Γ (there c) =
  lookup-innerNum ons obools nums bools fs Γ c

lookup-innerBool : ∀ ons obools nums bools fs Γ (c : Ref (inner fs Γ) (val bool))
                 → lookupRow (innerFrom ons obools nums bools fs Γ) c
                   ≡ (if ofObject fs c then obools (refName c) else bools (refName c))
lookup-innerBool ons obools nums bools []                Γ c = lookup-scalarsBool nums bools Γ c
lookup-innerBool ons obools nums bools ((n , bool) ∷ fs) Γ here = refl
lookup-innerBool ons obools nums bools ((n , bool) ∷ fs) Γ (there c) =
  lookup-innerBool ons obools nums bools fs Γ c
lookup-innerBool ons obools nums bools ((n , num)  ∷ fs) Γ (there c) =
  lookup-innerBool ons obools nums bools fs Γ c

------------------------------------------------------------------------
-- The body of an `each`
------------------------------------------------------------------------

-- The event row the columns hold. Collections are left empty: the body does
-- not read them.
eventRow : (nums : String → ℚ) (bools : String → Bool) → ∀ Γ → Row Γ
eventRow nums bools []                        = []
eventRow nums bools (column n (val num)  ∷ Γ) = nums n ∷ eventRow nums bools Γ
eventRow nums bools (column n (val bool) ∷ Γ) = bools n ∷ eventRow nums bools Γ
eventRow nums bools (column _ (objs _ _)   ∷ Γ) = firsts _ [] ∷ eventRow nums bools Γ

private
  eventRow-num : ∀ nums bools Γ (c : Ref Γ (val num))
               → nums (refName c) ≡ lookupRow (eventRow nums bools Γ) c
  eventRow-num nums bools (column n (val num)  ∷ Γ) here      = refl
  eventRow-num nums bools (column n (val num)  ∷ Γ) (there c) = eventRow-num nums bools Γ c
  eventRow-num nums bools (column n (val bool) ∷ Γ) (there c) = eventRow-num nums bools Γ c
  eventRow-num nums bools (column _ (objs _ _)   ∷ Γ) (there c) = eventRow-num nums bools Γ c

  eventRow-bool : ∀ nums bools Γ (c : Ref Γ (val bool))
                → bools (refName c) ≡ lookupRow (eventRow nums bools Γ) c
  eventRow-bool nums bools (column n (val bool) ∷ Γ) here      = refl
  eventRow-bool nums bools (column n (val bool) ∷ Γ) (there c) = eventRow-bool nums bools Γ c
  eventRow-bool nums bools (column n (val num)  ∷ Γ) (there c) = eventRow-bool nums bools Γ c
  eventRow-bool nums bools (column _ (objs _ _)   ∷ Γ) (there c) = eventRow-bool nums bools Γ c

eventRow-agrees : ∀ nums bools Γ → Agrees nums bools (eventRow nums bools Γ)
eventRow-agrees nums bools Γ = record
  { agreeNum  = eventRow-num nums bools Γ
  ; agreeBool = eventRow-bool nums bools Γ
  }

-- Only the scalar columns of the event matter to the body.
innerRow-bound : ∀ {nums bools Γ vs} fs (o : ORow fs) (b : ORow vs) (r : Row Γ)
               → Agrees nums bools r
               → innerRow o (bindRow b r) ≡ innerRow o (bindRow b (eventRow nums bools Γ))
innerRow-bound {nums} {bools} {Γ} []       [] []      r a =
  trans (scalarRow-from Γ r a)
        (sym (scalarRow-from Γ (eventRow nums bools Γ) (eventRow-agrees nums bools Γ)))
innerRow-bound []       [] (x ∷ b) r a = cong (x ∷_) (innerRow-bound [] [] b r a)
innerRow-bound (_ ∷ fs) (x ∷ o) b   r a = cong (x ∷_) (innerRow-bound fs o b r a)

------------------------------------------------------------------------
-- Flattening, and getting the lists back
------------------------------------------------------------------------

private
  variable
    A : Set

nthOr : A → List A → ℕ → A
nthOr d []       _       = d
nthOr d (x ∷ _)  zero    = x
nthOr d (_ ∷ xs) (suc n) = nthOr d xs n

nthOr-map : ∀ {B : Set} (f : A → B) d xs j → nthOr (f d) (map f xs) j ≡ f (nthOr d xs j)
nthOr-map f d []       j       = refl
nthOr-map f d (x ∷ xs) zero    = refl
nthOr-map f d (x ∷ xs) (suc j) = nthOr-map f d xs j

-- Where event `i`'s objects start in the flattened array.
offset : List (List A) → ℕ → ℕ
offset xss i = length (concat (take i xss))

private
  offset-∷ : ∀ (xs : List A) xss i → offset (xs ∷ xss) (suc i) ≡ length xs + offset xss i
  offset-∷ xs xss i = length-++ xs

  prefix : ∀ (d : A) xs ys → applyUpTo (nthOr d (xs ++ ys)) (length xs) ≡ xs
  prefix d []       ys = refl
  prefix d (x ∷ xs) ys = cong (x ∷_) (prefix d xs ys)

  skip : ∀ (d : A) xs ys j → nthOr d (xs ++ ys) (length xs + j) ≡ nthOr d ys j
  skip d []       ys j = refl
  skip d (x ∷ xs) ys j = skip d xs ys j

  applyUpTo-cong : ∀ {f g : ℕ → A} → (∀ k → f k ≡ g k) → ∀ n → applyUpTo f n ≡ applyUpTo g n
  applyUpTo-cong p zero    = refl
  applyUpTo-cong p (suc n) = cong₂ _∷_ (p 0) (applyUpTo-cong (λ k → p (suc k)) n)

-- Reading the flat array over event `i`'s offsets gives event `i`'s list back.
slice-flat : ∀ (d : A) xss i
           → map (nthOr d (concat xss)) (range (offset xss i) (offset xss (suc i)))
             ≡ nthOr [] xss i
slice-flat d xss i =
  trans (map-applyUpTo (offset xss i +_) (nthOr d (concat xss)) (offset xss (suc i) ∸ offset xss i))
        (go xss i)
  where
    go : ∀ xss i → applyUpTo (λ k → nthOr d (concat xss) (offset xss i + k))
                     (offset xss (suc i) ∸ offset xss i)
                   ≡ nthOr [] xss i
    go []         zero    = refl
    go []         (suc i) = refl
    go (xs ∷ xss) zero rewrite ++-identityʳ xs = prefix d xs (concat xss)
    go (xs ∷ xss) (suc i)
      rewrite offset-∷ xs xss i | offset-∷ xs xss (suc i)
            | [m+n]∸[m+o]≡n∸o (length xs) (offset xss (suc i)) (offset xss i) =
      trans (applyUpTo-cong
               (λ k → trans (cong (nthOr d (xs ++ concat xss))
                                  (+-assoc (length xs) (offset xss i) k))
                            (skip d xs (concat xss) (offset xss i + k)))
               (offset xss (suc i) ∸ offset xss i))
            (go xss i)

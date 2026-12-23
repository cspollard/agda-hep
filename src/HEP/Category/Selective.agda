{-# OPTIONS --without-K --safe #-}

-- Selective applicative functors (Mokhov, Mitchell & Peyton Jones, ICFP 2019).
--
-- Categorically:
--   Applicative  ↔  Arrow       (products ×)
--   Selective    ↔  ArrowChoice (products × + coproducts +)
--   Monad        ↔  ArrowApply  (exponentials ⇒)
--
-- Selective sits right where HEP cuts, triggers, and conditional scale factors
-- live: it permits conditional branching and short-circuiting WITHOUT hiding
-- continuations inside opaque functions `A → F B`.
--
-- The analysis pipeline does not use this module (`HEP` only re-exports it).
-- `Const M` is the idea behind `HEP.Backend.Static`, which does not
-- instantiate it.
module HEP.Category.Selective where

open import Level using (Level)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_])
open import Data.Unit.Base using (⊤; tt)
open import Function.Base using (_∘_; id; const)

private
  variable
    ℓ : Level
    A B C : Set ℓ

-- Minimal Selective interface (carrying its Functor and Applicative ops).
record Selective (F : Set → Set) : Set₁ where
  infixl 4 _<$>_ _<*>_ _<*?_
  field
    pure   : ∀ {A : Set} → A → F A
    _<*>_  : ∀ {A B : Set} → F (A → B) → F A → F B
    select : ∀ {A B : Set} → F (A ⊎ B) → F (A → B) → F B

  _<$>_ : ∀ {A B : Set} → (A → B) → F A → F B
  f <$> x = pure f <*> x

  _<*?_ : ∀ {A B : Set} → F (A ⊎ B) → F (A → B) → F B
  _<*?_ = select

  -- Symmetric two-way branch derived from select (Mokhov et al., ICFP 2019).
  branch : ∀ {A B C : Set} → F (A ⊎ B) → F (A → C) → F (B → C) → F C
  branch {A} {B} {C} x l r =
    select
      (select
        (mapSum id inj₁ <$> x)
        ((λ f a → inj₂ (f a)) <$> l))
      r
    where
      mapSum : ∀ {X Y Z W : Set} → (X → Z) → (Y → W) → X ⊎ Y → Z ⊎ W
      mapSum f _ (inj₁ a) = inj₁ (f a)
      mapSum _ g (inj₂ b) = inj₂ (g b)

  -- Conditional execution over Bool.
  ifS : ∀ {A : Set} → F Bool → F A → F A → F A
  ifS cond t f =
    branch
      (boolToSum <$> cond)
      (const <$> t)
      (const <$> f)
    where
      boolToSum : Bool → ⊤ ⊎ ⊤
      boolToSum true  = inj₁ tt
      boolToSum false = inj₂ tt

  -- Run an effectful unit action only when the condition is true.
  whenS : F Bool → F ⊤ → F ⊤
  whenS cond act =
    select
      (boolToSum <$> cond)
      (const <$> act)
    where
      boolToSum : Bool → ⊤ ⊎ ⊤
      boolToSum true  = inj₁ tt
      boolToSum false = inj₂ tt

-- Constant functor: for any monoid (M, _⊕_, ε), `Const M` is a Selective
-- functor that statically over-approximates both branches by combining them
-- with `_⊕_`. `HEP.Backend.Static` follows this idea but does not
-- instantiate it.
record Const (M : Set) (A : Set) : Set where
  constructor mkConst
  field
    getConst : M

open Const public

ConstSelective : ∀ {M : Set} → (M → M → M) → M → Selective (Const M)
ConstSelective _⊕_ ε = record
  { pure   = λ _ → mkConst ε
  ; _<*>_  = λ (mkConst m₁) (mkConst m₂) → mkConst (m₁ ⊕ m₂)
  ; select = λ (mkConst m₁) (mkConst m₂) → mkConst (m₁ ⊕ m₂)
  }

-- Identity functor: runtime conditional execution (short-circuiting `select`).
Id : Set → Set
Id A = A

IdSelective : Selective Id
IdSelective = record
  { pure   = id
  ; _<*>_  = λ f x → f x
  ; select = λ where
      (inj₁ a) f → f a
      (inj₂ b) _ → b
  }

{-# OPTIONS --without-K --safe #-}

-- Parameters: what a systematic variation shifts. A parameter is its name, and
-- equal names mean the same parameter, in every analysis, channel and sample
-- (as HistFactory correlates its modifiers). Define one once,
--
--   jes = param "jes"
--
-- and use the Agda name, so that a misspelling is a scope error. What a
-- parameter is worth, and whether it is constrained, is for the likelihood.
--
-- A scale-factor slot is not a parameter. It has a name of its own, a `String`.
module HEP.DSL.Param where

open import Data.Bool.Base using (Bool; true; false; T; if_then_else_)
open import Data.Bool.ListAction using (any)
open import Data.List.Base using (List; []; _∷_; foldr)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any as Any using (here; there)
open import Data.List.Relation.Unary.Any.Properties using (any⁻)
open import Data.String.Base using (String)
import Data.String.Properties as StrP
open import Data.Unit.Base using (tt)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; subst)
open import Relation.Nullary.Decidable.Core using (Dec; yes; does; map′)

record Param : Set where
  constructor param
  field paramName : String

open Param public

infix 4 _≟ᵖ_ _≡ᵖ_

_≟ᵖ_ : DecidableEquality Param
p ≟ᵖ q = map′ (cong param) (cong paramName) (paramName p StrP.≟ paramName q)

_≡ᵖ_ : Param → Param → Bool
p ≡ᵖ q = does (p ≟ᵖ q)

private
  holds : ∀ {A : Set} (a? : Dec A) → T (does a?) → A
  holds (yes a) _ = a

≡ᵖ⇒≡ : ∀ p q → T (p ≡ᵖ q) → p ≡ q
≡ᵖ⇒≡ p q = holds (p ≟ᵖ q)

-- Union without repeats, keeping the members of both sides.
module Union {A : Set} (_≟_ : DecidableEquality A) where
  private
    is : A → A → Bool
    is k x = does (k ≟ x)

  union : List A → List A → List A
  union xs ys = foldr (λ k zs → if any (is k) zs then zs else k ∷ zs) ys xs

  union-∈ˡ : ∀ {v} xs ys → v ∈ xs → v ∈ union xs ys
  union-∈ˡ (k ∷ xs) ys (here refl) with any (is k) (union xs ys) in eq
  ... | true  = Any.map (holds (k ≟ _)) (any⁻ (is k) _ (subst T (sym eq) tt))
  ... | false = here refl
  union-∈ˡ (k ∷ xs) ys (there p) with any (is k) (union xs ys)
  ... | true  = union-∈ˡ xs ys p
  ... | false = there (union-∈ˡ xs ys p)

  union-∈ʳ : ∀ {v} xs ys → v ∈ ys → v ∈ union xs ys
  union-∈ʳ []       ys p = p
  union-∈ʳ (k ∷ xs) ys p with any (is k) (union xs ys)
  ... | true  = union-∈ʳ xs ys p
  ... | false = there (union-∈ʳ xs ys p)

open Union _≟ᵖ_ public
  renaming (union to unionᵖ; union-∈ˡ to unionᵖ-∈ˡ; union-∈ʳ to unionᵖ-∈ʳ)

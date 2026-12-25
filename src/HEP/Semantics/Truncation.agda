{-# OPTIONS --without-K --safe #-}

-- How many events of an input are truncated.
--
-- An analysis is a map on events with at most as many objects in a collection as
-- the schema says, and an event of the input with more is truncated before
-- (`HEP.DSL.Types.truncate`). For a collection, the number of such events is a
-- run (`HEP.Semantics.Run`) like any other: of the output `N = (ℕ, +, 0)`,
-- `φ = length`, after the map that keeps one value of an event with more objects
-- and none of any other. So it is a homomorphism over events (`truncated-++`,
-- `truncated-↭`). It is a function of the input and the schema only, and knows
-- nothing of the cuts, weights and variations of an analysis.
--
-- If it is zero, truncation was the identity on that collection (`untouched`).
module HEP.Semantics.Truncation where

open import Data.Bool.Base using (Bool; true; false; if_then_else_; T)
open import Data.List.Base using (List; []; _∷_; _++_; length; map)
open import Data.List.Properties using (take-all)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (↭-length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Nat.Base using (ℕ; _+_; _<ᵇ_; _≤_)
open import Data.Nat.Properties using (+-0-commutativeMonoid; <⇒<ᵇ; ≮⇒≥)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; subst)

open import HEP.DSL.Types
open import HEP.Semantics.Run using (Output; run; run-++; run-↭)

private variable
  Γ  : Schema
  m  : ℕ
  fs : Fields

-- The number of values, whatever they are.
size : Output ⊤
size = record { values = +-0-commutativeMonoid ; of = length ; of-↭ = ↭-length }

-- Does an event have more objects than the collection may?
exceeds : Ref Γ (objs m fs) → RawEvent Γ → Bool
exceeds {m = m} c e = m <ᵇ length (lookupRaw (rowʳ e) c)

-- What is kept of an event.
excess : Ref Γ (objs m fs) → RawEvent Γ → List (ℚ × ⊤)
excess c e = if exceeds c e then (weightʳ e , tt) ∷ [] else []

-- The number of events with more objects than `c` may have.
truncated : Ref Γ (objs m fs) → List (RawEvent Γ) → ℕ
truncated c = run size (excess c)

truncated-++ : ∀ (c : Ref Γ (objs m fs)) xs ys
             → truncated c (xs ++ ys) ≡ truncated c xs + truncated c ys
truncated-++ c = run-++ size (excess c)

truncated-↭ : ∀ (c : Ref Γ (objs m fs)) {xs ys} → xs ↭ ys → truncated c xs ≡ truncated c ys
truncated-↭ c = run-↭ size (excess c)

-- If no event was, every object of the input is read.
untouched : ∀ (c : Ref Γ (objs m fs)) es → truncated c es ≡ 0
          → All (λ e → objects (row (truncate e)) c ≡ lookupRaw (rowʳ e) c) es
untouched c []       _ = []
untouched {m = m} c (e ∷ es) z with exceeds c e in eq
... | false = trans (truncate-objs (rowʳ e) c) (take-all m _ fewer) ∷ untouched c es z
  where
    fewer : length (lookupRaw (rowʳ e) c) ≤ m
    fewer = ≮⇒≥ λ more → subst T eq (<⇒<ᵇ more)

------------------------------------------------------------------------
-- All the collections of a schema
------------------------------------------------------------------------

-- In the order of the schema.
collections : ∀ Γ → List (SomeColl Γ)
collections []      = []
collections (c ∷ Γ) = own c ++ map (λ d → someColl (there (collRef d))) (collections Γ)
  where
    own : ∀ c → List (SomeColl (c ∷ Γ))
    own (column _ (val _))    = []
    own (column _ (objs _ _)) = someColl here ∷ []

truncatedOf : SomeColl Γ → List (RawEvent Γ) → ℕ
truncatedOf c = truncated (collRef c)

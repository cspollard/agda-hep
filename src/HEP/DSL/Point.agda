{-# OPTIONS --without-K --safe #-}

-- Points of parameter space: settings for finitely many parameters. What is not
-- listed is at 0, and nominal is the empty point. A setting is an integer: ±1
-- and ±2 standard deviations, or the number of a replica or of a scale choice.
--
--   jes at up ++ jer at up
--
-- A `Shift` is one parameter at one setting: what a `varied` handles.
module HEP.DSL.Point where

open import Data.Bool.Base using (Bool; false; _∧_; not; if_then_else_)
open import Data.Integer.Base using (ℤ; 0ℤ; 1ℤ; -1ℤ)
import Data.Integer.Properties as ℤP
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here)
import Data.List.Properties as LP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Product.Properties using (≡-dec)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; cong)
open import Relation.Nullary.Decidable.Core using (does; yes; no)
open import Relation.Nullary.Negation.Core using (contradiction)

open import HEP.DSL.Param using (Param; _≟ᵖ_; _≡ᵖ_; module Union)

Shift : Set
Shift = Param × ℤ

Point : Set
Point = List Shift

nominal : Point
nominal = []

up down : ℤ
up   = 1ℤ
down = -1ℤ

-- The point with one parameter shifted. It makes `at` a part of a name: a module
-- that also imports the `at` of `HEP.Semantics` or of `HEP.Semantics.Specification`
-- hides that one, as `jes at up` is otherwise ambiguous.
infix 6 _at_

_at_ : Param → ℤ → Point
p at s = (p , s) ∷ []

atShift : Shift → Point
atShift (p , s) = p at s

-- Where a point has a parameter. The first entry wins.
value : Point → Param → ℤ
value []            p = 0ℤ
value ((q , s) ∷ π) p = if p ≡ᵖ q then s else value π p

-- Is `p` at the setting `s` of a `varied`? Setting 0 is nominal, never a shift.
active : Point → Param → ℤ → Bool
active π p s = not (does (s ℤP.≟ 0ℤ)) ∧ does (value π p ℤP.≟ s)

active-nominal : ∀ p s → active nominal p s ≡ false
active-nominal p s with s ℤP.≟ 0ℤ
... | yes _ = refl
... | no s≢0 with 0ℤ ℤP.≟ s
...   | yes 0≡s = contradiction (sym 0≡s) s≢0
...   | no _    = refl

-- `active` reads only the value of its parameter, and not at setting 0.
active-cong : ∀ π π′ p s → (s ≢ 0ℤ → value π p ≡ value π′ p)
            → active π p s ≡ active π′ p s
active-cong π π′ p s q with s ℤP.≟ 0ℤ
... | yes _  = refl
... | no s≢0 = cong (λ x → does (x ℤP.≟ s)) (q s≢0)

infix 4 _≟ˢ_ _≟ᵖᵗ_

_≟ˢ_ : DecidableEquality Shift
_≟ˢ_ = ≡-dec _≟ᵖ_ ℤP._≟_

_≟ᵖᵗ_ : DecidableEquality Point
_≟ᵖᵗ_ = LP.≡-dec _≟ˢ_

-- What a `varied` at setting `s` lists: nothing at setting 0.
shiftOf : Param → ℤ → List Shift
shiftOf p s = if does (s ℤP.≟ 0ℤ) then [] else (p , s) ∷ []

shiftOf-∈ : ∀ p {s} → s ≢ 0ℤ → (p , s) ∈ shiftOf p s
shiftOf-∈ p {s} s≢0 with s ℤP.≟ 0ℤ
... | yes s≡0 = contradiction s≡0 s≢0
... | no _    = here refl

open Union _≟ˢ_ public
  renaming (union to unionˢ; union-∈ˡ to unionˢ-∈ˡ; union-∈ʳ to unionˢ-∈ʳ)

-- No listed shift is active at `π`. (A record, so that `π` can be inferred
-- from the type.)
record Idle (π : Point) (vs : List Shift) : Set where
  constructor idle
  field off : ∀ {p s} → (p , s) ∈ vs → active π p s ≡ false

-- `π` and `π′` agree on every parameter listed.
record Agree (π π′ : Point) (vs : List Shift) : Set where
  constructor agree
  field on : ∀ {p s} → (p , s) ∈ vs → value π p ≡ value π′ p

open Idle public
open Agree public

-- Either holds of a union only if it holds of both sides.
idleˡ : ∀ {π} xs ys → Idle π (unionˢ xs ys) → Idle π xs
idleˡ xs ys n = idle λ m → off n (unionˢ-∈ˡ xs ys m)

idleʳ : ∀ {π} xs ys → Idle π (unionˢ xs ys) → Idle π ys
idleʳ xs ys n = idle λ m → off n (unionˢ-∈ʳ xs ys m)

agreeˡ : ∀ {π π′} xs ys → Agree π π′ (unionˢ xs ys) → Agree π π′ xs
agreeˡ xs ys n = agree λ m → on n (unionˢ-∈ˡ xs ys m)

agreeʳ : ∀ {π π′} xs ys → Agree π π′ (unionˢ xs ys) → Agree π π′ ys
agreeʳ xs ys n = agree λ m → on n (unionˢ-∈ʳ xs ys m)

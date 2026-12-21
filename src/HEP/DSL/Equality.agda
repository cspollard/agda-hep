{-# OPTIONS --without-K --safe #-}

-- Sound (not complete-by-proof) syntactic equality of expressions: `just`
-- carries a proof, which is all rewrites need to share a cut or weight.
module HEP.DSL.Equality where

open import Data.Bool.Properties using () renaming (_≟_ to _≟ᴮ_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Properties using () renaming (_≟_ to _≟ᴺ_)
open import Data.Product.Base using (Σ; _,_)
open import Data.Product.Properties using (,-injectiveʳ-≡)
open import Axiom.UniquenessOfIdentityProofs using (module Decidable⇒UIP)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)

open import HEP.DSL.Types
open import HEP.DSL.Analysis

private
  variable
    Γ : Schema
    τ σ : BTy

private
  -- Compare references of possibly different types (works without K).
  refEq : ∀ {c d} (r : Ref Γ c) (s : Ref Γ d)
        → Maybe (_≡_ {A = Σ CTy (Ref Γ)} (c , r) (d , s))
  refEq here      here      = just refl
  refEq (there r) (there s) with refEq r s
  ... | just refl = just refl
  ... | nothing   = nothing
  refEq _ _ = nothing

_≟ʳ_ : ∀ {c} (r s : Ref Γ c) → Maybe (r ≡ s)
r ≟ʳ s with refEq r s
... | just p  = just (,-injectiveʳ-≡ (Decidable⇒UIP.≡-irrelevant _≟ᶜ_) p refl)
... | nothing = nothing

_≟ᴰ_ : (x y : Decimal) → Maybe (x ≡ y)
mkDec a m p ≟ᴰ mkDec b n q with a ≟ᴮ b | m ≟ᴺ n | p ≟ᴺ q
... | yes refl | yes refl | yes refl = just refl
... | _        | _        | _        = nothing

_≟ᴱ_ : (x y : Expr Γ τ) → Maybe (x ≡ y)

private
  -- Binary and unary nodes.
  cong₂? : ∀ {A B C : Set} (f : A → B → C) {a a′ b b′}
         → Maybe (a ≡ a′) → Maybe (b ≡ b′) → Maybe (f a b ≡ f a′ b′)
  cong₂? f (just refl) (just refl) = just refl
  cong₂? f _ _ = nothing

col r     ≟ᴱ col s     with r ≟ʳ s
... | just refl = just refl
... | nothing   = nothing
lit d     ≟ᴱ lit e     with d ≟ᴰ e
... | just refl = just refl
... | nothing   = nothing
litB a    ≟ᴱ litB b    with a ≟ᴮ b
... | yes refl = just refl
... | no _     = nothing
add a b   ≟ᴱ add c d   = cong₂? add (a ≟ᴱ c) (b ≟ᴱ d)
mul a b   ≟ᴱ mul c d   = cong₂? mul (a ≟ᴱ c) (b ≟ᴱ d)
ge a b    ≟ᴱ ge c d    = cong₂? ge (a ≟ᴱ c) (b ≟ᴱ d)
eqN a b   ≟ᴱ eqN c d   = cong₂? eqN (a ≟ᴱ c) (b ≟ᴱ d)
andB a b  ≟ᴱ andB c d  = cong₂? andB (a ≟ᴱ c) (b ≟ᴱ d)
orB a b   ≟ᴱ orB c d   = cong₂? orB (a ≟ᴱ c) (b ≟ᴱ d)
notB a    ≟ᴱ notB b    with a ≟ᴱ b
... | just refl = just refl
... | nothing   = nothing
ite a b c ≟ᴱ ite d e f with a ≟ᴱ d | b ≟ᴱ e | c ≟ᴱ f
... | just refl | just refl | just refl = just refl
... | _         | _         | _         = nothing
varied v a b ≟ᴱ varied u c d with v ≟ᴺ u | a ≟ᴱ c | b ≟ᴱ d
... | yes refl | just refl | just refl = just refl
... | _        | _         | _         = nothing
sum r a   ≟ᴱ sum s b   with refEq r s
... | nothing   = nothing
... | just refl with a ≟ᴱ b
...   | just refl = just refl
...   | nothing   = nothing
_         ≟ᴱ _         = nothing

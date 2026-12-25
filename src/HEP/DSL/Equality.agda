{-# OPTIONS --without-K --safe #-}

-- Sound (not complete-by-proof) syntactic equality of expressions: `just`
-- carries a proof, which is all rewrites need to share a cut or weight.
module HEP.DSL.Equality where

open import Data.Bool.Properties using () renaming (_≟_ to _≟ᴮ_)
open import Data.Integer.Properties using () renaming (_≟_ to _≟ᶻ_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Properties using () renaming (_≟_ to _≟ᴺ_)
open import Data.Product.Base using (Σ; _,_)
open import Data.Product.Properties using (,-injectiveʳ-≡)
import Data.String.Properties as StrP
open import Axiom.UniquenessOfIdentityProofs using (module Decidable⇒UIP)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Param using (_≟ᵖ_)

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

-- Tuples already known to have the same names and types.
_≟ᵗ_ : ∀ {fs} (x y : Exprs Γ fs) → Maybe (x ≡ y)

_≟ᴱ_ : (x y : Expr Γ τ) → Maybe (x ≡ y)

-- Tuples may differ in their names and types, so compare those too.
_≟ᴱˢ_ : ∀ {fs gs} (x : Exprs Γ fs) (y : Exprs Γ gs)
      → Maybe (_≡_ {A = Σ Fields (Exprs Γ)} (fs , x) (gs , y))

private
  typeOf : Expr Γ τ → BTy
  typeOf {τ = τ} _ = τ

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
varied p s a b ≟ᴱ varied q t c d with p ≟ᵖ q | s ≟ᶻ t | a ≟ᴱ c | b ≟ᴱ d
... | yes refl | yes refl | just refl | just refl = just refl
... | _        | _        | _         | _         = nothing
fold r a b c o ≟ᴱ fold s d e f p with refEq r s
... | nothing   = nothing
... | just refl with a ≟ᴱˢ d
...   | nothing   = nothing
...   | just refl with b ≟ᴱˢ e
...     | nothing   = nothing
...     | just refl with c ≟ᵗ f | o ≟ᴱ p
...       | just refl | just refl = just refl
...       | _         | _         = nothing
_         ≟ᴱ _         = nothing

x ≟ᵗ y with x ≟ᴱˢ y
... | just p  = just (,-injectiveʳ-≡ (Decidable⇒UIP.≡-irrelevant _≟ᶠˢ_) p refl)
... | nothing = nothing

done           ≟ᴱˢ done           = just refl
(n ≔ x ⨾ xs)   ≟ᴱˢ (_≔_⨾_ {σ} m y ys) with n StrP.≟ m
... | no _     = nothing
... | yes refl with typeOf x ≟ᵇᵗ σ
...   | no _     = nothing
...   | yes refl with x ≟ᴱ y | xs ≟ᴱˢ ys
...     | just refl | just refl = just refl
...     | _         | _         = nothing
_ ≟ᴱˢ _ = nothing

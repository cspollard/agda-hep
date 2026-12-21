{-# OPTIONS --without-K --safe #-}

-- The universe is known when a kernel is generated, so `varied` can be
-- decided in the syntax.
module HEP.Core.Resolve where

open import Data.Bool.Base using (true; false; _∧_; _∨_; not; if_then_else_)
open import Data.List.Base using (List; []; _∷_; foldr)
open import Data.Maybe.Base using (nothing)
open import Data.Rational.Base using (0ℚ; _+_; _*_; _≤ᵇ_)
import Data.Rational.Properties as ℚP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂)
open import Relation.Nullary.Decidable.Core using (does)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Variations using (Universe)
open import HEP.Backend.Eval using (evalExpr; active)

resolve : ∀ {Γ τ} → Universe → Expr Γ τ → Expr Γ τ
resolve u (col r)        = col r
resolve u (lit d)        = lit d
resolve u (litB b)       = litB b
resolve u (add a b)      = add (resolve u a) (resolve u b)
resolve u (mul a b)      = mul (resolve u a) (resolve u b)
resolve u (ge a b)       = ge (resolve u a) (resolve u b)
resolve u (eqN a b)      = eqN (resolve u a) (resolve u b)
resolve u (andB a b)     = andB (resolve u a) (resolve u b)
resolve u (orB a b)      = orB (resolve u a) (resolve u b)
resolve u (notB a)       = notB (resolve u a)
resolve u (ite c t f)    = ite (resolve u c) (resolve u t) (resolve u f)
resolve u (varied v a b) = if active u v then resolve u b else resolve u a
resolve u (sum c body)   = sum c (resolve u body)

private
  cong₃ : ∀ {A B C D : Set} (f : A → B → C → D) {a a′ b b′ c c′}
        → a ≡ a′ → b ≡ b′ → c ≡ c′ → f a b c ≡ f a′ b′ c′
  cong₃ f refl refl refl = refl

resolve-correct : ∀ {Γ τ} u (r : Row Γ) (e : Expr Γ τ)
                → evalExpr nothing r (resolve u e) ≡ evalExpr u r e
resolve-correct u r (col _)     = refl
resolve-correct u r (lit _)     = refl
resolve-correct u r (litB _)    = refl
resolve-correct u r (add a b)   = cong₂ _+_ (resolve-correct u r a) (resolve-correct u r b)
resolve-correct u r (mul a b)   = cong₂ _*_ (resolve-correct u r a) (resolve-correct u r b)
resolve-correct u r (ge a b)    =
  cong₂ (λ x y → y ≤ᵇ x) (resolve-correct u r a) (resolve-correct u r b)
resolve-correct u r (eqN a b)   =
  cong₂ (λ x y → does (x ℚP.≟ y)) (resolve-correct u r a) (resolve-correct u r b)
resolve-correct u r (andB a b)  = cong₂ _∧_ (resolve-correct u r a) (resolve-correct u r b)
resolve-correct u r (orB a b)   = cong₂ _∨_ (resolve-correct u r a) (resolve-correct u r b)
resolve-correct u r (notB a)    = cong not (resolve-correct u r a)
resolve-correct u r (ite c t f) =
  cong₃ (λ x y z → if x then y else z)
        (resolve-correct u r c) (resolve-correct u r t) (resolve-correct u r f)
resolve-correct u r (varied v a b) with active u v
... | true  = resolve-correct u r b
... | false = resolve-correct u r a
resolve-correct u r (sum c body) = over (lookupRow r c)
  where
    over : ∀ os
         → foldr (λ o s → evalExpr nothing (innerRow o r) (resolve u body) + s) 0ℚ os
           ≡ foldr (λ o s → evalExpr u (innerRow o r) body + s) 0ℚ os
    over []       = refl
    over (o ∷ os) = cong₂ _+_ (resolve-correct u (innerRow o r) body) (over os)

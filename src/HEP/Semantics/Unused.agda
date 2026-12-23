{-# OPTIONS --without-K --safe #-}

-- A variation that an expression does not use (`HEP.DSL.Uses`) does not change
-- its value.
module HEP.Semantics.Unused where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; not; if_then_else_)
open import Data.List.Base using ([]; _∷_)
open import Data.Maybe.Base using (just; nothing)
open import Data.Rational.Base using (_+_; _*_; _≤ᵇ_)
import Data.Rational.Properties as ℚP
open import Data.Nat.Base using (ℕ; _≡ᵇ_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary.Decidable.Core using (does)

open import HEP.DSL.Types
open import HEP.DSL.Analysis using (Expr; Exprs; col; lit; litB; add; mul; ge; eqN; andB; orB; notB; ite; varied; fold; done; _≔_⨾_)
open import HEP.DSL.Arrow using (_⇒_; []; _∷ᵉ_; _∷ᶜ_; valuesOf)
open import HEP.DSL.Uses
open import HEP.Semantics.Expr
open import HEP.Core.Algebra using (cata-cong)

private
  variable
    Γ : Schema
    τ : BTy

  if-cong : ∀ {A : Set} {b b′ : Bool} {x x′ y y′ : A}
          → b ≡ b′ → x ≡ x′ → y ≡ y′
          → (if b then x else y) ≡ (if b′ then x′ else y′)
  if-cong refl refl refl = refl

∨-false : ∀ x {y} → x ∨ y ≡ false → x ≡ false
∨-false false _ = refl

∨-falseʳ : ∀ x {y} → x ∨ y ≡ false → y ≡ false
∨-falseʳ false p = p

evalExpr-unused : ∀ v (r : Row Γ) (e : Expr Γ τ) → uses v e ≡ false
                → evalExpr (just v) r e ≡ evalExpr nothing r e
evalExprs-unused : ∀ {fs} v (r : Row Γ) (es : Exprs Γ fs) → usesAll v es ≡ false
                 → evalExprs (just v) r es ≡ evalExprs nothing r es
private
  both : ∀ {σ₁ σ₂} {C : Set} (f : ⟦ σ₁ ⟧ᵀ → ⟦ σ₂ ⟧ᵀ → C)
           v (r : Row Γ) (a : Expr Γ σ₁) (b : Expr Γ σ₂)
       → uses v a ∨ uses v b ≡ false
       → f (evalExpr (just v) r a) (evalExpr (just v) r b)
         ≡ f (evalExpr nothing r a) (evalExpr nothing r b)
  both f v r a b p =
    cong₂ f (evalExpr-unused v r a (∨-false (uses v a) p))
            (evalExpr-unused v r b (∨-falseʳ (uses v a) p))

evalExpr-unused v r (col _)     _ = refl
evalExpr-unused v r (fold c items start step result) p =
  trans (evalExpr-unused v _ result (∨-falseʳ (usesAll v step) rest₂))
        (cong (λ s → evalExpr nothing (asRow s) result)
              (cata-cong (evalExprs-unused v [] start (∨-false (usesAll v start) rest₁))
                         (λ s o → trans
                            (cong (λ i → evalExprs (just v) (stepRow s i) step)
                                  (evalExprs-unused v (innerRow o r) items
                                     (∨-false (usesAll v items) p)))
                            (evalExprs-unused v
                               (stepRow s (evalExprs nothing (innerRow o r) items)) step
                               (∨-false (usesAll v step) rest₂)))
                         (lookupRow r c)))
  where
    rest₁ : usesAll v start ∨ usesAll v step ∨ uses v result ≡ false
    rest₁ = ∨-falseʳ (usesAll v items) p
    rest₂ : usesAll v step ∨ uses v result ≡ false
    rest₂ = ∨-falseʳ (usesAll v start) rest₁
evalExpr-unused v r (lit _)     _ = refl
evalExpr-unused v r (litB _)    _ = refl
evalExpr-unused v r (add a b)   p = both _+_ v r a b p
evalExpr-unused v r (mul a b)   p = both _*_ v r a b p
evalExpr-unused v r (ge a b)    p = both (λ x y → y ≤ᵇ x) v r a b p
evalExpr-unused v r (eqN a b)   p = both (λ x y → does (x ℚP.≟ y)) v r a b p
evalExpr-unused v r (andB a b)  p = both _∧_ v r a b p
evalExpr-unused v r (orB a b)   p = both _∨_ v r a b p
evalExpr-unused v r (notB a)    p = cong not (evalExpr-unused v r a p)
evalExpr-unused v r (ite c t f) p =
  if-cong (evalExpr-unused v r c (∨-false (uses v c) p))
          (evalExpr-unused v r t (∨-false (uses v t) (∨-falseʳ (uses v c) p)))
          (evalExpr-unused v r f (∨-falseʳ (uses v t) (∨-falseʳ (uses v c) p)))
evalExpr-unused v r (varied u a b) p
  rewrite ∨-false (active (just v) u) p =
  evalExpr-unused v r a (∨-falseʳ (active (just v) u) p)

evalExprs-unused v r done         _ = refl
evalExprs-unused v r (n ≔ e ⨾ es) p =
  cong₂ _∷_ (evalExpr-unused v r e (∨-false (uses v e) p))
            (evalExprs-unused v r es (∨-falseʳ (uses v e) p))

arr-unused : ∀ {Δ} v (r : Row Γ) (f : Γ ⇒ Δ) → usesAll v (valuesOf f) ≡ false
           → ⟦ f ⟧⇒ (just v) r ≡ ⟦ f ⟧⇒ nothing r
arr-unused v r []       _ = refl
arr-unused v r (e ∷ᵉ f) p =
  cong₂ _∷_ (evalExpr-unused v r e (∨-false (uses v e) p))
            (arr-unused v r f (∨-falseʳ (uses v e) p))
arr-unused v r (x ∷ᶜ f) p = cong (lookupRow r x ∷_) (arr-unused v r f p)

{-# OPTIONS --without-K --safe #-}

-- A point at which an expression uses no variation (`HEP.DSL.Uses`) gives the
-- nominal value; and points that agree on every parameter an expression
-- mentions give the same value.
module HEP.Semantics.Unused where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; not; if_then_else_)
open import Data.Integer.Base using (ℤ; 0ℤ)
open import Data.List.Base using ([]; _∷_)
open import Data.Rational.Base using (_+_; _*_; _≤ᵇ_)
import Data.Rational.Properties as ℚP
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary.Decidable.Core using (does)

open import HEP.DSL.Types
open import HEP.DSL.Analysis using (Expr; Exprs; col; lit; litB; add; mul; ge; eqN; andB; orB; notB; ite; varied; fold; done; _≔_⨾_)
open import HEP.DSL.Arrow using (_⇒_; []; _∷ᵉ_; _∷≤_; valuesOf)
open import HEP.DSL.Renaming using (lookupSource)
open import HEP.DSL.Uses
open import HEP.DSL.Param using (Param)
open import HEP.DSL.Point
  using ( Point; nominal; active; active-nominal; active-cong; shiftOf; shiftOf-∈; unionˢ
        ; Agree; agree; on; agreeˡ; agreeʳ)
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

evalExpr-unused : ∀ π (r : Row Γ) (e : Expr Γ τ) → uses π e ≡ false
                → evalExpr π r e ≡ evalExpr nominal r e
evalExprs-unused : ∀ {fs} π (r : Row Γ) (es : Exprs Γ fs) → usesAll π es ≡ false
                 → evalExprs π r es ≡ evalExprs nominal r es
private
  both : ∀ {σ₁ σ₂} {C : Set} (f : ⟦ σ₁ ⟧ᵀ → ⟦ σ₂ ⟧ᵀ → C)
           π (r : Row Γ) (a : Expr Γ σ₁) (b : Expr Γ σ₂)
       → uses π a ∨ uses π b ≡ false
       → f (evalExpr π r a) (evalExpr π r b)
         ≡ f (evalExpr nominal r a) (evalExpr nominal r b)
  both f π r a b p =
    cong₂ f (evalExpr-unused π r a (∨-false (uses π a) p))
            (evalExpr-unused π r b (∨-falseʳ (uses π a) p))

evalExpr-unused π r (col _)     _ = refl
evalExpr-unused π r (fold c items start step result) p =
  trans (evalExpr-unused π _ result (∨-falseʳ (usesAll π step) rest₂))
        (cong (λ s → evalExpr nominal (asRow s) result)
              (cata-cong (evalExprs-unused π [] start (∨-false (usesAll π start) rest₁))
                         (λ s o → trans
                            (cong (λ i → evalExprs π (stepRow s i) step)
                                  (evalExprs-unused π (innerRow o r) items
                                     (∨-false (usesAll π items) p)))
                            (evalExprs-unused π
                               (stepRow s (evalExprs nominal (innerRow o r) items)) step
                               (∨-false (usesAll π step) rest₂)))
                         (objects r c)))
  where
    rest₁ : usesAll π start ∨ usesAll π step ∨ uses π result ≡ false
    rest₁ = ∨-falseʳ (usesAll π items) p
    rest₂ : usesAll π step ∨ uses π result ≡ false
    rest₂ = ∨-falseʳ (usesAll π start) rest₁
evalExpr-unused π r (lit _)     _ = refl
evalExpr-unused π r (litB _)    _ = refl
evalExpr-unused π r (add a b)   p = both _+_ π r a b p
evalExpr-unused π r (mul a b)   p = both _*_ π r a b p
evalExpr-unused π r (ge a b)    p = both (λ x y → y ≤ᵇ x) π r a b p
evalExpr-unused π r (eqN a b)   p = both (λ x y → does (x ℚP.≟ y)) π r a b p
evalExpr-unused π r (andB a b)  p = both _∧_ π r a b p
evalExpr-unused π r (orB a b)   p = both _∨_ π r a b p
evalExpr-unused π r (notB a)    p = cong not (evalExpr-unused π r a p)
evalExpr-unused π r (ite c t f) p =
  if-cong (evalExpr-unused π r c (∨-false (uses π c) p))
          (evalExpr-unused π r t (∨-false (uses π t) (∨-falseʳ (uses π c) p)))
          (evalExpr-unused π r f (∨-falseʳ (uses π t) (∨-falseʳ (uses π c) p)))
evalExpr-unused π r (varied q s a b) p
  rewrite ∨-false (active π q s) p | active-nominal q s =
  evalExpr-unused π r a (∨-falseʳ (active π q s) p)

evalExprs-unused π r done         _ = refl
evalExprs-unused π r (n ≔ e ⨾ es) p =
  cong₂ _∷_ (evalExpr-unused π r e (∨-false (uses π e) p))
            (evalExprs-unused π r es (∨-falseʳ (uses π e) p))

arr-unused : ∀ {Δ} π (r : Row Γ) (f : Γ ⇒ Δ) → usesAll π (valuesOf f) ≡ false
           → ⟦ f ⟧⇒ π r ≡ ⟦ f ⟧⇒ nominal r
arr-unused π r []       _ = refl
arr-unused π r (e ∷ᵉ f) p =
  cong₂ _∷_ (evalExpr-unused π r e (∨-false (uses π e) p))
            (arr-unused π r f (∨-falseʳ (uses π e) p))
arr-unused π r (x ∷≤ f) p = cong (lookupSource r x ∷_) (arr-unused π r f p)

------------------------------------------------------------------------
-- Agreement on the parameters mentioned
------------------------------------------------------------------------

private
  if-cong′ : ∀ {A : Set} {b b′ : Bool} {x x′ y y′ : A}
           → b ≡ b′ → y ≡ y′ → x ≡ x′
           → (if b then y else x) ≡ (if b′ then y′ else x′)
  if-cong′ refl refl refl = refl

  -- A parameter at a setting other than 0 is listed, so it is read alike.
  active-agree : ∀ π π′ {rest} q s → Agree π π′ (unionˢ (shiftOf q s) rest)
               → active π q s ≡ active π′ q s
  active-agree π π′ {rest} q s n =
    active-cong π π′ q s λ s≢0 → on (agreeˡ (shiftOf q s) rest n) (shiftOf-∈ q s≢0)

evalExpr-agree : ∀ π π′ (r : Row Γ) (e : Expr Γ τ) → Agree π π′ (exprVars e)
               → evalExpr π r e ≡ evalExpr π′ r e
evalExprs-agree : ∀ {fs} π π′ (r : Row Γ) (es : Exprs Γ fs) → Agree π π′ (exprsVars es)
                → evalExprs π r es ≡ evalExprs π′ r es
private
  agree-both : ∀ {σ₁ σ₂} {C : Set} (f : ⟦ σ₁ ⟧ᵀ → ⟦ σ₂ ⟧ᵀ → C)
                 π π′ (r : Row Γ) (a : Expr Γ σ₁) (b : Expr Γ σ₂)
             → Agree π π′ (unionˢ (exprVars a) (exprVars b))
             → f (evalExpr π r a) (evalExpr π r b) ≡ f (evalExpr π′ r a) (evalExpr π′ r b)
  agree-both f π π′ r a b n =
    cong₂ f (evalExpr-agree π π′ r a (agreeˡ (exprVars a) (exprVars b) n))
            (evalExpr-agree π π′ r b (agreeʳ (exprVars a) (exprVars b) n))

evalExpr-agree π π′ r (col _)     _ = refl
evalExpr-agree π π′ r (lit _)     _ = refl
evalExpr-agree π π′ r (litB _)    _ = refl
evalExpr-agree π π′ r (add a b)   n = agree-both _+_ π π′ r a b n
evalExpr-agree π π′ r (mul a b)   n = agree-both _*_ π π′ r a b n
evalExpr-agree π π′ r (ge a b)    n = agree-both (λ x y → y ≤ᵇ x) π π′ r a b n
evalExpr-agree π π′ r (eqN a b)   n = agree-both (λ x y → does (x ℚP.≟ y)) π π′ r a b n
evalExpr-agree π π′ r (andB a b)  n = agree-both _∧_ π π′ r a b n
evalExpr-agree π π′ r (orB a b)   n = agree-both _∨_ π π′ r a b n
evalExpr-agree π π′ r (notB a)    n = cong not (evalExpr-agree π π′ r a n)
evalExpr-agree π π′ r (ite c t f) n =
  if-cong (evalExpr-agree π π′ r c (agreeˡ (exprVars c) rest n))
          (evalExpr-agree π π′ r t (agreeˡ (exprVars t) (exprVars f) nᵗᶠ))
          (evalExpr-agree π π′ r f (agreeʳ (exprVars t) (exprVars f) nᵗᶠ))
  where
    rest = unionˢ (exprVars t) (exprVars f)
    nᵗᶠ = agreeʳ (exprVars c) rest n
evalExpr-agree π π′ r (varied q s a b) n =
  if-cong′ (active-agree π π′ q s n)
           (evalExpr-agree π π′ r b (agreeʳ (exprVars a) (exprVars b) nᵃᵇ))
           (evalExpr-agree π π′ r a (agreeˡ (exprVars a) (exprVars b) nᵃᵇ))
  where nᵃᵇ = agreeʳ (shiftOf q s) (unionˢ (exprVars a) (exprVars b)) n
evalExpr-agree π π′ r (fold c items start step result) n =
  trans (evalExpr-agree π π′ _ result (agreeʳ (exprsVars step) (exprVars result) n₂))
        (cong (λ s → evalExpr π′ (asRow s) result)
              (cata-cong (evalExprs-agree π π′ [] start
                            (agreeˡ (exprsVars start) rest₁ n₁))
                         (λ s o → trans
                            (cong (λ i → evalExprs π (stepRow s i) step)
                                  (evalExprs-agree π π′ (innerRow o r) items
                                     (agreeˡ (exprsVars items) rest₀ n)))
                            (evalExprs-agree π π′
                               (stepRow s (evalExprs π′ (innerRow o r) items)) step
                               (agreeˡ (exprsVars step) (exprVars result) n₂)))
                         (objects r c)))
  where
    rest₁ = unionˢ (exprsVars step) (exprVars result)
    rest₀ = unionˢ (exprsVars start) rest₁
    n₁ = agreeʳ (exprsVars items) rest₀ n
    n₂ = agreeʳ (exprsVars start) rest₁ n₁

evalExprs-agree π π′ r done         _ = refl
evalExprs-agree π π′ r (n ≔ e ⨾ es) a =
  cong₂ _∷_ (evalExpr-agree π π′ r e (agreeˡ (exprVars e) (exprsVars es) a))
            (evalExprs-agree π π′ r es (agreeʳ (exprVars e) (exprsVars es) a))

arr-agree : ∀ {Δ} π π′ (r : Row Γ) (f : Γ ⇒ Δ) → Agree π π′ (exprsVars (valuesOf f))
          → ⟦ f ⟧⇒ π r ≡ ⟦ f ⟧⇒ π′ r
arr-agree π π′ r []       _ = refl
arr-agree π π′ r (e ∷ᵉ f) a =
  cong₂ _∷_ (evalExpr-agree π π′ r e (agreeˡ (exprVars e) (exprsVars (valuesOf f)) a))
            (arr-agree π π′ r f (agreeʳ (exprVars e) (exprsVars (valuesOf f)) a))
arr-agree π π′ r (x ∷≤ f) a = cong (lookupSource r x ∷_) (arr-agree π π′ r f a)

{-# OPTIONS --without-K --safe #-}

-- The equational theory of `Analysis`. Every law is a theorem about the
-- denotation in `HEP.Semantics`, exact over `ℚ`. `exact` laws preserve even
-- the order of fills; the others hold up to permutation.
module HEP.Semantics.Laws where

open import Data.Bool.Base using (Bool; true; false; _∧_; not; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Properties using (++-assoc; ++-identityʳ)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties
  using (++-comm)
open import Data.Nat.Base using (ℕ)
open import Data.Rational.Base using (ℚ; _*_)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.Backend.Eval
open import HEP.Semantics

private
  variable
    Γ : Schema
    a b c : Analysis Γ
    p q : Expr Γ bool

  if-++ : ∀ {A : Set} (x : Bool) (xs ys : List A)
        → (if x then xs ++ ys else [])
          ≡ (if x then xs else []) ++ (if x then ys else [])
  if-++ true  xs ys = refl
  if-++ false xs ys = refl

  if-if : ∀ {A : Set} (x y : Bool) (xs : List A)
        → (if x then (if y then xs else []) else []) ≡ (if x ∧ y then xs else [])
  if-if true  y xs = refl
  if-if false y xs = refl

------------------------------------------------------------------------
-- (Analysis, ∥, empty) is a commutative monoid
------------------------------------------------------------------------

∥-assoc : ((a ∥ b) ∥ c) ≋ (a ∥ (b ∥ c))
∥-assoc {a = a} {b} {c} = exact λ ctx → ++-assoc (⟦ a ⟧ ctx) (⟦ b ⟧ ctx) (⟦ c ⟧ ctx)

∥-identityˡ : (empty ∥ a) ≋ a
∥-identityˡ = exact λ _ → refl

∥-identityʳ : (a ∥ empty) ≋ a
∥-identityʳ {a = a} = exact λ ctx → ++-identityʳ (⟦ a ⟧ ctx)

∥-comm : (a ∥ b) ≋ (b ∥ a)
∥-comm {a = a} {b} = mk≋ λ ctx → ++-comm (⟦ a ⟧ ctx) (⟦ b ⟧ ctx)

------------------------------------------------------------------------
-- Cuts
------------------------------------------------------------------------

-- Fan-out under a cut is the cut applied to each side.
when-∥ : when p (a ∥ b) ≋ (when p a ∥ when p b)
when-∥ {p = p} {a} {b} = exact λ ctx → if-++ (evalExpr (ctxRow ctx) p) (⟦ a ⟧ ctx) (⟦ b ⟧ ctx)

-- Cut fusion.
when-when : when p (when q a) ≋ when (andB p q) a
when-when {p = p} {q = q} {a = a} = exact λ ctx →
  if-if (evalExpr (ctxRow ctx) p) (evalExpr (ctxRow ctx) q) (⟦ a ⟧ ctx)

when-empty : when p (empty {Γ}) ≋ empty
when-empty {p = p} = exact λ ctx → go (evalExpr (ctxRow ctx) p)
  where go : ∀ x → (if x then [] else []) ≡ []
        go true  = refl
        go false = refl

when-true : when (litB true) a ≋ a
when-true = exact λ _ → refl

when-false : when (litB false) a ≋ empty
when-false = exact λ _ → refl

-- The two-armed branch is two complementary cuts.
branch-when : branch p a b ≋ (when p a ∥ when (notB p) b)
branch-when {p = p} {a} {b} = exact λ ctx → go (evalExpr (ctxRow ctx) p) (⟦ a ⟧ ctx) (⟦ b ⟧ ctx)
  where go : ∀ x (xs ys : List FillRecord)
           → (if x then xs else ys) ≡ (if x then xs else []) ++ (if not x then ys else [])
        go true  xs ys = sym (++-identityʳ xs)
        go false xs ys = refl

------------------------------------------------------------------------
-- Channels
------------------------------------------------------------------------

channel-∥ : ∀ s → channel s (a ∥ b) ≋ (channel s a ∥ channel s b)
channel-∥ s = exact λ _ → refl

channel-empty : ∀ s → channel s (empty {Γ}) ≋ empty
channel-empty s = exact λ _ → refl

channel-when : ∀ s → channel s (when p a) ≋ when p (channel s a)
channel-when s = exact λ _ → refl

channel-withSF : ∀ s k (w : Expr Γ num) {a} → channel s (withSF k w a) ≋ withSF k w (channel s a)
channel-withSF s k w = exact λ _ → refl

------------------------------------------------------------------------
-- Scale factors
------------------------------------------------------------------------

withSF-∥ : ∀ k (w : Expr Γ num) {a b}
         → withSF k w (a ∥ b) ≋ (withSF k w a ∥ withSF k w b)
withSF-∥ k w = exact λ _ → refl

-- An event failing a cut fills nothing, so the order of SF and cut is free
-- for fills (NOT for cutflows, which record the weight at the cut).
withSF-when : ∀ k (w : Expr Γ num) {p a} → withSF k w (when p a) ≋ when p (withSF k w a)
withSF-when k w = exact λ _ → refl

private
  swap-weights : ∀ (x y z : ℚ) → (x * y) * z ≡ (x * z) * y
  swap-weights x y z =
    trans (ℚP.*-assoc x y z)
      (trans (cong (x *_) (ℚP.*-comm y z)) (sym (ℚP.*-assoc x z y)))

-- Scale factors commute. (Exact in ℚ; f64 rounding may differ.)
withSF-comm : ∀ k l (v w : Expr Γ num) {a}
            → withSF k v (withSF l w a) ≋ withSF l w (withSF k v a)
withSF-comm k l v w {a} = exact λ ctx →
  cong (λ x → ⟦ a ⟧ (record ctx { ctxWeight = x }))
       (swap-weights (ctxWeight ctx) (evalExpr (ctxRow ctx) v) (evalExpr (ctxRow ctx) w))

------------------------------------------------------------------------
-- Variations
------------------------------------------------------------------------

withVar-∥ : ∀ v → withVar v (a ∥ b) ≋ (withVar v a ∥ withVar v b)
withVar-∥ v = exact λ _ → refl

withVar-when : ∀ v → withVar v (when p a) ≋ when p (withVar v a)
withVar-when v = exact λ _ → refl

-- The innermost variation scope wins.
withVar-withVar : ∀ v u → withVar v (withVar u a) ≋ withVar u a
withVar-withVar v u = exact λ _ → refl

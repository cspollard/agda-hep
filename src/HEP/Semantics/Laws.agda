{-# OPTIONS --without-K --safe #-}

-- The equational theory of `Analysis`. Every law is a theorem about the
-- denotation in `HEP.Semantics`, exact over `ℚ`. `exact` laws preserve even
-- the order of fills; the others hold up to permutation.
module HEP.Semantics.Laws where

open import Data.Bool.Base using (Bool; true; false; _∧_; not; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; concatMap)
open import Data.List.Properties using (++-assoc; ++-identityʳ)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties
  using (++-comm)
open import Data.Maybe.Base using (nothing)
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
open import HEP.Category.Bag using (concatMap-[]; concatMap-++-↭)
open import Data.List.Base using () renaming (_++_ to _++ˡ_)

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

-- A count fills nothing, so for fills `when` is the silent cut. (`≋` does not
-- see cutflows.)
tally-silent : ∀ {name} → tally name p ≋ empty
tally-silent = exact λ _ → refl

when-guard : when p a ≋ guard p a
when-guard = exact λ _ → refl

-- Fan-out under a cut is the cut applied to each side.
guard-∥ : guard p (a ∥ b) ≋ (guard p a ∥ guard p b)
guard-∥ {p = p} {a} {b} = exact λ ctx → if-++ (evalIn ctx p) (⟦ a ⟧ ctx) (⟦ b ⟧ ctx)

-- Cut fusion.
guard-guard : guard p (guard q a) ≋ guard (andB p q) a
guard-guard {p = p} {q = q} {a = a} = exact λ ctx →
  if-if (evalIn ctx p) (evalIn ctx q) (⟦ a ⟧ ctx)

guard-comm : guard p (guard q a) ≋ guard q (guard p a)
guard-comm {p = p} {q = q} {a = a} = exact λ ctx →
  go (evalIn ctx p) (evalIn ctx q) (⟦ a ⟧ ctx)
  where go : ∀ x y (xs : List FillRecord)
           → (if x then (if y then xs else []) else [])
             ≡ (if y then (if x then xs else []) else [])
        go true  true  xs = refl
        go true  false xs = refl
        go false true  xs = refl
        go false false xs = refl

guard-empty : guard p (empty {Γ}) ≋ empty
guard-empty {p = p} = exact λ ctx → go (evalIn ctx p)
  where go : ∀ x → (if x then [] else []) ≡ []
        go true  = refl
        go false = refl

guard-true : guard (litB true) a ≋ a
guard-true = exact λ _ → refl

guard-false : guard (litB false) a ≋ empty
guard-false = exact λ _ → refl

when-∥ : when p (a ∥ b) ≋ (when p a ∥ when p b)
when-∥ = ≋-trans when-guard
           (≋-trans guard-∥ (∥-cong (≋-sym when-guard) (≋-sym when-guard)))

when-when : when p (when q a) ≋ when (andB p q) a
when-when {p = p} = ≋-trans when-guard
  (≋-trans (guard-cong p when-guard) (≋-trans guard-guard (≋-sym when-guard)))

when-empty : when p (empty {Γ}) ≋ empty
when-empty = ≋-trans when-guard guard-empty

when-true : when (litB true) a ≋ a
when-true = ≋-trans when-guard guard-true

when-false : when (litB false) a ≋ empty
when-false = ≋-trans when-guard guard-false

-- The two-armed branch is two complementary cuts.
branch-when : branch p a b ≋ (when p a ∥ when (notB p) b)
branch-when = exact λ _ → refl

------------------------------------------------------------------------
-- Channels
------------------------------------------------------------------------

channel-∥ : ∀ s → channel s (a ∥ b) ≋ (channel s a ∥ channel s b)
channel-∥ s = exact λ _ → refl

channel-empty : ∀ s → channel s (empty {Γ}) ≋ empty
channel-empty s = exact λ _ → refl

channel-guard : ∀ s → channel s (guard p a) ≋ guard p (channel s a)
channel-guard s = exact λ _ → refl

channel-when : ∀ s → channel s (when p a) ≋ when p (channel s a)
channel-when s = exact λ _ → refl

channel-withSF : ∀ s k (w : Expr Γ num) {a} → channel s (withSF k w a) ≋ withSF k w (channel s a)
channel-withSF s k w = exact λ _ → refl

------------------------------------------------------------------------
-- Loops over a collection
------------------------------------------------------------------------

each-empty : ∀ {fs vs} (c : Ref Γ (objs fs)) (es : Exprs Γ vs)
           → each c es empty ≋ empty
each-empty c es = exact λ ctx → concatMap-[] (lookupRow (ctxRow ctx) c)

-- Two loops over one collection are one loop.
each-∥ : ∀ {fs vs} (c : Ref Γ (objs fs)) (es : Exprs Γ vs)
           {a b : Analysis (inner fs (vars vs ++ˡ Γ))}
       → each c es (a ∥ b) ≋ (each c es a ∥ each c es b)
each-∥ c es = mk≋ λ ctx → concatMap-++-↭ _ _ (lookupRow (ctxRow ctx) c)

------------------------------------------------------------------------
-- Bindings
------------------------------------------------------------------------

bind-empty : ∀ {vs} (es : Exprs Γ vs) → bind es empty ≋ empty
bind-empty es = exact λ _ → refl

bind-∥ : ∀ {vs} (es : Exprs Γ vs) {a b} → bind es (a ∥ b) ≋ (bind es a ∥ bind es b)
bind-∥ es = exact λ _ → refl

-- The values of an `each` are a binding around it.
each-bind : ∀ {fs vs} (c : Ref Γ (objs fs)) (es : Exprs Γ vs)
              (a : Analysis (inner fs (vars vs ++ˡ Γ)))
          → each c es a ≋ bind es (each (past vs c) done a)
each-bind {vs = vs} c es a = exact λ ctx →
  cong (concatMap _) (sym (lookup-past vs _ (ctxRow ctx) c))

------------------------------------------------------------------------
-- Scale factors
------------------------------------------------------------------------

withSF-∥ : ∀ k (w : Expr Γ num) {a b}
         → withSF k w (a ∥ b) ≋ (withSF k w a ∥ withSF k w b)
withSF-∥ k w = exact λ _ → refl

-- An event failing a cut fills nothing, so the order of SF and cut is free
-- for fills (NOT for cutflows, which record the weight at the cut).
withSF-guard : ∀ k (w : Expr Γ num) {p a} → withSF k w (guard p a) ≋ guard p (withSF k w a)
withSF-guard k w = exact λ _ → refl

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
       (swap-weights (ctxWeight ctx) (evalIn ctx v) (evalIn ctx w))

------------------------------------------------------------------------
-- Variations
------------------------------------------------------------------------

private
  if-same : ∀ {A : Set} (x : Bool) (y : A) → (if x then y else y) ≡ y
  if-same true  y = refl
  if-same false y = refl

-- A cut that does not actually vary is the plain cut.
guard-varied-same : ∀ v → guard (varied v p p) a ≋ guard p a
guard-varied-same {p = p} {a = a} v = exact λ ctx →
  cong (λ x → if x then ⟦ a ⟧ ctx else []) (if-same (active (ctxVar ctx) v) (evalIn ctx p))

when-varied-same : ∀ v → when (varied v p p) a ≋ when p a
when-varied-same v = ≋-trans when-guard (≋-trans (guard-varied-same v) (≋-sym when-guard))

-- Likewise for a weight.
withSF-varied-same : ∀ v k (w : Expr Γ num) {a} → withSF k (varied v w w) a ≋ withSF k w a
withSF-varied-same v k w {a} = exact λ ctx →
  cong (λ x → ⟦ a ⟧ (record ctx { ctxWeight = ctxWeight ctx * x }))
       (if-same (active (ctxVar ctx) v) (evalIn ctx w))

-- Under nominal, `varied` is its first argument.
evalExpr-nominal : ∀ {τ} v (r : Row Γ) (x y : Expr Γ τ)
                 → evalExpr nothing r (varied v x y) ≡ evalExpr nothing r x
evalExpr-nominal v r x y = refl

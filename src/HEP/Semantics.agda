{-# OPTIONS --without-K --safe #-}

-- What an analysis MEANS, and when two analyses mean the same thing.
--
-- The denotation of `a` in a context is the list of fills the reference
-- evaluator produces. Two analyses are equivalent (`a ≋ b`) when, in every
-- context, their fill lists are permutations of each other. Order is
-- deliberately ignored: every histogram content is a sum over fills
-- (`≋-observe`). Cutflows are NOT preserved by `≋`.
--
-- See `docs/Semantics.md`.
module HEP.Semantics where

open import Data.Bool.Base using (if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; foldr)
open import Data.List.Properties using (concatMap-++; ++-assoc)
open import Data.List.Relation.Binary.Permutation.Propositional
  using (_↭_; refl; prep; swap; trans; ↭-reflexive; ↭-sym)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties
  using (++⁺)
open import Data.Maybe.Base using (just)
open import Data.Nat.Base using (ℕ)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _*_)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; cong; cong₂; module ≡-Reasoning)
  renaming (trans to ≡-trans)

open import HEP.Category.Moore using (Moore; mkMoore; runMoore; foldState)
open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Algebra using (foldAnalysis)
open import HEP.Backend.Eval

private
  variable
    Γ : Schema
    a a′ b b′ c : Analysis Γ

⟦_⟧ : Analysis Γ → EvalCtx Γ → List FillRecord
⟦ a ⟧ = foldAnalysis evalAlg a

------------------------------------------------------------------------
-- Equivalence
------------------------------------------------------------------------

infix 3 _≋_

record _≋_ {Γ} (a b : Analysis Γ) : Set where
  constructor mk≋
  field
    at : ∀ ctx → ⟦ a ⟧ ctx ↭ ⟦ b ⟧ ctx

open _≋_ public

-- Exactly the same fills in the same order.
exact : (∀ ctx → ⟦ a ⟧ ctx ≡ ⟦ b ⟧ ctx) → a ≋ b
exact p = mk≋ λ ctx → ↭-reflexive (p ctx)

≋-refl : a ≋ a
≋-refl = mk≋ λ _ → refl

≋-sym : a ≋ b → b ≋ a
≋-sym p = mk≋ λ ctx → ↭-sym (at p ctx)

≋-trans : a ≋ b → b ≋ c → a ≋ c
≋-trans p q = mk≋ λ ctx → trans (at p ctx) (at q ctx)

------------------------------------------------------------------------
-- Congruence: equivalent parts may be replaced anywhere
------------------------------------------------------------------------

∥-cong : a ≋ a′ → b ≋ b′ → (a ∥ b) ≋ (a′ ∥ b′)
∥-cong p q = mk≋ λ ctx → ++⁺ (at p ctx) (at q ctx)

channel-cong : ∀ s → a ≋ b → channel s a ≋ channel s b
channel-cong s p = mk≋ λ ctx → at p _

when-cong : ∀ (q : Expr Γ bool) → a ≋ b → when q a ≋ when q b
when-cong {Γ} {a} {b} q p = mk≋ λ ctx → go ctx (evalExpr (ctxRow ctx) q)
  where
    go : ∀ ctx x → (if x then ⟦ a ⟧ ctx else []) ↭ (if x then ⟦ b ⟧ ctx else [])
    go ctx Data.Bool.Base.true  = at p ctx
    go ctx Data.Bool.Base.false = refl

branch-cong : ∀ (q : Expr Γ bool) → a ≋ a′ → b ≋ b′ → branch q a b ≋ branch q a′ b′
branch-cong {Γ} {a} {a′} {b} {b′} q p r =
  mk≋ λ ctx → go ctx (evalExpr (ctxRow ctx) q)
  where
    go : ∀ ctx x → (if x then ⟦ a ⟧ ctx else ⟦ b ⟧ ctx)
                     ↭ (if x then ⟦ a′ ⟧ ctx else ⟦ b′ ⟧ ctx)
    go ctx Data.Bool.Base.true  = at p ctx
    go ctx Data.Bool.Base.false = at r ctx

withSF-cong : ∀ k (w : Expr Γ num) → a ≋ b → withSF k w a ≋ withSF k w b
withSF-cong k w p = mk≋ λ ctx → at p _

withVar-cong : ∀ v → a ≋ b → withVar v a ≋ withVar v b
withVar-cong v p = mk≋ λ ctx → at p _

------------------------------------------------------------------------
-- Streams
------------------------------------------------------------------------

-- Splitting the input splits the output: chunked, tail and distributed
-- execution are correct.
evalStream-++ : ∀ (a : Analysis Γ) xs ys
              → evalStream a (xs ++ ys) ≡ evalStream a xs ++ evalStream a ys
evalStream-++ a = concatMap-++ (evalEvent a)

-- The analysis as a single-pass streaming fold.
evalMoore : Analysis Γ → Moore (Event Γ) (List FillRecord)
evalMoore a = mkMoore (List FillRecord) [] (λ s e → s ++ evalEvent a e) (λ s → s)

evalMoore-correct : ∀ (a : Analysis Γ) es → runMoore (evalMoore a) es ≡ evalStream a es
evalMoore-correct a es = go [] es
  where
    go : ∀ s es → foldState (λ s e → s ++ evalEvent a e) s es ≡ s ++ evalStream a es
    go s []       = sym (Data.List.Properties.++-identityʳ s)
    go s (e ∷ es) = ≡-trans (go (s ++ evalEvent a e) es) (++-assoc s (evalEvent a e) _)

-- Equivalent analyses give permuted fills on every stream.
≋-evalStream : a ≋ b → ∀ es → evalStream a es ↭ evalStream b es
≋-evalStream p []       = refl
≋-evalStream p (e ∷ es) = ++⁺ (at p _) (≋-evalStream p es)

------------------------------------------------------------------------
-- Observations: anything that sums a quantity over fills
------------------------------------------------------------------------

-- E.g. the sumw of one bin is `observe f` where `f` returns the weight for
-- fills landing in that bin and 0 otherwise.
observe : (FillRecord → ℚ) → List FillRecord → ℚ
observe f = foldr (λ r total → f r + total) 0ℚ

private
  exchange : ∀ x y z → x + (y + z) ≡ y + (x + z)
  exchange x y z =
    ≡-trans (sym (ℚP.+-assoc x y z))
      (≡-trans (cong (_+ z) (ℚP.+-comm x y)) (ℚP.+-assoc y x z))

observe-↭ : ∀ f {xs ys} → xs ↭ ys → observe f xs ≡ observe f ys
observe-↭ f refl           = refl
observe-↭ f (prep x p)     = cong (f x +_) (observe-↭ f p)
observe-↭ f (swap {ys = ys} x y p) =
  ≡-trans (cong (λ s → f x + (f y + s)) (observe-↭ f p))
          (exchange (f x) (f y) (observe f ys))
observe-↭ f (trans p q)    = ≡-trans (observe-↭ f p) (observe-↭ f q)

-- Histograms from separate chunks merge by addition (`hadd`).
observe-++ : ∀ f xs ys → observe f (xs ++ ys) ≡ observe f xs + observe f ys
observe-++ f []       ys = sym (ℚP.+-identityˡ _)
observe-++ f (x ∷ xs) ys =
  ≡-trans (cong (f x +_) (observe-++ f xs ys)) (sym (ℚP.+-assoc (f x) _ _))

-- THE guarantee: equivalent analyses fill identical histograms.
≋-observe : a ≋ b → ∀ f es → observe f (evalStream a es) ≡ observe f (evalStream b es)
≋-observe p f es = observe-↭ f (≋-evalStream p es)

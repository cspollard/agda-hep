{-# OPTIONS --without-K --safe #-}

-- What particular folds of the expression language denote.
module HEP.Semantics.Fold where

open import Data.List.Base using (List; []; _∷_; foldl)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_)
import Data.Rational.Properties as ℚP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong₂)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Variations using (Universe)
open import HEP.Backend.Eval using (evalExpr; evalExprs)
open import HEP.Core.Algebra
open import HEP.Core.Reducer using (sumℚ; module Reduce)

private
  module Sum = Reduce sumℚ

-- A sum is the reduction of the body over the event's objects: the loop's
-- left-to-right fold agrees with the commutative monoid's.
evalExpr-sum : ∀ {Γ fs} (u : Universe) (r : Row Γ) (c : Ref Γ (objs fs))
                 (body : Expr (inner fs Γ) num)
             → evalExpr u r (sumFold c body)
               ≡ Sum.reduce (λ o → evalExpr u (innerRow o r) body) (lookupRow r c)
evalExpr-sum {fs = fs} u r c body =
  trans (project (lookupRow r c) (0ℚ))
        (cata-summing sumℚ (λ o → evalExpr u (innerRow o r) body) (lookupRow r c))
  where
    term : ORow fs → ℚ
    term o = evalExpr u (innerRow o r) body

    step : Exprs (vars (("s" , num) ∷ ("x" , num) ∷ [])) (("s" , num) ∷ [])
    step = "s" ≔ add (col here) (col (there here)) ⨾ done

    -- The state is a one-component tuple.
    project : ∀ (os : List (ORow fs)) (s : ℚ)
            → getField (foldl (λ t o → evalExprs u (stepRow t (term o ∷ [])) step) (s ∷ []) os)
                       here
              ≡ foldl (λ t o → t + term o) s os
    project []       s = refl
    project (o ∷ os) s = project os (s + term o)

-- So a sum does not depend on the order in which the objects are stored.
sum-↭ : ∀ {A : Set} (f : A → ℚ) {xs ys} → xs ↭ ys → Sum.reduce f xs ≡ Sum.reduce f ys
sum-↭ = Sum.reduce-↭

{-# OPTIONS --without-K --safe #-}

-- Proof-carrying rewrites: a result, a proof that it is equivalent to the
-- input, and a trace of the laws applied.
--
--   * `fuseCuts`: nested cuts become one conjunction.
--   * `share`: sibling analyses under the same channel, cut, scale factor or
--     variation are merged under one copy of it.
--
-- Both preserve every histogram (`Semantics.≋-observe`). They do NOT preserve
-- cutflows, and they may reorder the histogram indices of a `Plan`, so compare
-- compiled outputs by histogram name.
module HEP.Transform.Rewrite where

open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Properties using () renaming (_≟_ to _≟ᴺ_)
open import Data.Nat.Show using (show)
open import Data.String.Base using (String) renaming (_++_ to _++ₛ_)
import Data.String.Properties as StrP
open import Relation.Binary.PropositionalEquality using (refl)
open import Relation.Nullary.Decidable.Core using (yes; no)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Equality
open import HEP.DSL.Show using (showExpr)
open import HEP.Semantics
open import HEP.Semantics.Laws

private
  variable
    Γ : Schema

record Rewrite {Γ} (a : Analysis Γ) : Set where
  constructor rewritten
  field
    result : Analysis Γ
    proof  : a ≋ result
    trace  : List String

open Rewrite public

private
  keep : (a : Analysis Γ) → Rewrite a
  keep a = rewritten a ≋-refl []

  -- Continue rewriting the result.
  andThen : {a : Analysis Γ} (r : Rewrite a) → Rewrite (result r) → Rewrite a
  andThen (rewritten _ p s) (rewritten b q t) = rewritten b (≋-trans p q) (s ++ t)

------------------------------------------------------------------------
-- Cut fusion
------------------------------------------------------------------------

private
  fuse : (c : Expr Γ bool) (a : Analysis Γ) → Rewrite (when c a)
  fuse c (when d a) =
    rewritten (when (andB c d) a) when-when
      (("fuse cuts " ++ₛ showExpr c ++ₛ " and " ++ₛ showExpr d) ∷ [])
  fuse c a = keep (when c a)

fuseCuts : (a : Analysis Γ) → Rewrite a
fuseCuts empty = keep empty
fuseCuts (a ∥ b) =
  let rewritten a′ p s = fuseCuts a
      rewritten b′ q t = fuseCuts b
  in rewritten (a′ ∥ b′) (∥-cong p q) (s ++ t)
fuseCuts (channel n a) =
  let rewritten a′ p s = fuseCuts a
  in rewritten (channel n a′) (channel-cong n p) s
fuseCuts (when c a) =
  let rewritten a′ p s = fuseCuts a
  in andThen (rewritten (when c a′) (when-cong c p) s) (fuse c a′)
fuseCuts (branch c t f) =
  let rewritten t′ p s = fuseCuts t
      rewritten f′ q u = fuseCuts f
  in rewritten (branch c t′ f′) (branch-cong c p q) (s ++ u)
fuseCuts (withSF k w a) =
  let rewritten a′ p s = fuseCuts a
  in rewritten (withSF k w a′) (withSF-cong k w p) s
fuseCuts (withVar v a) =
  let rewritten a′ p s = fuseCuts a
  in rewritten (withVar v a′) (withVar-cong v p) s
fuseCuts (hist1D n x e) = keep (hist1D n x e)

------------------------------------------------------------------------
-- Sharing across a fan-out
------------------------------------------------------------------------

private
  -- Rearrangements of a `∥` chain.
  push : {x y ys r : Analysis Γ} → (x ∥ ys) ≋ r → (x ∥ (y ∥ ys)) ≋ (y ∥ r)
  push p = ≋-trans (≋-sym ∥-assoc)
             (≋-trans (∥-cong ∥-comm ≋-refl)
               (≋-trans ∥-assoc (∥-cong ≋-refl p)))

-- `merge x b` adds the siblings of `x`, one at a time, to the chain `b`,
-- combining each with the first compatible member. Combining recursively
-- merges the two bodies.
merge   : (x b : Analysis Γ) → Rewrite (x ∥ b)
insert  : (x b : Analysis Γ) → Rewrite (x ∥ b)
combine : (x y : Analysis Γ) → Maybe (Rewrite (x ∥ y))

merge empty b = rewritten b ∥-identityˡ []
merge (x₁ ∥ x₂) b =
  let rewritten c p s = merge x₂ b
      rewritten d q t = merge x₁ c
  in rewritten d (≋-trans ∥-assoc (≋-trans (∥-cong ≋-refl p) q)) (s ++ t)
merge x b = insert x b

insert x empty = rewritten x ∥-identityʳ []
insert x (y ∥ ys) with combine x y
... | just (rewritten z p s) =
  rewritten (z ∥ ys) (≋-trans (≋-sym ∥-assoc) (∥-cong p ≋-refl)) s
... | nothing =
  let rewritten r p s = insert x ys
  in rewritten (y ∥ r) (push p) s
insert x y with combine x y
... | just r  = r
... | nothing = keep (x ∥ y)

combine (channel s a) (channel t b) with s StrP.≟ t
... | no _ = nothing
... | yes refl =
  let rewritten c p l = merge a b
  in just (rewritten (channel s c)
             (≋-trans (≋-sym (channel-∥ s)) (channel-cong s p))
             (("share channel " ++ₛ s) ∷ l))
combine (when c a) (when d b) with c ≟ᴱ d
... | nothing = nothing
... | just refl =
  let rewritten e p l = merge a b
  in just (rewritten (when c e)
             (≋-trans (≋-sym when-∥) (when-cong c p))
             (("share cut " ++ₛ showExpr c) ∷ l))
combine (withSF k v a) (withSF j w b) with k ≟ᴺ j | v ≟ᴱ w
... | yes refl | just refl =
  let rewritten c p l = merge a b
  in just (rewritten (withSF k v c)
             (≋-trans (≋-sym (withSF-∥ k v)) (withSF-cong k v p))
             (("share sf " ++ₛ show k ++ₛ " " ++ₛ showExpr v) ∷ l))
... | _ | _ = nothing
combine (withVar v a) (withVar u b) with v ≟ᴺ u
... | no _ = nothing
... | yes refl =
  let rewritten c p l = merge a b
  in just (rewritten (withVar v c)
             (≋-trans (≋-sym (withVar-∥ v)) (withVar-cong v p))
             (("share variation " ++ₛ show v) ∷ l))
combine _ _ = nothing

-- Apply sharing everywhere, innermost first.
share : (a : Analysis Γ) → Rewrite a
share empty = keep empty
share (a ∥ b) =
  let rewritten a′ p s = share a
      rewritten b′ q t = share b
  in andThen (rewritten (a′ ∥ b′) (∥-cong p q) (s ++ t)) (merge a′ b′)
share (channel n a) =
  let rewritten a′ p s = share a
  in rewritten (channel n a′) (channel-cong n p) s
share (when c a) =
  let rewritten a′ p s = share a
  in rewritten (when c a′) (when-cong c p) s
share (branch c t f) =
  let rewritten t′ p s = share t
      rewritten f′ q u = share f
  in rewritten (branch c t′ f′) (branch-cong c p q) (s ++ u)
share (withSF k w a) =
  let rewritten a′ p s = share a
  in rewritten (withSF k w a′) (withSF-cong k w p) s
share (withVar v a) =
  let rewritten a′ p s = share a
  in rewritten (withVar v a′) (withVar-cong v p) s
share (hist1D n x e) = keep (hist1D n x e)

optimise : (a : Analysis Γ) → Rewrite a
optimise a =
  let r = share a
  in andThen r (fuseCuts (result r))

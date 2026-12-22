{-# OPTIONS --without-K --safe #-}

-- What a step means, and the laws of `via`.
--
--   * `stepM k` is an arrow of `HEP.Category.Bag`: a row goes to a bag of
--     weighted rows. `step-⨾`: composition of steps is composition of arrows.
--   * `via-meaning`: the fills of `via k a` are the fills of `a` over that bag,
--     in the same order.
--   * `via-cong`, `via-empty`, `via-∥`: `via k` preserves equivalence and the
--     monoid of analyses (for fills: a counted step under `∥` counts twice).
module HEP.Semantics.Step where

open import Data.Bool.Base using (true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; concatMap)
import Data.List.Properties as LP
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 1ℚ; _*_)
import Data.Rational.Properties as ℚP
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Step
open import HEP.DSL.Variations using (Universe)
open import HEP.Backend.Eval
open import HEP.Category.Bag
open import HEP.Semantics
open import HEP.Semantics.Laws

private variable
  Γ Δ Θ : Schema

stepM : Step Γ Δ → Universe → Row Γ → M (Row Δ)
stepM idˢ            u r = ret r
stepM (keep c k)     u r = if evalExpr u r c then stepM k u r else []
stepM (count _ k)    u r = stepM k u r
stepM (weigh _ w k)  u r = scale (evalExpr u r w) (stepM k u r)
stepM (enter {fs = fs} c es k) u r =
  concatMap (λ o → stepM k u (innerRow {fs} o (bindRow (evalExprs u r es) r)))
            (lookupRow r c)

step-⨾ : (k : Step Γ Δ) (l : Step Δ Θ) → ∀ u r
       → stepM (k ⨾ l) u r ≡ (stepM k u r >>= stepM l u)
step-⨾ idˢ l u r = sym (>>=-identityˡ r (stepM l u))
step-⨾ (keep c k) l u r with evalExpr u r c
... | true  = step-⨾ k l u r
... | false = refl
step-⨾ (count _ k) l u r = step-⨾ k l u r
step-⨾ (weigh _ w k) l u r =
  trans (cong (scale (evalExpr u r w)) (step-⨾ k l u r))
        (sym (scale->>= (evalExpr u r w) (stepM k u r) (stepM l u)))
step-⨾ (enter {fs = fs} c es k) l u r = over (lookupRow r c)
  where
    atObj = λ o → innerRow {fs} o (bindRow (evalExprs u r es) r)

    over : ∀ os → concatMap (λ o → stepM (k ⨾ l) u (atObj o)) os
                  ≡ (concatMap (λ o → stepM k u (atObj o)) os >>= stepM l u)
    over []       = refl
    over (o ∷ os) =
      trans (cong₂ _++_ (step-⨾ k l u (atObj o)) (over os))
            (sym (>>=-++ (stepM k u (atObj o)) _ (stepM l u)))

------------------------------------------------------------------------
-- The fills after a step
------------------------------------------------------------------------

private
  -- The fills of `a` over a bag of rows, under `ctx`.
  over : Analysis Δ → EvalCtx Γ → M (Row Δ) → List FillRecord
  over a ctx = concatMap λ (w , r) →
    ⟦ a ⟧ (mkCtx r (ctxPath ctx) (ctxWeight ctx * w) (ctxVar ctx))

  over-ret : (a : Analysis Γ) (ctx : EvalCtx Γ) → over a ctx (ret (ctxRow ctx)) ≡ ⟦ a ⟧ ctx
  over-ret a ctx =
    trans (LP.++-identityʳ _)
          (cong (λ w → ⟦ a ⟧ (record ctx { ctxWeight = w })) (ℚP.*-identityʳ _))

  over-scale : ∀ (a : Analysis Δ) (ctx : EvalCtx Γ) v (m : M (Row Δ))
             → over a ctx (scale v m)
               ≡ over a (record ctx { ctxWeight = ctxWeight ctx * v }) m
  over-scale a ctx v m =
    trans (LP.concatMap-map _ _ m)
          (LP.concatMap-cong
            (λ (w , r) → cong (λ z → ⟦ a ⟧ (mkCtx r (ctxPath ctx) z (ctxVar ctx)))
                              (sym (ℚP.*-assoc (ctxWeight ctx) v w))) m)

via-meaning : (k : Step Γ Δ) (a : Analysis Δ) (ctx : EvalCtx Γ)
            → ⟦ via k a ⟧ ctx
              ≡ concatMap (λ (w , r) →
                  ⟦ a ⟧ (mkCtx r (ctxPath ctx) (ctxWeight ctx * w) (ctxVar ctx)))
                  (stepM k (ctxVar ctx) (ctxRow ctx))
via-meaning idˢ a ctx = sym (over-ret a ctx)
via-meaning (keep c k) a ctx with evalIn ctx c
... | true  = via-meaning k a ctx
... | false = refl
via-meaning (count _ k) a ctx = via-meaning k a ctx
via-meaning (weigh _ w k) a ctx =
  trans (via-meaning k a _)
        (sym (over-scale a ctx (evalIn ctx w) (stepM k (ctxVar ctx) (ctxRow ctx))))
via-meaning (enter {fs = fs} c es k) a ctx = loop (lookupRow (ctxRow ctx) c)
  where
    atObj = λ o → innerRow {fs} o (bindRow (evalExprs (ctxVar ctx) (ctxRow ctx) es) (ctxRow ctx))

    loop : ∀ os
         → concatMap (λ o → ⟦ via k a ⟧ (mkCtx (atObj o) (ctxPath ctx) (ctxWeight ctx) (ctxVar ctx))) os
           ≡ over a ctx (concatMap (λ o → stepM k (ctxVar ctx) (atObj o)) os)
    loop []       = refl
    loop (o ∷ os) =
      trans (cong₂ _++_ (via-meaning k a _) (loop os))
            (sym (LP.concatMap-++ _ (stepM k (ctxVar ctx) (atObj o)) _))

------------------------------------------------------------------------
-- `via k` preserves the structure of analyses
------------------------------------------------------------------------

via-cong : (k : Step Γ Δ) {a b : Analysis Δ} → a ≋ b → via k a ≋ via k b
via-cong idˢ            p = p
via-cong (keep c k)     p = guard-cong c (via-cong k p)
via-cong (count c k)    p = ∥-cong ≋-refl (via-cong k p)
via-cong (weigh s w k)  p = withSF-cong s w (via-cong k p)
via-cong (enter c es k) p = each-cong c es (via-cong k p)

via-empty : (k : Step Γ Δ) → via k empty ≋ empty
via-empty idˢ            = ≋-refl
via-empty (keep c k)     = ≋-trans (guard-cong c (via-empty k)) guard-empty
via-empty (count c k)    = mk≋ λ ctx → at (via-empty k) ctx
via-empty (weigh s w k)  = ≋-trans (withSF-cong s w (via-empty k)) (exact λ _ → refl)
via-empty (enter c es k) = ≋-trans (each-cong c es (via-empty k)) (each-empty c es)

via-∥ : (k : Step Γ Δ) {a b : Analysis Δ} → via k (a ∥ b) ≋ (via k a ∥ via k b)
via-∥ idˢ            = ≋-refl
via-∥ (keep c k)     = ≋-trans (guard-cong c (via-∥ k)) guard-∥
via-∥ (count c k)    = mk≋ λ ctx → at (via-∥ k) ctx
via-∥ (weigh s w k)  = ≋-trans (withSF-cong s w (via-∥ k)) (withSF-∥ s w)
via-∥ (enter c es k) = ≋-trans (each-cong c es (via-∥ k)) (each-∥ c es)

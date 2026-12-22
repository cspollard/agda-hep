{-# OPTIONS --without-K --safe #-}

-- The surface syntax in the free presheaf: `embed`.
--
--   * `embed` respects renaming (`mean-rename`): if `r` reads `r′` through `ρ`,
--     then `embed (renameᵃ ρ a)` means on `r` what `embed a` means on `r′`,
--     record for record and in the same order. They are not equal as terms: the
--     expressions in them differ.
--   * `embed` takes `via k` of a step to the action of the chain `stepᵗ k`. For
--     a step with no arrow the two terms are equal (`embed-via-free`). With an
--     arrow they are not, and `≈ᵗ` does not identify them, since `along f a`
--     renames `a` and binds the values of `f`, two generators' worth of syntax
--     for the one generator `arr f`. Their meanings are equal (`embed-via`).
module HEP.Semantics.Mean.Embed where

open import Data.Bool.Base using (Bool; if_then_else_)
open import Data.List.Base using (List; []; _∷_; [_]; _++_; concatMap)
import Data.List.Properties as LP
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; _*_)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_; _◅◅_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)

open import HEP.DSL.Types
import HEP.DSL.Analysis as D
open import HEP.DSL.Analysis using (Expr; Exprs; done; _≔_⨾_)
open import HEP.DSL.Arrow
open import HEP.DSL.Rename
open import HEP.DSL.Step using (Step; idˢ; keep; weigh; arr; _⨾_; via; along)
open import HEP.DSL.Variations using (Universe)
open import HEP.Backend.Eval
open import HEP.Semantics.Arrow
open import HEP.Semantics.Rename
  using (Reads; rename-eval; renames-eval; inner-reads; under-reads)
open import HEP.Semantics.Step using (ArrowFree)
open import HEP.Semantics.Transport using (arrow-reads)
open import HEP.Semantics.Weighted
open import HEP.Semantics.Generators
open import HEP.Semantics.Mean
open import HEP.Semantics.Observe using (module Output)

open Output Bag using (add)

private variable
  Γ Δ Θ : Schema
  vs fs : Fields

------------------------------------------------------------------------
-- The embedding
------------------------------------------------------------------------

private
  bound : Exprs Γ vs → Γ ⇒ Δ → Γ ⇒ (vars vs ++ Δ)
  bound done         f = f
  bound (_ ≔ e ⨾ es) f = e ∷ᵉ bound es f

-- The arrow that puts the values of `es` in front of the columns.
values : Exprs Γ vs → Γ ⇒ (vars vs ++ Γ)
values es = bound es idᵃ

values-row : (es : Exprs Γ vs) → ∀ u r → ⟦ values es ⟧⇒ u r ≡ bindRow (evalExprs u r es) r
values-row done         u r = arrow-id u r
values-row (_ ≔ e ⨾ es) u r = cong (_ ∷_) (values-row es u r)

embed : D.Analysis Γ → Term Γ
embed D.empty          = none
embed (a D.∥ b)        = embed a ⊕ embed b
embed (D.channel s a)  = act (within s) (embed a)
embed (D.guard c a)    = act (keep c) (embed a)
embed (D.tally n c)    = leaf (tally n c)
embed (D.withSF _ v a) = act (weigh v) (embed a)
embed (D.hist1D h x e) = leaf (hist h x e)
embed (D.each {vs = vs} c es a) = act (arr (values es)) (act (over (past vs c)) (embed a))
embed (D.bind es a)    = act (arr (values es)) (embed a)

mean-bind : ∀ u (es : Exprs Γ vs) a w r
          → mean u (embed (D.bind es a)) w r ≡ mean u (embed a) w (bindRow (evalExprs u r es) r)
mean-bind u es a w r =
  trans (mean-arr u (values es) (embed a) w r) (cong (mean u (embed a) w) (values-row es u r))

mean-each : ∀ u (c : Ref Γ (objs fs)) (es : Exprs Γ vs) a w r
          → mean u (embed (D.each c es a)) w r
            ≡ concatMap (λ o → mean u (embed a) w (innerRow o (bindRow (evalExprs u r es) r)))
                        (lookupRow r c)
mean-each {vs = vs} u c es a w r =
  trans (mean-arr u (values es) (act (over (past vs c)) (embed a)) w r)
    (trans (cong (mean u (act (over (past vs c)) (embed a)) w) (values-row es u r))
      (trans (mean-over u (past vs c) (embed a) w r′)
             (cong (concatMap (λ o → mean u (embed a) w (innerRow o r′)))
                   (lookup-past vs (evalExprs u r es) r c))))
  where r′ = bindRow (evalExprs u r es) r

------------------------------------------------------------------------
-- Renaming
------------------------------------------------------------------------

mean-rename : ∀ u (ρ : Ren Γ Δ) r r′ → Reads ρ r r′ → (a : D.Analysis Δ) → ∀ w
            → mean u (embed (renameᵃ ρ a)) w r ≡ mean u (embed a) w r′
mean-rename u ρ r r′ q D.empty w = trans (mean-none u w r) (sym (mean-none u w r′))
mean-rename u ρ r r′ q (a D.∥ b) w =
  trans (mean-⊕ u (embed (renameᵃ ρ a)) (embed (renameᵃ ρ b)) w r)
    (trans (cong₂ _++_ (mean-rename u ρ r r′ q a w) (mean-rename u ρ r r′ q b w))
           (sym (mean-⊕ u (embed a) (embed b) w r′)))
mean-rename u ρ r r′ q (D.channel s a) (p , w) =
  trans (mean-within u s (embed (renameᵃ ρ a)) p w r)
    (trans (mean-rename u ρ r r′ q a _) (sym (mean-within u s (embed a) p w r′)))
mean-rename u ρ r r′ q (D.guard c a) w =
  trans (mean-keep u (rename ρ c) (embed (renameᵃ ρ a)) w r)
    (trans (cong₂ (λ b l → if b then l else [])
                  (rename-eval u ρ r r′ q c) (mean-rename u ρ r r′ q a w))
           (sym (mean-keep u c (embed a) w r′)))
mean-rename u ρ r r′ q (D.tally n c) (p , w) =
  trans (mean-leaf u (tally n (rename ρ c)) (p , w) r)
    (trans (cong (λ b → [ ticked p n b w ]) (rename-eval u ρ r r′ q c))
           (sym (mean-leaf u (tally n c) (p , w) r′)))
mean-rename u ρ r r′ q (D.withSF k v a) (p , w) =
  trans (mean-weigh u (rename ρ v) (embed (renameᵃ ρ a)) p w r)
    (trans (cong (λ x → mean u (embed (renameᵃ ρ a)) (p , w * x) r) (rename-eval u ρ r r′ q v))
      (trans (mean-rename u ρ r r′ q a _) (sym (mean-weigh u v (embed a) p w r′))))
mean-rename u ρ r r′ q (D.hist1D h x e) (p , w) =
  trans (mean-leaf u (hist h x (rename ρ e)) (p , w) r)
    (trans (cong (λ v → [ filled p h x v w ]) (rename-eval u ρ r r′ q e))
           (sym (mean-leaf u (hist h x e) (p , w) r′)))
mean-rename u ρ r r′ q (D.bind {vs} es a) w =
  trans (mean-bind u (renames ρ es) (renameᵃ (underʳ vs ρ) a) w r)
    (trans (cong (λ v → mean u (embed (renameᵃ (underʳ vs ρ) a)) w (bindRow v r))
                 (renames-eval u ρ r r′ q es))
      (trans (mean-rename u (underʳ vs ρ) _ _
                (under-reads vs ρ r r′ q (evalExprs u r′ es)) a w)
             (sym (mean-bind u es a w r′))))
mean-rename u ρ r r′ q (D.each {fs} {vs} c es a) w =
  trans (mean-each u (ren ρ c) (renames ρ es) (renameᵃ (innerʳ fs (underʳ vs ρ)) a) w r)
    (trans (cong (concatMap _) (q c))
      (trans (LP.concatMap-cong body (lookupRow r′ c)) (sym (mean-each u c es a w r′))))
  where
    body : ∀ o → mean u (embed (renameᵃ (innerʳ fs (underʳ vs ρ)) a)) w
                      (innerRow o (bindRow (evalExprs u r (renames ρ es)) r))
                 ≡ mean u (embed a) w (innerRow o (bindRow (evalExprs u r′ es) r′))
    body o =
      trans (cong (λ v → mean u (embed (renameᵃ (innerʳ fs (underʳ vs ρ)) a)) w
                              (innerRow o (bindRow v r)))
                  (renames-eval u ρ r r′ q es))
            (mean-rename u (innerʳ fs (underʳ vs ρ)) _ _
               (inner-reads fs (underʳ vs ρ) _ _
                  (under-reads vs ρ r r′ q (evalExprs u r′ es)) o)
               a w)

------------------------------------------------------------------------
-- Steps
------------------------------------------------------------------------

-- A step as a chain of generators. Scale-factor slots are dropped.
stepᵗ : Step Γ Δ → Γ ⇒ˢ Δ
stepᵗ idˢ           = ε
stepᵗ (keep c k)    = keep c ◅ stepᵗ k
stepᵗ (weigh _ w k) = weigh w ◅ stepᵗ k
stepᵗ (arr f k)     = arr f ◅ stepᵗ k

stepᵗ-⨾ : (k : Step Γ Δ) (l : Step Δ Θ) → stepᵗ (k ⨾ l) ≡ stepᵗ k ◅◅ stepᵗ l
stepᵗ-⨾ idˢ           l = refl
stepᵗ-⨾ (keep c k)    l = cong (keep c ◅_) (stepᵗ-⨾ k l)
stepᵗ-⨾ (weigh _ w k) l = cong (weigh w ◅_) (stepᵗ-⨾ k l)
stepᵗ-⨾ (arr f k)     l = cong (arr f ◅_) (stepᵗ-⨾ k l)

embed-via-free : (k : Step Γ Δ) → ArrowFree k → (a : D.Analysis Δ)
               → embed (via k a) ≡ actˢ (stepᵗ k) (embed a)
embed-via-free idˢ           _ a = refl
embed-via-free (keep c k)    p a = cong (act (keep c)) (embed-via-free k p a)
embed-via-free (weigh _ w k) p a = cong (act (weigh w)) (embed-via-free k p a)

-- What an arrow does to an analysis means what the generator `arr` does.
mean-along : ∀ u (f : Γ ⇒ Δ) (a : D.Analysis Δ) w r
           → mean u (embed (along f a)) w r ≡ mean u (act (arr f) (embed a)) w r
mean-along u f a w r =
  trans (mean-bind u (valuesOf f) (renameᵃ (columnsOf f) a) w r)
    (trans (mean-rename u (columnsOf f) _ _ (arrow-reads f u r) a w)
           (sym (mean-arr u f (embed a) w r)))

private
  -- The two terms are explicit: they cannot be read off the proof, in which
  -- `mean` has computed.
  act-cong-mean : ∀ u (g : Gen Γ Δ) (a b : Term Δ)
                → (∀ w r → mean u a w r ≡ mean u b w r)
                → ∀ w r → mean u (act g a) w r ≡ mean u (act g b) w r
  act-cong-mean u g a b p w r =
    trans (act-mean u g a w r) (trans (go (gen u g r)) (sym (act-mean u g b w r)))
    where
      go : ∀ m → add (mean u a) w m ≡ add (mean u b) w m
      go []            = refl
      go ((v , x) ∷ m) = cong₂ _++_ (p _ x) (go m)

embed-via : ∀ u (k : Step Γ Δ) (a : D.Analysis Δ) w r
          → mean u (embed (via k a)) w r ≡ mean u (actˢ (stepᵗ k) (embed a)) w r
embed-via u idˢ           a w r = refl
embed-via u (keep c k)    a w r =
  act-cong-mean u (keep c) (embed (via k a)) (actˢ (stepᵗ k) (embed a)) (embed-via u k a) w r
embed-via u (weigh _ v k) a w r =
  act-cong-mean u (weigh v) (embed (via k a)) (actˢ (stepᵗ k) (embed a)) (embed-via u k a) w r
embed-via u (arr f k)     a w r =
  trans (mean-along u f (via k a) w r)
        (act-cong-mean u (arr f) (embed (via k a)) (actˢ (stepᵗ k) (embed a)) (embed-via u k a) w r)

{-# OPTIONS --without-K --safe #-}

-- Today's `Analysis` in the free one: the fills of `Eval` are the image of its
-- meaning, in the same order.
module Embeds where

open import Data.Bool.Base using (true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; map; concatMap; foldl)
import Data.List.Properties as LP
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 1ℚ; _*_)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

open import HEP.DSL.Types
import HEP.DSL.Analysis as D
open import HEP.DSL.Analysis using (Exprs; done; _≔_⨾_)
open import HEP.DSL.Arrow
open import HEP.DSL.Variations using (Universe)
open import HEP.Backend.Eval
open import HEP.Semantics using (⟦_⟧)
open import HEP.Semantics.Arrow
open import HEP.DSL.Show using (showExpr)
open import HEPAnalyses

private variable
  Γ : Schema
  A : Set

values : ∀ {vs} → Exprs Γ vs → Γ ⇒ (vars vs ++ Γ)
values es = go es idᵃ
  where
    go : ∀ {Γ Δ vs} → Exprs Γ vs → Γ ⇒ Δ → Γ ⇒ (vars vs ++ Δ)
    go done         f = f
    go (_ ≔ e ⨾ es) f = e ∷ᵉ go es f

values-row : ∀ {vs} (es : Exprs Γ vs) u r → ⟦ values es ⟧⇒ u r ≡ bindRow (evalExprs u r es) r
values-row done         u r = arrow-id u r
values-row (_ ≔ e ⨾ es) u r = cong (_ ∷_) (values-row es u r)

beyond : ∀ vs {c} → Ref Γ c → Ref (vars vs ++ Γ) c
beyond []       x = x
beyond (_ ∷ vs) x = there (beyond vs x)

lookup-beyond : ∀ vs {c} (b : ORow vs) (r : Row Γ) (x : Ref Γ c)
              → lookupRow (bindRow b r) (beyond vs x) ≡ lookupRow r x
lookup-beyond []       []      r x = refl
lookup-beyond (_ ∷ vs) (_ ∷ b) r x = lookup-beyond vs b r x

embed : D.Analysis Γ → Analysis Γ
embed D.empty          = ∅
embed (a D.∥ b)        = embed a ∥ embed b
embed (D.channel s a)  = act (within s) (embed a)
embed (D.guard c a)    = act (keep c) (embed a)
embed (D.tally c)      = leaf (tally (showExpr c) c)
embed (D.withSF _ v a) = act (weigh v) (embed a)
embed (D.hist1D h x e) = leaf (hist h x e)
embed (D.each {vs = vs} c es a) = act (arr (values es)) (act (over (beyond vs c)) (embed a))
embed (D.bind es a)    = act (arr (values es)) (embed a)

at : List String → String
at = foldl joinPath ""

fills : Universe → Record → List FillRecord
fills u (filled p n x v w) = mkFill (joinPath (at p) n) u x v w ∷ []
fills u (ticked _ _ _ _)   = []

private
  open import Function.Base using (id)

  cm² : ∀ {A B C : Set} (f : B → List C) (g : A → List B) xs
      → concatMap f (concatMap g xs) ≡ concatMap (λ x → concatMap f (g x)) xs
  cm² f g []       = refl
  cm² f g (x ∷ xs) = trans (LP.concatMap-++ f (g x) _) (cong (concatMap f (g x) ++_) (cm² f g xs))

-- `add` for bags is `concatMap`.
open Output Bag using (add)

add-ones : (o : W → A → List Record) → ∀ w (xs : List A)
         → add o w (map (𝟏 ,_) xs) ≡ concatMap (o w) xs
add-ones o w []       = refl
add-ones o w (x ∷ xs) = cong₂ _++_ (cong (λ z → o z x) (·-idʳ w)) (add-ones o w xs)

add-single : (o : W → A → List Record) → ∀ w v (x : A) → add o w ((v , x) ∷ []) ≡ o (w · v) x
add-single o w v x = LP.++-identityʳ _

add-𝟏 : (o : W → A → List Record) → ∀ w (x : A) → add o w ((𝟏 , x) ∷ []) ≡ o w x
add-𝟏 o w x = trans (add-single o w 𝟏 x) (cong (λ z → o z x) (·-idʳ w))

-- One generator, on the nose.
act-mean : ∀ {Γ Δ} (g : Gen Γ Δ) (a : Analysis Δ) u w r
         → mean (act g a) u w r ≡ add (mean a u) w (gen g u r)
act-mean g a u w r = cong (add (mean a u) w) (>>=-idʳ (gen g u r))

embeds : (a : D.Analysis Γ) → ∀ u p w r
       → ⟦ a ⟧ (mkCtx r (at p) w u) ≡ concatMap (fills u) (mean (embed a) u (p , w) r)
embeds D.empty u p w r = refl
embeds (a D.∥ b) u p w r =
  trans (cong₂ _++_ (embeds a u p w r) (embeds b u p w r))
        (sym (LP.concatMap-++ (fills u) (mean (embed a) u (p , w) r) _))
embeds (D.channel s a) u p w r =
  trans (cong₂ (λ q v → ⟦ a ⟧ (mkCtx r q v u)) (sym (LP.foldl-++ joinPath "" p (s ∷ [])))
                                              (sym (ℚP.*-identityʳ w)))
    (trans (embeds a u (p ++ s ∷ []) (w * 1ℚ) r)
      (cong (concatMap (fills u))
        (sym (trans (act-mean (within s) (embed a) u (p , w) r)
                    (add-single (mean (embed a) u) (p , w) (s ∷ [] , 1ℚ) r)))))
embeds (D.guard c a) u p w r =
  trans (either (evalExpr u r c)) (cong (concatMap (fills u))
    (sym (act-mean (keep c) (embed a) u (p , w) r)))
  where
    either : ∀ b → (if b then ⟦ a ⟧ (mkCtx r (at p) w u) else [])
                   ≡ concatMap (fills u) (add (mean (embed a) u) (p , w) (if b then (𝟏 , r) ∷ [] else []))
    either true  = trans (embeds a u p w r)
                         (cong (concatMap (fills u)) (sym (add-𝟏 (mean (embed a) u) (p , w) r)))
    either false = refl
embeds (D.tally c) u p w r = refl
embeds (D.withSF k v a) u p w r =
  trans (cong (λ q → ⟦ a ⟧ (mkCtx r (at q) (w * evalExpr u r v) u)) (sym (LP.++-identityʳ p)))
    (trans (embeds a u (p ++ []) _ r)
      (cong (concatMap (fills u))
        (sym (trans (act-mean (weigh v) (embed a) u (p , w) r)
                    (add-single (mean (embed a) u) (p , w) ([] , evalExpr u r v) r)))))
embeds (D.hist1D h x e) u p w r = refl
embeds (D.bind es a) u p w r =
  trans (embeds a u p w _) (cong (concatMap (fills u))
    (sym (trans (act-mean (arr (values es)) (embed a) u (p , w) r)
      (trans (add-𝟏 (mean (embed a) u) (p , w) (⟦ values es ⟧⇒ u r))
             (cong (mean (embed a) u (p , w)) (values-row es u r))))))
embeds {Γ = Γ} (D.each {fs} {vs} c es a) u p w r =
  trans (LP.concatMap-cong (λ o → embeds a u p w _) (lookupRow r c))
    (trans (sym (cm² (fills u) _ (lookupRow r c)))
      (cong (concatMap (fills u)) (sym inside)))
  where
    r′ = bindRow (evalExprs u r es) r
    A′ = mean (embed a) u
    c′ = beyond vs c
    inside : mean (embed (D.each c es a)) u (p , w) r
             ≡ concatMap (λ o → A′ (p , w) (innerRow {fs} o r′)) (lookupRow r c)
    inside =
      trans (act-mean (arr (values es)) (act (over c′) (embed a)) u (p , w) r)
      (trans (add-𝟏 (mean (act (over c′) (embed a)) u) (p , w) (⟦ values es ⟧⇒ u r))
      (trans (cong (mean (act (over c′) (embed a)) u (p , w)) (values-row es u r))
      (trans (act-mean (over c′) (embed a) u (p , w) r′)
      (trans (cong (λ os → add A′ (p , w) (map (λ o → 𝟏 , innerRow {fs} o r′) os))
                   (lookup-beyond vs _ r c))
      (trans (cong (add A′ (p , w)) (LP.map-∘ (lookupRow r c)))
      (trans (add-ones A′ (p , w) (map (λ o → innerRow {fs} o r′) (lookupRow r c)))
             (LP.concatMap-map _ _ (lookupRow r c))))))))

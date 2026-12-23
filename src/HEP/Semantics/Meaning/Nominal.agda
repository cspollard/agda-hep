{-# OPTIONS --without-K --safe #-}

-- What a variation can change in `meaning`. It reaches the records of an event
-- only through the expressions that depend on it, by the facts of each
-- generator and leaf (`gen-unused`, `payload-unused`, `payload-blind` in
-- `HEP.Semantics.Constructs`):
--
--   * `meaning-unmentioned`: under a variation the analysis does not mention,
--     the bag of an event is the nominal one;
--   * `meaning-unselected`: under one that no cut or scale factor depends on,
--     only the observed values can differ, so a cutflow row is nominal
--     (`count-unselected`, `rowContent-unselected`);
--   * `meaning-unlisted`: under a variation that `variations` does not list, one
--     for which no universe is run, the bag is the nominal one, and so is every
--     bin and cutflow row (`binContent-unlisted`, `rowContent-unlisted`).
--
-- Nothing here depends on an evaluator.
module HEP.Semantics.Meaning.Nominal where

open import Data.Bool.Base using (false)
open import Data.List.Base using (List; []; _∷_; _++_; map; concatMap)
open import Data.List.Membership.Propositional using (_∉_)
import Data.List.Properties as LP
open import Data.Maybe.Base using (just; nothing)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ)
open import Data.String.Base using (String)
open import Data.Sum.Base as Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)

open import HEP.Core.Reducer
open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Dependence
  using (mentions; selects; observes; mentions-unlisted)
open import HEP.DSL.Generators using (usesᵍ)
open import HEP.DSL.Variations using (Universe; variations)
open import HEP.Semantics.Constructs
  using (gen-unused; payload-unused; payload-blind; unobserved)
open import HEP.Semantics.Generators using (gen)
open import HEP.Semantics.Output using (payloadˡ; place; fillᵖ; tickᵖ)
open import HEP.Semantics.Unused using (∨-false; ∨-falseʳ)
open import HEP.Semantics.Meaning
open import HEP.Semantics.Weighted using (_·_)
open import HEP.Semantics.Specification

open FreeAnalyses using (leaf; act)

private
  variable
    Γ : Schema

  module Cuts = Reduce countsR

-- Does `f` not look at the values of observables?
Blind : {B : Set} → (Record → B) → Set
Blind f = ∀ p w x → f (place p w x) ≡ f (place p w (unobserved x))

private
  -- The induction behind both statements: whatever `f` sees of the records is
  -- nominal if no cut or scale factor depends on `v`, and either no observable
  -- does or `f` does not look at observables.
  nominal
    : ∀ {B : Set} (f : Record → B) v (a : Analysis Γ)
    → selects v a ≡ false → Blind f ⊎ observes v a ≡ false → ∀ w r
    → map f (meaning (just v) a w r) ≡ map f (meaning nothing a w r)
  nominal f v empty _ _ w r =
    cong (map f) (trans (meaning-none (just v) w r) (sym (meaning-none nothing w r)))
  nominal f v (a ∥ b) q o w r =
    trans (cong (map f) (meaning-∥ (just v) a b w r))
      (trans (LP.map-++ f (meaning (just v) a w r) _)
        (trans (cong₂ _++_
                  (nominal f v a (∨-false (selects v a) q)
                                 (Sum.map₂ (∨-false (observes v a)) o) w r)
                  (nominal f v b (∨-falseʳ (selects v a) q)
                                 (Sum.map₂ (∨-falseʳ (observes v a)) o) w r))
          (trans (sym (LP.map-++ f (meaning nothing a w r) _))
                 (cong (map f) (sym (meaning-∥ nothing a b w r))))))
  nominal f v (leaf l) q o (p , w) r =
    trans (cong (map f) (meaning-leaf (just v) l (p , w) r))
      (trans (records-nominal o)
             (cong (map f) (sym (meaning-leaf nothing l (p , w) r))))
    where
      P = payloadˡ (just v) l r
      Q = payloadˡ nothing l r

      seen : Blind f → ∀ m → map f (map (place p w) m)
                             ≡ map (λ x → f (place p w x)) (map unobserved m)
      seen blind m =
        trans (sym (LP.map-∘ m))
          (trans (LP.map-cong (blind p w) m) (LP.map-∘ m))

      records-nominal : Blind f ⊎ observes v (leaf l) ≡ false
                      → map f (map (place p w) P) ≡ map f (map (place p w) Q)
      records-nominal (inj₁ blind) =
        trans (seen blind P)
          (trans (cong (map (λ x → f (place p w x))) (payload-blind v l r q))
                 (sym (seen blind Q)))
      records-nominal (inj₂ o′) =
        cong (λ m → map f (map (place p w) m)) (payload-unused v l r q o′)
  nominal f v (act g a) q o w r =
    trans (cong (map f) (meaning-act (just v) g a w r))
      (trans (LP.map-concatMap f _ (gen (just v) g r))
        (trans (LP.concatMap-cong
                  (λ (v′ , x) → nominal f v a (∨-falseʳ (usesᵍ v g) q) o (w · v′) x)
                  (gen (just v) g r))
          (trans (cong (concatMap _) (gen-unused v g r (∨-false (usesᵍ v g) q)))
            (trans (sym (LP.map-concatMap f _ (gen nothing g r)))
                   (cong (map f) (sym (meaning-act nothing g a w r)))))))

meaning-unmentioned
  : ∀ v (a : Analysis Γ) → mentions v a ≡ false → ∀ p w r
  → meaning (just v) a (p , w) r ≡ meaning nothing a (p , w) r
meaning-unmentioned v a q p w r =
  trans (sym (LP.map-id _))
    (trans (nominal (λ x → x) v a (∨-false (selects v a) q)
                    (inj₂ (∨-falseʳ (selects v a) q)) (p , w) r)
           (LP.map-id _))

------------------------------------------------------------------------
-- Cutflow rows: ticks ignore observables
------------------------------------------------------------------------

-- A record without the value it observed.
blanked : Record → Record
blanked (filled p n x _ w) = filled p n x 0ℚ w
blanked (ticked p n q w)   = ticked p n q w

blanked-blind : Blind blanked
blanked-blind p w (fillᵖ _ _ _) = refl
blanked-blind p w (tickᵖ _ _)   = refl

meaning-unselected
  : ∀ v (a : Analysis Γ) → selects v a ≡ false → ∀ w r
  → map blanked (meaning (just v) a w r) ≡ map blanked (meaning nothing a w r)
meaning-unselected v a q = nominal blanked v a q (inj₁ blanked-blind)

private
  count-blanked : ∀ K m → count K (map blanked m) ≡ count K m
  count-blanked K m =
    trans (Cuts.reduce-map (pick K) blanked m) (Cuts.reduce-cong same m)
    where
      same : ∀ x → pick K (blanked x) ≡ pick K x
      same (filled _ _ _ _ _) = refl
      same (ticked _ _ _ _)   = refl

count-unselected
  : ∀ v (a : Analysis Γ) → selects v a ≡ false → ∀ K p w r
  → count K (meaning (just v) a (p , w) r) ≡ count K (meaning nothing a (p , w) r)
count-unselected v a q K p w r =
  trans (sym (count-blanked K (meaning (just v) a (p , w) r)))
    (trans (cong (count K) (meaning-unselected v a q (p , w) r))
           (count-blanked K (meaning nothing a (p , w) r)))

rowContent-unselected
  : ∀ (a : Analysis Γ) v → selects v a ≡ false → ∀ K es
  → rowContent (just v) a K es ≡ rowContent nothing a K es
rowContent-unselected a v q K es =
  trans (Cuts.reduce-map (count K) (meaningEvent (just v) a) es)
    (trans (Cuts.reduce-cong (λ e → count-unselected v a q K [] (weight e) (row e)) es)
           (sym (Cuts.reduce-map (count K) (meaningEvent nothing a) es)))

------------------------------------------------------------------------
-- The universes that are not run
------------------------------------------------------------------------

meaning-unlisted
  : ∀ v (a : Analysis Γ) → v ∉ variations a → ∀ p w r
  → meaning (just v) a (p , w) r ≡ meaning nothing a (p , w) r
meaning-unlisted v a n = meaning-unmentioned v a (mentions-unlisted v a n)

private
  events-unlisted
    : ∀ v (a : Analysis Γ) → v ∉ variations a → ∀ es
    → map (meaningEvent (just v) a) es ≡ map (meaningEvent nothing a) es
  events-unlisted v a n =
    LP.map-cong (λ e → meaning-unlisted v a n [] (weight e) (row e))

binContent-unlisted
  : ∀ v (a : Analysis Γ) → v ∉ variations a → ∀ h b es
  → binContent (just v) a h b es ≡ binContent nothing a h b es
binContent-unlisted v a n h b es = cong (binOfBags h b) (events-unlisted v a n es)

rowContent-unlisted
  : ∀ v (a : Analysis Γ) → v ∉ variations a → ∀ K es
  → rowContent (just v) a K es ≡ rowContent nothing a K es
rowContent-unlisted v a n K es = cong (rowOfBags K) (events-unlisted v a n es)

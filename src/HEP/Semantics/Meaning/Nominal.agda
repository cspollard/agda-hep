{-# OPTIONS --without-K --safe #-}

-- What a variation can change in `meaning`. A point reaches the records of an
-- event only through the expressions that depend on it, by the facts of each
-- generator and leaf (`gen-unused`, `payload-unused`, `payload-blind`,
-- `gen-agree`, `payload-agree` in `HEP.Semantics.Constructs`):
--
--   * `meaning-agree`: points that agree on every parameter the analysis
--     mentions give the same bag;
--   * `meaning-unmentioned`: at a point whose variations the analysis does not
--     use, the bag of an event is the nominal one;
--   * `meaning-unselected`: at one that no cut or scale factor depends on,
--     only the observed values can differ, so a cutflow row is nominal
--     (`count-unselected`, `rowContent-unselected`);
--   * `meaning-unlisted`: at a point where no shift that `variations` lists is
--     active, the bag is the nominal one, and so is every bin and cutflow row
--     (`binContent-unlisted`, `rowContent-unlisted`).
--
-- Nothing here depends on an evaluator.
module HEP.Semantics.Meaning.Nominal where

open import Data.Bool.Base using (false)
open import Data.List.Base using (List; []; _∷_; _++_; map; concatMap)
import Data.List.Properties as LP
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
open import HEP.DSL.Generators using (usesᵍ; varsᵍ; varsˡ)
open import HEP.DSL.Point using (Point; nominal; Idle; Agree; agreeˡ; agreeʳ)
open import HEP.DSL.Variations using (variations)
open import HEP.Semantics.Constructs
  using (gen-unused; payload-unused; payload-blind; unobserved; gen-agree; payload-agree)
open import HEP.Semantics.Generators using (gen)
open import HEP.Semantics.Output using (payloadˡ; place; fillᵖ; tickᵖ; notedᵖ; filled; ticked; noted)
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
  -- nominal if no cut or scale factor depends on `π`, and either no observable
  -- does or `f` does not look at observables.
  at-nominal
    : ∀ {B : Set} (f : Record → B) π (a : Analysis Γ)
    → selects π a ≡ false → Blind f ⊎ observes π a ≡ false → ∀ w r
    → map f (meaning π a w r) ≡ map f (meaning nominal a w r)
  at-nominal f π empty _ _ w r =
    cong (map f) (trans (meaning-none π w r) (sym (meaning-none nominal w r)))
  at-nominal f π (a ∥ b) q o w r =
    trans (cong (map f) (meaning-∥ π a b w r))
      (trans (LP.map-++ f (meaning π a w r) _)
        (trans (cong₂ _++_
                  (at-nominal f π a (∨-false (selects π a) q)
                                 (Sum.map₂ (∨-false (observes π a)) o) w r)
                  (at-nominal f π b (∨-falseʳ (selects π a) q)
                                 (Sum.map₂ (∨-falseʳ (observes π a)) o) w r))
          (trans (sym (LP.map-++ f (meaning nominal a w r) _))
                 (cong (map f) (sym (meaning-∥ nominal a b w r))))))
  at-nominal f π (leaf l) q o (p , w) r =
    trans (cong (map f) (meaning-leaf π l (p , w) r))
      (trans (records-nominal o)
             (cong (map f) (sym (meaning-leaf nominal l (p , w) r))))
    where
      P = payloadˡ π l r
      Q = payloadˡ nominal l r

      seen : Blind f → ∀ m → map f (map (place p w) m)
                             ≡ map (λ x → f (place p w x)) (map unobserved m)
      seen blind m =
        trans (sym (LP.map-∘ m))
          (trans (LP.map-cong (blind p w) m) (LP.map-∘ m))

      records-nominal : Blind f ⊎ observes π (leaf l) ≡ false
                      → map f (map (place p w) P) ≡ map f (map (place p w) Q)
      records-nominal (inj₁ blind) =
        trans (seen blind P)
          (trans (cong (map (λ x → f (place p w x))) (payload-blind π l r q))
                 (sym (seen blind Q)))
      records-nominal (inj₂ o′) =
        cong (λ m → map f (map (place p w) m)) (payload-unused π l r q o′)
  at-nominal f π (act g a) q o w r =
    trans (cong (map f) (meaning-act π g a w r))
      (trans (LP.map-concatMap f _ (gen π g r))
        (trans (LP.concatMap-cong
                  (λ (v′ , x) → at-nominal f π a (∨-falseʳ (usesᵍ π g) q) o (w · v′) x)
                  (gen π g r))
          (trans (cong (concatMap _) (gen-unused π g r (∨-false (usesᵍ π g) q)))
            (trans (sym (LP.map-concatMap f _ (gen nominal g r)))
                   (cong (map f) (sym (meaning-act nominal g a w r)))))))

meaning-unmentioned
  : ∀ π (a : Analysis Γ) → mentions π a ≡ false → ∀ p w r
  → meaning π a (p , w) r ≡ meaning nominal a (p , w) r
meaning-unmentioned π a q p w r =
  trans (sym (LP.map-id _))
    (trans (at-nominal (λ x → x) π a (∨-false (selects π a) q)
                    (inj₂ (∨-falseʳ (selects π a) q)) (p , w) r)
           (LP.map-id _))

------------------------------------------------------------------------
-- Cutflow rows: ticks ignore observables
------------------------------------------------------------------------

-- A record without the value it observed.
blanked : Record → Record
blanked (filled p n x _ w) = filled p n x 0ℚ w
blanked (ticked p n q w)   = ticked p n q w
blanked (noted p n W y w)  = noted p n W y w

blanked-blind : Blind blanked
blanked-blind p w (fillᵖ _ _ _) = refl
blanked-blind p w (tickᵖ _ _)   = refl
blanked-blind p w (notedᵖ _ _ _) = refl

meaning-unselected
  : ∀ π (a : Analysis Γ) → selects π a ≡ false → ∀ w r
  → map blanked (meaning π a w r) ≡ map blanked (meaning nominal a w r)
meaning-unselected π a q = at-nominal blanked π a q (inj₁ blanked-blind)

private
  count-blanked : ∀ K m → count K (map blanked m) ≡ count K m
  count-blanked K m =
    trans (Cuts.reduce-map (pick K) blanked m) (Cuts.reduce-cong same m)
    where
      same : ∀ x → pick K (blanked x) ≡ pick K x
      same (filled _ _ _ _ _) = refl
      same (ticked _ _ _ _)   = refl
      same (noted _ _ _ _ _)  = refl

count-unselected
  : ∀ π (a : Analysis Γ) → selects π a ≡ false → ∀ K p w r
  → count K (meaning π a (p , w) r) ≡ count K (meaning nominal a (p , w) r)
count-unselected π a q K p w r =
  trans (sym (count-blanked K (meaning π a (p , w) r)))
    (trans (cong (count K) (meaning-unselected π a q (p , w) r))
           (count-blanked K (meaning nominal a (p , w) r)))

rowContent-unselected
  : ∀ (a : Analysis Γ) π → selects π a ≡ false → ∀ K es
  → rowContent π a K es ≡ rowContent nominal a K es
rowContent-unselected a π q K es =
  trans (Cuts.reduce-map (count K) (meaningEvent π a) es)
    (trans (Cuts.reduce-cong (λ e → count-unselected π a q K [] (weight e) (row e)) es)
           (sym (Cuts.reduce-map (count K) (meaningEvent nominal a) es)))

------------------------------------------------------------------------
-- Points that are not run
------------------------------------------------------------------------

meaning-unlisted
  : ∀ π (a : Analysis Γ) → Idle π (variations a) → ∀ p w r
  → meaning π a (p , w) r ≡ meaning nominal a (p , w) r
meaning-unlisted π a n = meaning-unmentioned π a (mentions-unlisted π a n)

private
  events-unlisted
    : ∀ π (a : Analysis Γ) → Idle π (variations a) → ∀ es
    → map (meaningEvent π a) es ≡ map (meaningEvent nominal a) es
  events-unlisted π a n =
    LP.map-cong (λ e → meaning-unlisted π a n [] (weight e) (row e))

binContent-unlisted
  : ∀ π (a : Analysis Γ) → Idle π (variations a) → ∀ h b es
  → binContent π a h b es ≡ binContent nominal a h b es
binContent-unlisted π a n h b es = cong (binOfBags h b) (events-unlisted π a n es)

rowContent-unlisted
  : ∀ π (a : Analysis Γ) → Idle π (variations a) → ∀ K es
  → rowContent π a K es ≡ rowContent nominal a K es
rowContent-unlisted π a n K es = cong (rowOfBags K) (events-unlisted π a n es)

------------------------------------------------------------------------
-- Points that agree on the parameters mentioned
------------------------------------------------------------------------

meaning-agree
  : ∀ π π′ (a : Analysis Γ) → Agree π π′ (variations a) → ∀ w r
  → meaning π a w r ≡ meaning π′ a w r
meaning-agree π π′ empty q w r =
  trans (meaning-none π w r) (sym (meaning-none π′ w r))
meaning-agree π π′ (a ∥ b) q w r =
  trans (meaning-∥ π a b w r)
    (trans (cong₂ _++_
              (meaning-agree π π′ a (agreeˡ (variations a) (variations b) q) w r)
              (meaning-agree π π′ b (agreeʳ (variations a) (variations b) q) w r))
           (sym (meaning-∥ π′ a b w r)))
meaning-agree π π′ (leaf l) q (p , w) r =
  trans (meaning-leaf π l (p , w) r)
    (trans (cong (map (place p w))
                 (payload-agree π π′ l r (agreeˡ (varsˡ l) [] q)))
           (sym (meaning-leaf π′ l (p , w) r)))
meaning-agree π π′ (act g a) q w r =
  trans (meaning-act π g a w r)
    (trans (LP.concatMap-cong
              (λ (v , x) → meaning-agree π π′ a
                             (agreeʳ (varsᵍ g) (variations a) q) (w · v) x)
              (gen π g r))
      (trans (cong (concatMap _)
                   (gen-agree π π′ g r (agreeˡ (varsᵍ g) (variations a) q)))
             (sym (meaning-act π′ g a w r))))

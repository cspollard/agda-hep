{-# OPTIONS --without-K --safe #-}

-- The evaluator `HEP.Backend.Eval` gives the fills of the specification
-- (`HEP.Semantics.Specification`), in the same order: in every context the
-- records of `meaning` that are fills (`embeds`), and hence for events and
-- streams `embeds-event`, `embeds-stream`.
module HEP.Semantics.Meaning.Eval where

open import Data.List.Base using (List; []; _∷_; [_]; _++_; map; concatMap; foldl)
open import Data.List.Relation.Binary.Permutation.Propositional
  using (↭-reflexive; ↭-sym; ↭-trans)
import Data.List.Properties as LP
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; _*_)
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.Category.Bag using (concatMap⁺)
open import HEP.Semantics.Generators using (gen)
open import HEP.Semantics.Output using (fillᵖ; tickᵖ; notedᵖ; payloadˡ; place)
open import HEP.DSL.Point using (Point)
open import HEP.DSL.Variations using (universes; defaultPoints)
open import HEP.Backend.Eval
open import HEP.Semantics using (⟦_⟧; _≋_; mk≋)
open import HEP.Semantics.Meaning
open import HEP.Semantics.Specification
open import HEP.Semantics.Specification public using (at; fills; meaningEvent)

open FreeAnalyses using (_≈ᵗ_; leaf; act)

private variable
  Γ Δ : Schema
  A B C : Set

at-within : ∀ p s → at (p ++ [ s ]) ≡ joinPath (at p) s
at-within p s = LP.foldl-++ joinPath "" p [ s ]

-- Looping over the results of a loop.
concatMap² : (f : B → List C) (g : A → List B) → ∀ xs
           → concatMap f (concatMap g xs) ≡ concatMap (λ x → concatMap f (g x)) xs
concatMap² f g []       = refl
concatMap² f g (x ∷ xs) =
  trans (LP.concatMap-++ f (g x) _) (cong (concatMap f (g x) ++_) (concatMap² f g xs))

at-++ : ∀ p q → at (p ++ q) ≡ foldl joinPath (at p) q
at-++ p q = LP.foldl-++ joinPath "" p q

private
  -- The path of a leaf's records enters its fills only joined.
  joined : ∀ u p w m → concatMap (fills u) (map (place [ at p ] w) m)
                       ≡ concatMap (fills u) (map (place p w) m)
  joined u p w []                = refl
  joined u p w (fillᵖ _ _ _ ∷ m) = cong (_ ∷_) (joined u p w m)
  joined u p w (tickᵖ _ _ ∷ m)   = joined u p w m
  joined u p w (notedᵖ _ _ _ ∷ m) = joined u p w m

embeds : (a : Analysis Γ) → ∀ u p w r
       → ⟦ a ⟧ (mkCtx r (at p) w u) ≡ concatMap (fills u) (meaning u a (p , w) r)
embeds empty u p w r = cong (concatMap (fills u)) (sym (meaning-none u (p , w) r))
embeds (a ∥ b) u p w r =
  trans (cong₂ _++_ (embeds a u p w r) (embeds b u p w r))
    (trans (sym (LP.concatMap-++ (fills u) (meaning u a (p , w) r) _))
           (cong (concatMap (fills u)) (sym (meaning-∥ u a b (p , w) r))))
embeds (leaf l) u p w r =
  trans (joined u p w (payloadˡ u l r))
        (cong (concatMap (fills u)) (sym (meaning-leaf u l (p , w) r)))
embeds (act g a) u p w r =
  trans (LP.concatMap-cong
          (λ ((q , v) , x) →
             trans (cong (λ s → ⟦ a ⟧ (mkCtx x s (w * v) u)) (sym (at-++ p q)))
                   (embeds a u (p ++ q) (w * v) x))
          (gen u g r))
    (trans (sym (concatMap² (fills u) _ (gen u g r)))
           (cong (concatMap (fills u)) (sym (meaning-act u g a (p , w) r))))

-- So analyses equal by the laws of the free presheaf fill the same. (`≋` does
-- not see cutflows; for those, `HEP.Semantics.Meaning.Equal`.)
≈ᵗ-≋ : {a b : Analysis Γ} → a ≈ᵗ b → a ≋ b
≈ᵗ-≋ {a = a} {b} q = mk≋ λ (mkCtx r path w u) →
  ↭-trans (↭-reflexive (embeds a u [ path ] w r))
    (↭-trans (concatMap⁺ (fills u) (meaning-≈ᵗ u q ([ path ] , w) r))
      (↭-sym (↭-reflexive (embeds b u [ path ] w r))))

embeds-event : (a : Analysis Γ) → ∀ vs e
             → evalUnder vs a e ≡ eventFillsUnder vs a e
embeds-event a vs e =
  LP.concatMap-cong (λ u → embeds a u [] (weight e) (row e)) (universes vs)

embeds-streamUnder : (a : Analysis Γ) → ∀ vs es
                   → evalStreamUnder vs a es ≡ streamFillsUnder vs a es
embeds-streamUnder a vs es = LP.concatMap-cong (embeds-event a vs) es

embeds-stream : (a : Analysis Γ) → ∀ es → evalStream a es ≡ streamFills a es
embeds-stream a = embeds-streamUnder a (defaultPoints a)

{-# OPTIONS --without-K --safe #-}

-- The evaluator `HEP.Backend.Eval` gives the fills of the specification
-- (`HEP.Semantics.Specification`), in the same order: in every context the
-- records of `meaning` that are fills (`embeds`), and hence for events and
-- streams `embeds-event`, `embeds-stream`.
module HEP.Semantics.Meaning.Eval where

open import Data.Bool.Base using (true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; [_]; _++_; concatMap)
import Data.List.Properties as LP
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; _*_)
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Generators using (histᵍ; tallyᵍ)
open import HEP.DSL.Variations using (Universe; universes; variations)
open import HEP.Backend.Eval
open import HEP.Semantics using (⟦_⟧)
open import HEP.Semantics.Meaning
open import HEP.Semantics.Specification
open import HEP.Semantics.Specification public using (at; fills; meaningEvent)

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

embeds : (a : Analysis Γ) → ∀ u p w r
       → ⟦ a ⟧ (mkCtx r (at p) w u) ≡ concatMap (fills u) (meaning u a (p , w) r)
embeds empty u p w r = cong (concatMap (fills u)) (sym (meaning-none u (p , w) r))
embeds (a ∥ b) u p w r =
  trans (cong₂ _++_ (embeds a u p w r) (embeds b u p w r))
    (trans (sym (LP.concatMap-++ (fills u) (meaning u a (p , w) r) _))
           (cong (concatMap (fills u)) (sym (meaning-∥ u a b (p , w) r))))
embeds (channel s a) u p w r =
  trans (cong (λ q → ⟦ a ⟧ (mkCtx r q w u)) (sym (at-within p s)))
    (trans (embeds a u (p ++ [ s ]) w r)
           (cong (concatMap (fills u)) (sym (meaning-within u s a p w r))))
embeds (guard c a) u p w r =
  trans (either (evalExpr u r c))
        (cong (concatMap (fills u)) (sym (meaning-keep u c a (p , w) r)))
  where
    either : ∀ b → (if b then ⟦ a ⟧ (mkCtx r (at p) w u) else [])
                   ≡ concatMap (fills u) (if b then meaning u a (p , w) r else [])
    either true  = embeds a u p w r
    either false = refl
embeds (tally n c) u p w r =
  cong (concatMap (fills u)) (sym (meaning-leaf u (tallyᵍ n c) (p , w) r))
embeds (withSF k v a) u p w r =
  trans (embeds a u p (w * evalExpr u r v) r)
        (cong (concatMap (fills u)) (sym (meaning-weigh u k v a p w r)))
embeds (hist1D h x e) u p w r =
  cong (concatMap (fills u)) (sym (meaning-leaf u (histᵍ h x e) (p , w) r))
embeds (along f a) u p w r =
  trans (embeds a u p w _) (cong (concatMap (fills u)) (sym (meaning-arr u f a (p , w) r)))
embeds (bind es a) u p w r =
  trans (embeds a u p w _) (cong (concatMap (fills u)) (sym (meaning-bind u es a (p , w) r)))
embeds (each c es a) u p w r =
  trans (LP.concatMap-cong (λ o → embeds a u p w _) (lookupRow r c))
    (trans (sym (concatMap² (fills u) _ (lookupRow r c)))
           (cong (concatMap (fills u)) (sym (meaning-each u c es a (p , w) r))))

embeds-event : (a : Analysis Γ) → ∀ vs e
             → evalUnder vs a e ≡ eventFillsUnder vs a e
embeds-event a vs e =
  LP.concatMap-cong (λ u → embeds a u [] (weight e) (row e)) (universes vs)

embeds-streamUnder : (a : Analysis Γ) → ∀ vs es
                   → evalStreamUnder vs a es ≡ streamFillsUnder vs a es
embeds-streamUnder a vs es = LP.concatMap-cong (embeds-event a vs) es

embeds-stream : (a : Analysis Γ) → ∀ es → evalStream a es ≡ streamFills a es
embeds-stream a = embeds-streamUnder a (variations a)

{-# OPTIONS --without-K --safe #-}

-- The fills of `HEP.Backend.Eval` are the image of `meaning`: the records that are
-- fills, in the same order (`embeds`, and for events and streams
-- `embeds-event`, `embeds-stream`).
module HEP.Semantics.Meaning.Eval where

open import Data.Bool.Base using (true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; [_]; _++_; concatMap; foldl)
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

private variable
  Γ Δ : Schema
  A B C : Set

-- A channel path, joined.
at : List String → String
at = foldl joinPath ""

at-within : ∀ p s → at (p ++ [ s ]) ≡ joinPath (at p) s
at-within p s = LP.foldl-++ joinPath "" p [ s ]

fills : Universe → Record → List FillRecord
fills u (filled p n x v w) = [ mkFill (joinPath (at p) n) u x v w ]
fills u (ticked _ _ _ _)   = []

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

-- The bag of one event.
meaningEvent : Universe → Analysis Γ → Event Γ → List Record
meaningEvent u a e = meaning u a ([] , weight e) (row e)

embeds-event : (a : Analysis Γ) → ∀ vs e
             → evalUnder vs a e
               ≡ concatMap (λ u → concatMap (fills u) (meaningEvent u a e)) (universes vs)
embeds-event a vs e =
  LP.concatMap-cong (λ u → embeds a u [] (weight e) (row e)) (universes vs)

embeds-stream : (a : Analysis Γ) → ∀ es
              → evalStream a es
                ≡ concatMap (λ e → concatMap (λ u → concatMap (fills u) (meaningEvent u a e))
                                             (universes (variations a)))
                            es
embeds-stream a es = LP.concatMap-cong (embeds-event a (variations a)) es

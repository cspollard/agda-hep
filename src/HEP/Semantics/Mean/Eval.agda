{-# OPTIONS --without-K --safe #-}

-- The fills of `HEP.Backend.Eval` are the image of `mean`: the records that are
-- fills, in the same order (`embeds`, and for events and streams
-- `embeds-event`, `embeds-stream`). So transport of fills follows from the
-- equations of `mean` (`fills-along`, beside
-- `HEP.Semantics.Transport.transport-fills`).
module HEP.Semantics.Mean.Eval where

open import Data.Bool.Base using (true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; [_]; _++_; concatMap; foldl)
import Data.List.Properties as LP
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; _*_)
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)

open import HEP.DSL.Types
import HEP.DSL.Analysis as D
open import HEP.DSL.Arrow using (_⇒_)
open import HEP.DSL.Step using (along)
open import HEP.DSL.Variations using (Universe; universes; variations)
open import HEP.Backend.Eval
open import HEP.Semantics using (⟦_⟧)
open import HEP.Semantics.Arrow using (⟦_⟧⇒)
open import HEP.Semantics.Generators using (act; arr; tally; hist)
open import HEP.Semantics.Mean
open import HEP.Semantics.Mean.Embed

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

private
  concatMap² : (f : B → List C) (g : A → List B) → ∀ xs
             → concatMap f (concatMap g xs) ≡ concatMap (λ x → concatMap f (g x)) xs
  concatMap² f g []       = refl
  concatMap² f g (x ∷ xs) =
    trans (LP.concatMap-++ f (g x) _) (cong (concatMap f (g x) ++_) (concatMap² f g xs))

embeds : (a : D.Analysis Γ) → ∀ u p w r
       → ⟦ a ⟧ (mkCtx r (at p) w u) ≡ concatMap (fills u) (mean u (embed a) (p , w) r)
embeds D.empty u p w r = cong (concatMap (fills u)) (sym (mean-none u (p , w) r))
embeds (a D.∥ b) u p w r =
  trans (cong₂ _++_ (embeds a u p w r) (embeds b u p w r))
    (trans (sym (LP.concatMap-++ (fills u) (mean u (embed a) (p , w) r) _))
           (cong (concatMap (fills u)) (sym (mean-⊕ u (embed a) (embed b) (p , w) r))))
embeds (D.channel s a) u p w r =
  trans (cong (λ q → ⟦ a ⟧ (mkCtx r q w u)) (sym (at-within p s)))
    (trans (embeds a u (p ++ [ s ]) w r)
           (cong (concatMap (fills u)) (sym (mean-within u s (embed a) p w r))))
embeds (D.guard c a) u p w r =
  trans (either (evalExpr u r c))
        (cong (concatMap (fills u)) (sym (mean-keep u c (embed a) (p , w) r)))
  where
    either : ∀ b → (if b then ⟦ a ⟧ (mkCtx r (at p) w u) else [])
                   ≡ concatMap (fills u) (if b then mean u (embed a) (p , w) r else [])
    either true  = embeds a u p w r
    either false = refl
embeds (D.tally n c) u p w r =
  cong (concatMap (fills u)) (sym (mean-leaf u (tally n c) (p , w) r))
embeds (D.withSF k v a) u p w r =
  trans (embeds a u p (w * evalExpr u r v) r)
        (cong (concatMap (fills u)) (sym (mean-weigh u v (embed a) p w r)))
embeds (D.hist1D h x e) u p w r =
  cong (concatMap (fills u)) (sym (mean-leaf u (hist h x e) (p , w) r))
embeds (D.bind es a) u p w r =
  trans (embeds a u p w _) (cong (concatMap (fills u)) (sym (mean-bind u es a (p , w) r)))
embeds (D.each c es a) u p w r =
  trans (LP.concatMap-cong (λ o → embeds a u p w _) (lookupRow r c))
    (trans (sym (concatMap² (fills u) _ (lookupRow r c)))
           (cong (concatMap (fills u)) (sym (mean-each u c es a (p , w) r))))

-- The bag of one event.
meanEvent : Universe → D.Analysis Γ → Event Γ → List Record
meanEvent u a e = mean u (embed a) ([] , weight e) (row e)

embeds-event : (a : D.Analysis Γ) → ∀ vs e
             → evalUnder vs a e
               ≡ concatMap (λ u → concatMap (fills u) (meanEvent u a e)) (universes vs)
embeds-event a vs e =
  LP.concatMap-cong (λ u → embeds a u [] (weight e) (row e)) (universes vs)

embeds-stream : (a : D.Analysis Γ) → ∀ es
              → evalStream a es
                ≡ concatMap (λ e → concatMap (λ u → concatMap (fills u) (meanEvent u a e))
                                             (universes (variations a)))
                            es
embeds-stream a es = LP.concatMap-cong (embeds-event a (variations a)) es

-- Transport of fills: `along f a` means `arr f` on `embed a` (`mean-along`,
-- which uses `mean-rename`, an induction on `a`), and `mean-arr` moves that to
-- the row.
fills-along : (f : Γ ⇒ Δ) (a : D.Analysis Δ) → ∀ r p w u
            → ⟦ along f a ⟧ (mkCtx r p w u) ≡ ⟦ a ⟧ (mkCtx (⟦ f ⟧⇒ u r) p w u)
fills-along f a r p w u =
  trans (embeds (along f a) u [ p ] w r)
    (trans (cong (concatMap (fills u))
             (trans (mean-along u f a ([ p ] , w) r) (mean-arr u f (embed a) ([ p ] , w) r)))
           (sym (embeds a u [ p ] w (⟦ f ⟧⇒ u r))))

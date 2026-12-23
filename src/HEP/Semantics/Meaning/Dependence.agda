{-# OPTIONS --without-K --safe #-}

-- What a variation can change in the specification.
--
-- `meaning` is a well-behaved fold (`meaning-is-fold`): it learns about an event
-- only from the values of the expressions, so the guarantees of
-- `HEP.Semantics.Dependence` hold of it.
--
--   * `meaning-unmentioned`: under a variation the analysis does not mention,
--     the bag of an event is the nominal one;
--   * `binContent-unreached`: a bin of a histogram that the variation does not
--     reach is the nominal one;
--   * `rowContent-unselected`: a cutflow row is the nominal one under a variation
--     that no cut or scale factor depends on, whatever it does to observables.
module HEP.Semantics.Meaning.Dependence where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List.Base
  using (List; []; _∷_; [_]; _++_; map; concatMap; filterᵇ)
import Data.List.Properties as LP
open import Data.Maybe.Base using (just; nothing)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; _*_)
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)

open import HEP.Core.Reducer
open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Algebra using (ValueAlg)
open import HEP.DSL.Dependence using (mentions; selects; reaches)
open import HEP.DSL.Generators using (histᵍ; tallyᵍ)
open import HEP.DSL.Variations using (Universe)
open import HEP.Semantics.Expr
open import HEP.Semantics.Dependence using (run; Blind; run-unmentioned; run-unselected)
open import HEP.Semantics.PerEvent using (bin-unreached)
open import HEP.Semantics.Meaning
open import HEP.Semantics.Specification
open import HEP.Semantics.Meaning.Core using (binState-content)

private
  variable
    Γ : Schema

  module Cuts = Reduce countsR

------------------------------------------------------------------------
-- `meaning` is a fold of values
------------------------------------------------------------------------

-- The records, given the channel path and the weight.
Records : Set
Records = List String → ℚ → List Record

meaningValue : ValueAlg Records
meaningValue = record
  { vEmpty  = λ _ _ → []
  ; vPar    = λ a b p w → a p w ++ b p w
  ; vChan   = λ s a p w → a (p ++ [ s ]) w
  ; vGuard  = λ _ q a p w → if q then a p w else []
  ; vTally  = λ n _ q p w → [ ticked p n q w ]
  ; vSF     = λ _ _ x a p w → a p (w * x)
  ; vHist1D = λ n x _ q p w → [ filled p n x q w ]
  ; vEach   = λ _ _ _ bodies p w → concatMap (λ s → s p w) bodies
  }

meaning-is-fold
  : ∀ u (a : Analysis Γ) p w r
  → meaning u a (p , w) r ≡ run meaningValue u r a p w
meaning-is-fold u empty p w r = meaning-none u (p , w) r
meaning-is-fold u (a ∥ b) p w r =
  trans (meaning-∥ u a b (p , w) r)
        (cong₂ _++_ (meaning-is-fold u a p w r) (meaning-is-fold u b p w r))
meaning-is-fold u (channel s a) p w r =
  trans (meaning-within u s a p w r) (meaning-is-fold u a (p ++ [ s ]) w r)
meaning-is-fold u (guard c a) p w r =
  trans (meaning-keep u c a (p , w) r)
        (cong (λ m → if evalExpr u r c then m else []) (meaning-is-fold u a p w r))
meaning-is-fold u (tally n c) p w r = meaning-leaf u (tallyᵍ n c) (p , w) r
meaning-is-fold u (withSF k v a) p w r =
  trans (meaning-weigh u k v a p w r) (meaning-is-fold u a p (w * evalExpr u r v) r)
meaning-is-fold u (hist1D n x e) p w r = meaning-leaf u (histᵍ n x e) (p , w) r
meaning-is-fold u (along f a) p w r =
  trans (meaning-arr u f a (p , w) r) (meaning-is-fold u a p w (⟦ f ⟧⇒ u r))
meaning-is-fold u (bind es a) p w r =
  trans (meaning-bind u es a (p , w) r)
        (meaning-is-fold u a p w (bindRow (evalExprs u r es) r))
meaning-is-fold u (each {fs} c es a) p w r =
  trans (meaning-each u c es a (p , w) r)
    (trans (LP.concatMap-cong (λ o → meaning-is-fold u a p w (object o)) (lookupRow r c))
           (sym (LP.concatMap-map (λ s → s p w) (λ o → run meaningValue u (object o) a)
                                  (lookupRow r c))))
  where
    object = λ o → innerRow {fs} o (bindRow (evalExprs u r es) r)

meaning-unmentioned
  : ∀ v (a : Analysis Γ) → mentions v a ≡ false → ∀ p w r
  → meaning (just v) a (p , w) r ≡ meaning nothing a (p , w) r
meaning-unmentioned v a q p w r =
  trans (meaning-is-fold (just v) a p w r)
    (trans (cong (λ s → s p w) (run-unmentioned meaningValue v r a q))
           (sym (meaning-is-fold nothing a p w r)))

------------------------------------------------------------------------
-- Histogram bins
------------------------------------------------------------------------

binContent-unreached
  : ∀ (a : Analysis Γ) v h → reaches a v h ≡ false → ∀ b es
  → binContent (just v) a h b es ≡ binContent nothing a h b es
binContent-unreached a v h q b es =
  trans (sym (binState-content a (just v) h b es))
    (trans (bin-unreached a v h q b es) (binState-content a nothing h b es))

------------------------------------------------------------------------
-- Cutflow rows: ticks alone, which ignore observables
------------------------------------------------------------------------

isTick : Record → Bool
isTick (filled _ _ _ _ _) = false
isTick (ticked _ _ _ _)   = true

tickValue : ValueAlg Records
tickValue = record meaningValue { vHist1D = λ _ _ _ _ _ _ → [] }

tickValue-blind : Blind tickValue
tickValue-blind n x e q q′ = refl

private
  ticks : List Record → List Record
  ticks = filterᵇ isTick

  ticks-++ : ∀ xs ys → ticks (xs ++ ys) ≡ ticks xs ++ ticks ys
  ticks-++ []                        ys = refl
  ticks-++ (filled _ _ _ _ _ ∷ xs) ys = ticks-++ xs ys
  ticks-++ (ticked p n q w ∷ xs)   ys = cong (ticked p n q w ∷_) (ticks-++ xs ys)

  fold-ticks
    : ∀ u (a : Analysis Γ) p w r
    → ticks (run meaningValue u r a p w) ≡ run tickValue u r a p w
  fold-ticks u empty p w r = refl
  fold-ticks u (a ∥ b) p w r =
    trans (ticks-++ (run meaningValue u r a p w) _)
          (cong₂ _++_ (fold-ticks u a p w r) (fold-ticks u b p w r))
  fold-ticks u (channel s a) p w r = fold-ticks u a (p ++ [ s ]) w r
  fold-ticks u (guard c a) p w r with evalExpr u r c
  ... | true  = fold-ticks u a p w r
  ... | false = refl
  fold-ticks u (tally n c) p w r = refl
  fold-ticks u (withSF k v a) p w r = fold-ticks u a p (w * evalExpr u r v) r
  fold-ticks u (hist1D n x e) p w r = refl
  fold-ticks u (along f a) p w r = fold-ticks u a p w (⟦ f ⟧⇒ u r)
  fold-ticks u (bind es a) p w r = fold-ticks u a p w (bindRow (evalExprs u r es) r)
  fold-ticks u (each {fs} c es a) p w r = over (lookupRow r c)
    where
      object = λ o → innerRow {fs} o (bindRow (evalExprs u r es) r)

      over : ∀ os
           → ticks (concatMap (λ s → s p w) (map (λ o → run meaningValue u (object o) a) os))
             ≡ concatMap (λ s → s p w) (map (λ o → run tickValue u (object o) a) os)
      over []       = refl
      over (o ∷ os) =
        trans (ticks-++ (run meaningValue u (object o) a p w) _)
              (cong₂ _++_ (fold-ticks u a p w (object o)) (over os))

  -- A count looks at the ticks only.
  count-ticks : ∀ K m → count K m ≡ count K (ticks m)
  count-ticks K = Cuts.reduce-filter (pick K) isTick none
    where
      none : ∀ x → isTick x ≡ false → pick K x ≡ Reducer.ε countsR
      none (filled _ _ _ _ _) _ = refl
      none (ticked _ _ _ _) ()

  count-fold : ∀ u K (a : Analysis Γ) p w r
             → count K (meaning u a (p , w) r) ≡ count K (run tickValue u r a p w)
  count-fold u K a p w r =
    trans (cong (count K) (meaning-is-fold u a p w r))
      (trans (count-ticks K (run meaningValue u r a p w))
             (cong (count K) (fold-ticks u a p w r)))

count-unselected
  : ∀ v (a : Analysis Γ) → selects v a ≡ false → ∀ K p w r
  → count K (meaning (just v) a (p , w) r) ≡ count K (meaning nothing a (p , w) r)
count-unselected v a q K p w r =
  trans (count-fold (just v) K a p w r)
    (trans (cong (λ s → count K (s p w))
                 (run-unselected tickValue tickValue-blind v r a q))
           (sym (count-fold nothing K a p w r)))

rowContent-unselected
  : ∀ (a : Analysis Γ) v → selects v a ≡ false → ∀ K es
  → rowContent (just v) a K es ≡ rowContent nothing a K es
rowContent-unselected a v q K es =
  trans (Cuts.reduce-map (count K) (meaningEvent (just v) a) es)
    (trans (Cuts.reduce-cong (λ e → count-unselected v a q K [] (weight e) (row e)) es)
           (sym (Cuts.reduce-map (count K) (meaningEvent nothing a) es)))

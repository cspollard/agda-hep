{-# OPTIONS --without-K --safe #-}

-- The core language: guarded, weighted emissions into reducers.
--
-- A program says, for one event, which items it adds to which outputs. A run
-- over many events is the reduction of all the items (`HEP.Core.Reducer`), so
-- nothing about chunking or ordering depends on the program. `Analysis` is the
-- language users write; `HEP.Core.Elaborate` translates it into this one.
--
-- A histogram bin keeps the events apart: it is `binState`, which ends each
-- event before adding. `histState` is the plain reduction, over fills.
module HEP.Core.Program where

open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; map; concatMap)
open import Data.List.Properties using (map-++)
open import Data.Nat.Base using (ℕ; _≡ᵇ_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ; 1ℚ; _*_)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)

open import HEP.DSL.Types
open import Data.List.Base using () renaming (_++_ to _++ˡ_)
open import HEP.DSL.Analysis using (Expr; Exprs)
open import HEP.DSL.Dependence using (sameHist)
open import HEP.DSL.Variations using (Universe)
open import HEP.Backend.Eval using (evalExpr; evalExprs; binOf)
open import HEP.Category.Fold using (BinMoments; mkMoments; sumw; sumwx)
open import HEP.Core.Reducer

-- The kinds of output. Each is a reducer, plus how one item enters it: the
-- static place (`Site`), the value the program supplies (`Arg`), the slot at
-- that place which the value selects (`index`) and its unweighted state
-- (`entry`).
data Summary : Set where
  moments : Summary   -- histogram bins
  counts  : Summary   -- cutflow rows

Site : Summary → Set
Site moments = String × Axis     -- histogram path and axis
Site counts  = ℕ                 -- cutflow row

Arg : Summary → BTy
Arg moments = num                -- the observable
Arg counts  = bool               -- the cut condition

reducer : Summary → Reducer
reducer moments = momentsR
reducer counts  = countsR

State : Summary → Set
State s = Reducer.State (reducer s)

index : ∀ s → Site s → ⟦ Arg s ⟧ᵀ → ℕ
index moments (_ , x) v = binOf x v
index counts  _       _ = 0

entry : ∀ s → ⟦ Arg s ⟧ᵀ → State s
entry moments v     = mkMoments 1ℚ 1ℚ v
entry counts  true  = mkCounts 1 0 1ℚ (Reducer.ε sumℚ)
entry counts  false = mkCounts 0 1 (Reducer.ε sumℚ) 1ℚ

data Program (Γ : Schema) : Set where
  skip  : Program Γ
  _&_   : Program Γ → Program Γ → Program Γ
  onlyIf : Expr Γ bool → Program Γ → Program Γ
  scale : Expr Γ num → Program Γ → Program Γ
  put   : (s : Summary) → Site s → Expr Γ (Arg s) → Program Γ
  forObjects  : ∀ {fs vs} → Ref Γ (objs fs) → Exprs Γ vs
        → Program (inner fs (vars vs ++ˡ Γ)) → Program Γ
  define  : ∀ {vs} → Exprs Γ vs → Program (vars vs ++ˡ Γ) → Program Γ

infixr 4 _&_

record Emission : Set where
  constructor emission
  field
    eSummary : Summary
    eSite    : Site eSummary
    eIndex   : ℕ
    eState   : State eSummary

open Emission public

private
  variable
    Γ : Schema

-- One event under one variation, carrying the weight down the tree.
run : Universe → Row Γ → ℚ → Program Γ → List Emission
run u r w skip        = []
run u r w (a & b)     = run u r w a ++ run u r w b
run u r w (onlyIf c a) = if evalExpr u r c then run u r w a else []
run u r w (scale v a) = run u r (w * evalExpr u r v) a
run u r w (put s k e) =
  let x = evalExpr u r e
  in emission s k (index s k x) (Reducer.act (reducer s) w (entry s x)) ∷ []
run u r w (forObjects {fs} c es a) =
  concatMap (λ o → run u (innerRow {fs} o (bindRow (evalExprs u r es) r)) w a) (lookupRow r c)
run u r w (define es a) = run u (bindRow (evalExprs u r es) r) w a

runStream : Universe → Program Γ → List (Event Γ) → List Emission
runStream u p = concatMap (λ e → run u (row e) (weight e) p)

-- The histogram sites a program can fill, read off the syntax.
histSites : Program Γ → List (String × Axis)
histSites skip                  = []
histSites (a & b)               = histSites a ++ histSites b
histSites (onlyIf c a)           = histSites a
histSites (scale v a)           = histSites a
histSites (put moments site e)  = site ∷ []
histSites (put counts k e)      = []
histSites (forObjects c es a)         = histSites a
histSites (define es a)           = histSites a

------------------------------------------------------------------------
-- Weights act on the output
------------------------------------------------------------------------

scaleEmission : ℚ → Emission → Emission
scaleEmission v (emission s k i x) = emission s k i (Reducer.act (reducer s) v x)

-- A common factor of the weight can be taken outside the whole program.
run-scale : ∀ u (r : Row Γ) v w (p : Program Γ)
          → run u r (v * w) p ≡ map (scaleEmission v) (run u r w p)
run-scale u r v w skip    = refl
run-scale u r v w (a & b) =
  trans (cong₂ _++_ (run-scale u r v w a) (run-scale u r v w b))
        (sym (map-++ (scaleEmission v) (run u r w a) (run u r w b)))
run-scale u r v w (onlyIf c a) with evalExpr u r c
... | true  = run-scale u r v w a
... | false = refl
run-scale u r v w (scale x a) =
  trans (cong (λ z → run u r z a) (ℚP.*-assoc v w (evalExpr u r x)))
        (run-scale u r v (w * evalExpr u r x) a)
run-scale u r v w (put s k e) =
  cong (λ z → emission s k _ z ∷ [])
       (sym (Reducer.act-act (reducer s) v w _))
run-scale u r v w (define es a) = run-scale u (bindRow (evalExprs u r es) r) v w a
run-scale u r v w (forObjects {fs} c es a) = over (lookupRow r c)
  where
    at : ORow fs → Row (inner fs _)
    at o = innerRow {fs} o (bindRow (evalExprs u r es) r)

    over : ∀ os → concatMap (λ o → run u (at o) (v * w) a) os
                  ≡ map (scaleEmission v) (concatMap (λ o → run u (at o) w a) os)
    over []       = refl
    over (o ∷ os) =
      trans (cong₂ _++_ (run-scale u (at o) v w a) (over os))
            (sym (map-++ (scaleEmission v) (run u (at o) w a) _))

------------------------------------------------------------------------
-- Reading outputs: each is a reduction over the emissions
------------------------------------------------------------------------

module Moments = Reduce momentsR
module Cuts    = Reduce countsR

-- What one emission adds to bin `b` of histogram `h`.
pickHist : String → ℕ → Emission → BinMoments ℚ
pickHist h b (emission moments (h′ , _) i x) =
  if sameHist h′ h ∧ (i ≡ᵇ b) then x else Reducer.ε momentsR
pickHist h b (emission counts _ _ _) = Reducer.ε momentsR

-- What one emission adds to cutflow row `k`.
pickCut : ℕ → Emission → Counts
pickCut k (emission counts j _ x)  = if j ≡ᵇ k then x else Reducer.ε countsR
pickCut k (emission moments _ _ _) = Reducer.ε countsR

-- The sum over fills: `(Σw, Σw², Σwx)` with one term for each emission. Its
-- `Σw` and `Σwx` are those of the bin; its `Σw²` is the bin's only if no event
-- fills the bin twice (`HEP.Semantics.PerEvent`).
histState : String → ℕ → List Emission → BinMoments ℚ
histState h b = Moments.reduce (pickHist h b)

------------------------------------------------------------------------
-- Ending an event
------------------------------------------------------------------------

-- The emissions of each event apart. `runStream` is their concatenation.
runEvents : Universe → Program Γ → List (Event Γ) → List (List Emission)
runEvents u p = map (λ e → run u (row e) (weight e) p)

-- What is kept of one event's total in a bin, `y`: `(y, y², Σwx)`. The fills'
-- own squares are discarded.
endBin : BinMoments ℚ → BinMoments ℚ
endBin y = mkMoments (sumw y) (sumw y * sumw y) (sumwx y)

-- THE meaning of a histogram bin: add up what one event puts in it, end the
-- event, then add over events. It takes events apart, since a flat list of
-- emissions no longer says where one ends.
binState : String → ℕ → List (List Emission) → BinMoments ℚ
binState h b = Moments.reduce (λ es → endBin (histState h b es))

cutState : ℕ → List Emission → Counts
cutState k = Cuts.reduce (pickCut k)

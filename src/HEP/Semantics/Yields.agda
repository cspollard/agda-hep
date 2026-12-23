{-# OPTIONS --without-K --safe #-}

-- The weight one event puts in a bin, `y`, and the variance of a bin with the
-- square taken per event.
--
--   * `yield` is read off the bag of the event (`HEP.Semantics.Meaning`), and is
--     the sum over the evaluator's fills (`yield-fills`);
--   * `sumw-yield`: the sum over events of `y` is the core's `Σw`;
--   * `sumw2-perFill`: the core's `Σw²` over emissions is the square per fill;
--   * `variance-one-fill`, `variance-apart-core`: the two variances agree when no
--     event fills a bin twice.
module HEP.Semantics.Yields where

open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.List.Base using (List; []; _∷_; concatMap; length; filterᵇ)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Nat.Base using (ℕ; _≡ᵇ_; _≤_; z≤n; s≤s)
open import Data.Rational.Base using (ℚ; 0ℚ; _*_) renaming (_+_ to _+ℚ_)
import Data.Rational.Properties as ℚP
open import Data.Rational.Solver using (module +-*-Solver)
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)

open import HEP.DSL.Types
open import HEP.DSL.Analysis using (Analysis)
open import HEP.DSL.Dependence using (sameHist)
open import HEP.DSL.Variations using (Universe)
open import HEP.Backend.Eval using (FillRecord; histPath; fillAxis; value; fillWgt; binOf)
open import HEP.Semantics using (⟦_⟧)
open import HEP.Backend.Eval using (mkCtx)
open import HEP.Semantics.Specification using (fills; meaningEvent)
open import HEP.Semantics.Meaning.Eval using (embeds)
open import HEP.Semantics.Core using (core-fills; only-fills; fillEmission)
open import HEP.Core.Reducer
open import HEP.Core.Program using (run; runStream; pickHist; histState; module Moments)
open import HEP.Core.Elaborate using (elaborate)
open import HEP.Category.Fold using (BinMoments)

private variable
  Γ : Schema

module Sum = Reduce sumℚ

private
  -- If no two terms are both non-zero, the square of the sum is the sum of the
  -- squares.
  one-fill : ∀ {A : Set} (g : A → ℚ) xs → AllPairs (λ a b → g a * g b ≡ 0ℚ) xs
           → Sum.reduce g xs * Sum.reduce g xs ≡ Sum.reduce (λ x → g x * g x) xs
  one-fill g []       []       = refl
  one-fill g (x ∷ xs) (z ∷ zs) = begin
    (g x +ℚ s) * (g x +ℚ s)
      ≡⟨ solve 2 (λ y s → (y :+ s) :* (y :+ s) := y :* y :+ ((y :* s :+ y :* s) :+ s :* s))
               refl (g x) s ⟩
    g x * g x +ℚ ((g x * s +ℚ g x * s) +ℚ s * s)
      ≡⟨ cong₂ (λ a b → g x * g x +ℚ ((a +ℚ a) +ℚ b)) (cross xs z) (one-fill g xs zs) ⟩
    g x * g x +ℚ ((0ℚ +ℚ 0ℚ) +ℚ q)
      ≡⟨ cong (g x * g x +ℚ_)
              (trans (cong (_+ℚ q) (ℚP.+-identityˡ 0ℚ)) (ℚP.+-identityˡ q)) ⟩
    g x * g x +ℚ q ∎
    where
      open ≡-Reasoning
      open +-*-Solver
      s = Sum.reduce g xs
      q = Sum.reduce (λ y → g y * g y) xs

      cross : ∀ ys → All (λ b → g x * g b ≡ 0ℚ) ys → g x * Sum.reduce g ys ≡ 0ℚ
      cross []       []       = ℚP.*-zeroʳ (g x)
      cross (b ∷ bs) (p ∷ ps) =
        trans (ℚP.*-distribˡ-+ (g x) (g b) (Sum.reduce g bs))
          (trans (cong₂ _+ℚ_ p (cross bs ps)) (ℚP.+-identityˡ 0ℚ))

-- A bin is any set of fills: a path, an axis and bin index, a variation.
module Bin (inBin : FillRecord → Bool) where

  -- What a fill puts in the bin.
  weightIn : FillRecord → ℚ
  weightIn f = if inBin f then fillWgt f else 0ℚ

  -- `y`: the weight one event puts in the bin, from the fills among the records
  -- of its bag.
  yield : Analysis Γ → Universe → Event Γ → ℚ
  yield a u e = Sum.reduce weightIn (concatMap (fills u) (meaningEvent u a e))

  -- The fills of the evaluator, one event and a stream.
  evaluatedFills : Analysis Γ → Universe → Event Γ → List FillRecord
  evaluatedFills a u e = ⟦ a ⟧ (mkCtx (row e) "" (weight e) u)

  evaluatedStream : Analysis Γ → Universe → List (Event Γ) → List FillRecord
  evaluatedStream a u = concatMap (evaluatedFills a u)

  yield-fills : (a : Analysis Γ) → ∀ u e
              → yield a u e ≡ Sum.reduce weightIn (evaluatedFills a u e)
  yield-fills a u e =
    cong (Sum.reduce weightIn) (sym (embeds a u [] (weight e) (row e)))

  -- Variance with the square taken per event, and per fill.
  perEvent : Analysis Γ → Universe → List (Event Γ) → ℚ
  perEvent a u = Sum.reduce (λ e → yield a u e * yield a u e)

  perFill : Analysis Γ → Universe → List (Event Γ) → ℚ
  perFill a u es = Sum.reduce (λ f → weightIn f * weightIn f) (evaluatedStream a u es)

  -- No two fills of the event land in the bin.
  Apart : List FillRecord → Set
  Apart = AllPairs (λ f g → weightIn f * weightIn g ≡ 0ℚ)

  -- At most one does.
  atMostOne-apart : ∀ fs → length (filterᵇ inBin fs) ≤ 1 → Apart fs
  atMostOne-apart []       _ = []
  atMostOne-apart (f ∷ fs) p with inBin f in eq
  ... | false = zero-head fs ∷ atMostOne-apart fs p
    where
      zero-head : ∀ gs → All (λ g → weightIn f * weightIn g ≡ 0ℚ) gs
      zero-head []       = []
      zero-head (g ∷ gs) =
        trans (cong (λ b → (if b then fillWgt f else 0ℚ) * weightIn g) eq)
              (ℚP.*-zeroˡ (weightIn g))
        ∷ zero-head gs
  atMostOne-apart (f ∷ fs) (s≤s p) | true = others fs p ∷ atMostOne-apart fs (up p)
    where
      up : ∀ {n} → n ≤ 0 → n ≤ 1
      up z≤n = z≤n

      others : ∀ gs → length (filterᵇ inBin gs) ≤ 0
             → All (λ g → weightIn f * weightIn g ≡ 0ℚ) gs
      others []       _ = []
      others (g ∷ gs) q with inBin g in eqg
      others (g ∷ gs) () | true
      others (g ∷ gs) q  | false =
        trans (cong (λ b → weightIn f * (if b then fillWgt g else 0ℚ)) eqg)
              (ℚP.*-zeroʳ (weightIn f))
        ∷ others gs q

  variance-apart
    : (a : Analysis Γ) → ∀ u es → All (λ e → Apart (evaluatedFills a u e)) es
    → perEvent a u es ≡ perFill a u es
  variance-apart a u es ps =
    trans (go es ps)
          (sym (Sum.reduce-concatMap (λ f → weightIn f * weightIn f) (evaluatedFills a u) es))
    where
      go : ∀ es → All (λ e → Apart (evaluatedFills a u e)) es
         → perEvent a u es
           ≡ Sum.reduce (λ e → Sum.reduce (λ f → weightIn f * weightIn f) (evaluatedFills a u e)) es
      go []       []       = refl
      go (e ∷ es) (p ∷ ps) =
        cong₂ _+ℚ_
          (trans (cong (λ y → y * y) (yield-fills a u e))
                 (one-fill weightIn (evaluatedFills a u e) p))
          (go es ps)

-- The bins of the core: a path and a bin index. The variation is the universe
-- the program is run in.
inHist : String → ℕ → FillRecord → Bool
inHist h b f = sameHist (histPath f) h ∧ (binOf (fillAxis f) (value f) ≡ᵇ b)

private
  -- A bin of the core after a stream is a sum over the reference fills.
  core-bin : (a : Analysis Γ) → ∀ u h b es
           → histState h b (runStream u (elaborate a) es)
             ≡ Moments.reduce (λ f → pickHist h b (fillEmission f))
                              (Bin.evaluatedStream (inHist h b) a u es)
  core-bin a u h b es =
    trans (Moments.reduce-concatMap (pickHist h b) _ es)
      (trans (Moments.reduce-cong one es)
             (sym (Moments.reduce-concatMap (λ f → pickHist h b (fillEmission f))
                                        (Bin.evaluatedFills (inHist h b) a u) es)))
    where
      one : ∀ e → histState h b (run u (row e) (weight e) (elaborate a))
                ≡ Moments.reduce (λ f → pickHist h b (fillEmission f))
                                 (Bin.evaluatedFills (inHist h b) a u e)
      one e =
        trans (only-fills h b (run u (row e) (weight e) (elaborate a)))
          (trans (cong (histState h b) (core-fills a "" 0 (row e) (weight e) u))
                 (Moments.reduce-map (pickHist h b) fillEmission
                                     (Bin.evaluatedFills (inHist h b) a u e)))

  sumw-fill : ∀ h b f → BinMoments.sumw (pickHist h b (fillEmission f))
                        ≡ Bin.weightIn (inHist h b) f
  sumw-fill h b f with inHist h b f
  ... | true  = ℚP.*-identityʳ (fillWgt f)
  ... | false = refl

  sumw2-fill : ∀ h b f → BinMoments.sumw2 (pickHist h b (fillEmission f))
                         ≡ Bin.weightIn (inHist h b) f * Bin.weightIn (inHist h b) f
  sumw2-fill h b f with inHist h b f
  ... | true  = ℚP.*-identityʳ (fillWgt f * fillWgt f)
  ... | false = refl

-- Yields: the sum over events of `y` is the core's `Σw`.
sumw-yield
  : (a : Analysis Γ) → ∀ u h b es
  → Sum.reduce (Bin.yield (inHist h b) a u) es
    ≡ BinMoments.sumw (histState h b (runStream u (elaborate a) es))
sumw-yield a u h b es = sym
  (trans (cong BinMoments.sumw (core-bin a u h b es))
    (trans (Moments.reduce-hom _+ℚ_ 0ℚ BinMoments.sumw refl (λ _ _ → refl)
                  (λ f → pickHist h b (fillEmission f)) fs)
      (trans (Sum.reduce-cong {f = λ f → BinMoments.sumw (pickHist h b (fillEmission f))}
                              {g = weightIn} (sumw-fill h b) fs)
        (trans (Sum.reduce-concatMap weightIn (evaluatedFills a u) es)
               (Sum.reduce-cong (λ e → sym (yield-fills a u e)) es)))))
  where
    open Bin (inHist h b)
    fs = evaluatedStream a u es

-- The core's `Σw²` is the square per fill.
sumw2-perFill
  : (a : Analysis Γ) → ∀ u h b es
  → BinMoments.sumw2 (histState h b (runStream u (elaborate a) es))
    ≡ Bin.perFill (inHist h b) a u es
sumw2-perFill a u h b es =
  trans (cong BinMoments.sumw2 (core-bin a u h b es))
    (trans (Moments.reduce-hom _+ℚ_ 0ℚ BinMoments.sumw2 refl (λ _ _ → refl)
                  (λ f → pickHist h b (fillEmission f)) fs)
           (Sum.reduce-cong {f = λ f → BinMoments.sumw2 (pickHist h b (fillEmission f))}
                            {g = λ f → Bin.weightIn (inHist h b) f * Bin.weightIn (inHist h b) f}
                            (sumw2-fill h b) fs))
  where fs = Bin.evaluatedStream (inHist h b) a u es

-- So the variance per event is the core's when each event fills the bin at most
-- once.
variance-apart-core
  : (a : Analysis Γ) → ∀ u h b es
  → All (λ e → Bin.Apart (inHist h b) (Bin.evaluatedFills (inHist h b) a u e)) es
  → Bin.perEvent (inHist h b) a u es
    ≡ BinMoments.sumw2 (histState h b (runStream u (elaborate a) es))
variance-apart-core a u h b es p =
  trans (Bin.variance-apart (inHist h b) a u es p) (sym (sumw2-perFill a u h b es))

variance-one-fill
  : (a : Analysis Γ) → ∀ u h b es
  → All (λ e → length (filterᵇ (inHist h b) (Bin.evaluatedFills (inHist h b) a u e)) ≤ 1) es
  → Bin.perEvent (inHist h b) a u es
    ≡ BinMoments.sumw2 (histState h b (runStream u (elaborate a) es))
variance-one-fill a u h b es p = variance-apart-core a u h b es (go es p)
  where
    open Bin (inHist h b)

    go : ∀ es → All (λ e → length (filterᵇ (inHist h b) (evaluatedFills a u e)) ≤ 1) es
       → All (λ e → Apart (evaluatedFills a u e)) es
    go []       []       = []
    go (e ∷ es) (p ∷ ps) = atMostOne-apart (evaluatedFills a u e) p ∷ go es ps

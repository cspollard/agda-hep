{-# OPTIONS --without-K --safe #-}

-- A quantity that adds over records and is linear in the weight is, on a sample,
-- a sum over events of weight times an integrand, for every analysis. So on a
-- weighted sample one run of the DSL estimates that integrand's integral.
module HEP.Semantics.Meaning.Integrand where

open import Data.Bool.Base using (true; false; _∧_; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; map; concatMap)
import Data.List.Properties as LP
open import Data.Nat.Base using (ℕ; _≡ᵇ_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
open import Relation.Nullary.Decidable.Core using (does)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)

open import HEP.Category.Fold using (BinMoments; sumw; sumwx)
open import HEP.Core.Reducer
  using (Reducer; momentsR; countsR; sumℚ; endBin; wPass; wFail; module Reduce)
open import HEP.DSL.Types
open import HEP.DSL.Analysis using (Analysis; module FreeAnalyses; empty; _∥_)
open import HEP.DSL.Dependence using (sameHist)
open import HEP.DSL.Sites using (_≟ᵏ_)
open import HEP.DSL.Point using (Point)
open import HEP.Semantics.Generators using (gen)
open import HEP.Semantics.Output
  using (Record; keptʳ; filled; ticked; noted; keptᵖ; payloadˡ; place; binOf; at; fills; FillRecord)
open import HEP.Semantics.Meaning
  using (meaning; meaning-none; meaning-∥; meaning-leaf; meaning-act)
open import HEP.Semantics.Specification
  using (meaningEvent; binContent; recordBin; rowContent; pick; Key)

open FreeAnalyses using (leaf; act)
open FillRecord using (histPath; value; fillWgt)

open Reduce sumℚ public using () renaming (reduce to total)

private
  variable
    Γ : Schema

------------------------------------------------------------------------
-- The weight of the event scales the weight of every record
------------------------------------------------------------------------

scaleRecord : ℚ → Record → Record
scaleRecord v (keptʳ p n o y w) = keptʳ p n o y (v * w)

meaning-scale : ∀ u (a : Analysis Γ) p v w r
              → meaning u a (p , v * w) r ≡ map (scaleRecord v) (meaning u a (p , w) r)
meaning-scale u empty p v w r =
  trans (meaning-none u (p , v * w) r)
        (sym (cong (map (scaleRecord v)) (meaning-none u (p , w) r)))
meaning-scale u (a ∥ b) p v w r =
  trans (meaning-∥ u a b (p , v * w) r)
    (trans (cong₂ _++_ (meaning-scale u a p v w r) (meaning-scale u b p v w r))
      (trans (sym (LP.map-++ (scaleRecord v) (meaning u a (p , w) r) (meaning u b (p , w) r)))
             (cong (map (scaleRecord v)) (sym (meaning-∥ u a b (p , w) r)))))
meaning-scale u (leaf l) p v w r =
  trans (meaning-leaf u l (p , v * w) r)
    (trans (LP.map-cong placed (payloadˡ u l r))
      (trans (LP.map-∘ (payloadˡ u l r))
             (cong (map (scaleRecord v)) (sym (meaning-leaf u l (p , w) r)))))
  where
    placed : ∀ x → place p (v * w) x ≡ scaleRecord v (place p w x)
    placed (keptᵖ _ _ _) = refl
meaning-scale u (act g a) p v w r =
  trans (meaning-act u g a (p , v * w) r)
    (trans (LP.concatMap-cong
              (λ ((q , y) , x) →
                 trans (cong (λ z → meaning u a (p ++ q , z) x) (ℚP.*-assoc v w y))
                       (meaning-scale u a (p ++ q) v (w * y) x))
              (gen u g r))
      (trans (sym (LP.map-concatMap (scaleRecord v) _ (gen u g r)))
             (cong (map (scaleRecord v)) (sym (meaning-act u g a (p , w) r)))))

------------------------------------------------------------------------
-- A run is a sum over events
------------------------------------------------------------------------

-- What may be added up over the records of a run. Raw counts and `Σw²` are sums
-- over events too, but not linear in the weight.
Linear : (Record → ℚ) → Set
Linear φ = ∀ v ρ → φ (scaleRecord v ρ) ≡ v * φ ρ

-- What one event of weight 1 gives.
integrand : (Record → ℚ) → Point → Analysis Γ → Row Γ → ℚ
integrand φ u a r = total φ (meaning u a ([] , 1ℚ) r)

private
  total-* : ∀ {A : Set} v (f : A → ℚ) xs → total (λ x → v * f x) xs ≡ v * total f xs
  total-* v f []       = sym (ℚP.*-zeroʳ v)
  total-* v f (x ∷ xs) =
    trans (cong (v * f x +_) (total-* v f xs)) (sym (ℚP.*-distribˡ-+ v (f x) (total f xs)))

  -- An additive map out of a reducer's states commutes with reducing.
  total-reduce : (R : Reducer) (m : Reducer.State R → ℚ)
               → m (Reducer.ε R) ≡ 0ℚ
               → (∀ x y → m (Reducer._∙_ R x y) ≡ m x + m y)
               → ∀ {A : Set} (f : A → Reducer.State R) xs
               → m (Reduce.reduce R f xs) ≡ total (λ x → m (f x)) xs
  total-reduce R m m-ε m-∙ = Reduce.reduce-hom R _+_ 0ℚ m m-ε m-∙

module _ {φ : Record → ℚ} (linear : Linear φ) where

  event-sum : ∀ u (a : Analysis Γ) e
            → total φ (meaningEvent u a e) ≡ weight e * integrand φ u a (row e)
  event-sum u a e =
    trans (cong (λ w → total φ (meaning u a ([] , w) (row e)))
                (sym (ℚP.*-identityʳ (weight e))))
      (trans (cong (total φ) (meaning-scale u a [] (weight e) 1ℚ (row e)))
        (trans (Reduce.reduce-map sumℚ φ (scaleRecord (weight e)) one)
          (trans (Reduce.reduce-cong sumℚ (linear (weight e)) one)
                 (total-* (weight e) φ one))))
    where one = meaning u a ([] , 1ℚ) (row e)

  run-sum : ∀ u (a : Analysis Γ) es
          → total (λ e → total φ (meaningEvent u a e)) es
            ≡ total (λ e → weight e * integrand φ u a (row e)) es
  run-sum u a = Reduce.reduce-cong sumℚ (event-sum u a)

------------------------------------------------------------------------
-- A histogram bin
------------------------------------------------------------------------

binΣw binΣwx : String → ℕ → Record → ℚ
binΣw  h b ρ = sumw  (recordBin h b ρ)
binΣwx h b ρ = sumwx (recordBin h b ρ)

binΣw-linear : ∀ h b → Linear (binΣw h b)
binΣw-linear h b v (filled p n x z w)
  with sameHist (joinPath (at p) n) h ∧ (binOf x z ≡ᵇ b)
... | true  = ℚP.*-assoc v w 1ℚ
... | false = sym (ℚP.*-zeroʳ v)
binΣw-linear h b v (ticked _ _ _ _) = sym (ℚP.*-zeroʳ v)
binΣw-linear h b v (noted _ _ _ _ _) = sym (ℚP.*-zeroʳ v)

binΣwx-linear : ∀ h b → Linear (binΣwx h b)
binΣwx-linear h b v (filled p n x z w)
  with sameHist (joinPath (at p) n) h ∧ (binOf x z ≡ᵇ b)
... | true  = ℚP.*-assoc v w z
... | false = sym (ℚP.*-zeroʳ v)
binΣwx-linear h b v (ticked _ _ _ _) = sym (ℚP.*-zeroʳ v)
binΣwx-linear h b v (noted _ _ _ _ _) = sym (ℚP.*-zeroʳ v)

private
  -- An additive `m` of what each event reduces to, and then adds up to.
  of-events
    : (R : Reducer) (m : Reducer.State R → ℚ)
    → m (Reducer.ε R) ≡ 0ℚ
    → (∀ x y → m (Reducer._∙_ R x y) ≡ m x + m y)
    → (end : Reducer.State R → Reducer.State R) → (∀ y → m (end y) ≡ m y)
    → (f : Record → Reducer.State R)
    → ∀ u (a : Analysis Γ) es
    → m (Reduce.reduce R (λ bag → end (Reduce.reduce R f bag)) (map (meaningEvent u a) es))
      ≡ total (λ e → total (λ ρ → m (f ρ)) (meaningEvent u a e)) es
  of-events R m m-ε m-∙ end m-end f u a es =
    trans (total-reduce R m m-ε m-∙ _ (map (meaningEvent u a) es))
      (trans (Reduce.reduce-map sumℚ (λ bag → m (end (Reduce.reduce R f bag)))
                               (meaningEvent u a) es)
        (Reduce.reduce-cong sumℚ
          (λ e → trans (m-end _) (total-reduce R m m-ε m-∙ f (meaningEvent u a e)))
          es))

binContent-sum
  : ∀ u (a : Analysis Γ) h b es
  → sumw (binContent u a h b es)
    ≡ total (λ e → weight e * integrand (binΣw h b) u a (row e)) es
binContent-sum u a h b es =
  trans (of-events momentsR sumw refl (λ _ _ → refl) endBin (λ _ → refl) (recordBin h b) u a es)
        (run-sum (binΣw-linear h b) u a es)

binContent-sumwx
  : ∀ u (a : Analysis Γ) h b es
  → sumwx (binContent u a h b es)
    ≡ total (λ e → weight e * integrand (binΣwx h b) u a (row e)) es
binContent-sumwx u a h b es =
  trans (of-events momentsR sumwx refl (λ _ _ → refl) endBin (λ _ → refl) (recordBin h b) u a es)
        (run-sum (binΣwx-linear h b) u a es)

------------------------------------------------------------------------
-- A cutflow row's weighted counts
------------------------------------------------------------------------

passΣw failΣw : Key → Record → ℚ
passΣw K ρ = wPass (pick K ρ)
failΣw K ρ = wFail (pick K ρ)

passΣw-linear : ∀ K → Linear (passΣw K)
passΣw-linear K v (filled _ _ _ _ _) = sym (ℚP.*-zeroʳ v)
passΣw-linear K v (noted _ _ _ _ _)  = sym (ℚP.*-zeroʳ v)
passΣw-linear K v (ticked p n b w) with does ((at p , n) ≟ᵏ K) | b
... | true  | true  = refl
... | true  | false = sym (ℚP.*-zeroʳ v)
... | false | _     = sym (ℚP.*-zeroʳ v)

failΣw-linear : ∀ K → Linear (failΣw K)
failΣw-linear K v (filled _ _ _ _ _) = sym (ℚP.*-zeroʳ v)
failΣw-linear K v (noted _ _ _ _ _)  = sym (ℚP.*-zeroʳ v)
failΣw-linear K v (ticked p n b w) with does ((at p , n) ≟ᵏ K) | b
... | true  | true  = sym (ℚP.*-zeroʳ v)
... | true  | false = refl
... | false | _     = sym (ℚP.*-zeroʳ v)

rowContent-passW
  : ∀ u (a : Analysis Γ) K es
  → wPass (rowContent u a K es)
    ≡ total (λ e → weight e * integrand (passΣw K) u a (row e)) es
rowContent-passW u a K es =
  trans (of-events countsR wPass refl (λ _ _ → refl) (λ c → c) (λ _ → refl) (pick K) u a es)
        (run-sum (passΣw-linear K) u a es)

rowContent-failW
  : ∀ u (a : Analysis Γ) K es
  → wFail (rowContent u a K es)
    ≡ total (λ e → weight e * integrand (failΣw K) u a (row e)) es
rowContent-failW u a K es =
  trans (of-events countsR wFail refl (λ _ _ → refl) (λ c → c) (λ _ → refl) (pick K) u a es)
        (run-sum (failΣw-linear K) u a es)

------------------------------------------------------------------------
-- Integrals need no binning
------------------------------------------------------------------------

-- `Σ w · f x` over the fills of the histogram at path `h`, for any `f`.
fillSum : String → (ℚ → ℚ) → Record → ℚ
fillSum h f (filled p n x z w) = if sameHist (joinPath (at p) n) h then w * f z else 0ℚ
fillSum h f (ticked _ _ _ _)     = 0ℚ
fillSum h f (noted _ _ _ _ _)    = 0ℚ

fillSum-linear : ∀ h f → Linear (fillSum h f)
fillSum-linear h f v (filled p n x z w) with sameHist (joinPath (at p) n) h
... | true  = ℚP.*-assoc v w (f z)
... | false = sym (ℚP.*-zeroʳ v)
fillSum-linear h f v (ticked _ _ _ _) = sym (ℚP.*-zeroʳ v)
fillSum-linear h f v (noted _ _ _ _ _) = sym (ℚP.*-zeroʳ v)

fillTerm : String → (ℚ → ℚ) → FillRecord → ℚ
fillTerm h f x = if sameHist (histPath x) h then fillWgt x * f (value x) else 0ℚ

fills-sum
  : ∀ u (a : Analysis Γ) h f es
  → total (fillTerm h f) (concatMap (λ e → concatMap (fills u) (meaningEvent u a e)) es)
    ≡ total (λ e → weight e * integrand (fillSum h f) u a (row e)) es
fills-sum u a h f es =
  trans (Reduce.reduce-concatMap sumℚ (fillTerm h f) _ es)
    (trans (Reduce.reduce-cong sumℚ
             (λ e → trans (Reduce.reduce-concatMap sumℚ (fillTerm h f) (fills u) (meaningEvent u a e))
                          (Reduce.reduce-cong sumℚ one (meaningEvent u a e)))
             es)
      (run-sum (fillSum-linear h f) u a es))
  where
    one : ∀ ρ → total (fillTerm h f) (fills u ρ) ≡ fillSum h f ρ
    one (filled _ _ _ _ _) = ℚP.+-identityʳ _
    one (ticked _ _ _ _)   = refl
    one (noted _ _ _ _ _)  = refl

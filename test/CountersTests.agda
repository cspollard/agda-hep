{-# OPTIONS --without-K --safe #-}

-- Histograms as families of counters (`HEP.Semantics.Counters`), on concrete
-- events.
module CountersTests where

open import Data.Bool.Base using (true; false; if_then_else_; T)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Maybe.Base using (nothing)
open import Data.Nat.Base using (ℕ; _≡ᵇ_)
open import Data.Nat.Properties using (≡ᵇ⇒≡)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; -_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; subst)
open import Relation.Nullary.Negation using (¬_)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.Examples.Toy
open import HEP.Examples.Jets
open import HEP.Backend.FillsOnce
open import HEP.Category.Fold using (BinMoments; sumw; sumw2)
open import HEP.Core.Program using (binState; histState; runStream; entry; moments)
open import HEP.Backend.Eval using (evalExpr; binOf)
open import HEP.Core.Reducer using (module Reducer; momentsR)
open import HEP.Core.Elaborate using (elaborate)
open import HEP.Semantics.Counters

private
  q : ℕ → ℚ
  q = fromℕℚ

  njet : Analysis Jets
  njet = forEach "jets" (hist1D "pt" htAxis (# "pt"))

  -- The `Σw²` the kernels compute for a bin.
  kernelSumw2 : ∀ {Γ} → Analysis Γ → List (Event Γ) → ℕ → ℚ
  kernelSumw2 a es b = sumw2 (histState "pt" b (runStream nothing (elaborate a) es))

------------------------------------------------------------------------
-- Two jets in different bins: the bins are correlated
------------------------------------------------------------------------

private
  apart : List (Event Jets)
  apart = jetEvent 1 40 ((60 , true) ∷ (110 , false) ∷ []) true ∷ []

  twoFour : Unique (2 ∷ 4 ∷ [])
  twoFour = ((λ ()) ∷ []) ∷ [] ∷ []

_ : cov (sample nothing njet apart) ("pt" , 2) ("pt" , 4) ≡ q 1
_ = refl

-- The variance of the two bins merged is 4; the diagonal alone says 2.
_ : mergedSumw2 "pt" (2 ∷ 4 ∷ []) (sample nothing njet apart) ≡ q 4
_ = refl

_ : sumw2 (binState "pt" 2 (sample nothing njet apart))
    + sumw2 (binState "pt" 4 (sample nothing njet apart)) ≡ q 2
_ = refl

_ : ¬ Uncorrelated nothing njet "pt"
_ = λ un → one≢zero (un apart 2 4 (λ ()))
  where
    one≢zero : q 1 ≢ 0ℚ
    one≢zero ()

_ : fillsOnceAt "pt" njet ≡ false
_ = refl

------------------------------------------------------------------------
-- Zero covariance does not make the sum over fills right
------------------------------------------------------------------------

-- Two jets in one bin. In this sample no two bins covary, yet the kernels'
-- `Σw²` is 2 and the bin's is 4.
private
  same : List (Event Jets)
  same = jetEvent 1 40 ((60 , true) ∷ (70 , false) ∷ []) true ∷ []

_ : cov (sample nothing njet same) ("pt" , 2) ("pt" , 4) ≡ 0ℚ
_ = refl

_ : sumw2 (binState "pt" 2 (sample nothing njet same)) ≡ q 4
_ = refl

_ : kernelSumw2 njet same 2 ≡ q 2
_ = refl

-- The same for every sample: a histogram filled twice with one value is
-- uncorrelated, and the check still refuses it.
private
  -- Two fills of bin `k`, seen from two different bins.
  twice : ∀ k b b′ (t : BinMoments ℚ) → b ≢ b′
        → let part = λ d → if k ≡ᵇ d then t else Reducer.ε momentsR
              both = λ d → sumw (Reducer._∙_ momentsR (part d)
                                  (Reducer._∙_ momentsR (part d) (Reducer.ε momentsR)))
          in both b ≡ 0ℚ ⊎ both b′ ≡ 0ℚ
  twice k b b′ t ne with k ≡ᵇ b in p | k ≡ᵇ b′ in p′
  ... | false | _     = inj₁ refl
  ... | true  | false = inj₂ refl
  ... | true  | true  = ⊥-elim (ne (trans (sym (eq b p)) (eq b′ p′)))
    where
      eq : ∀ d → (k ≡ᵇ d) ≡ true → k ≡ d
      eq d r = ≡ᵇ⇒≡ k d (subst T (sym r) tt)

_ : ∀ u → Uncorrelated u (ptH ∥ ptH) "pt"
_ = λ u es b b′ ne →
  exclusive-cov u (ptH ∥ ptH) ("pt" , b) ("pt" , b′) (λ e →
    let x = evalExpr u (row e) (# "pt")
    in twice (binOf ptAxis x) b b′
         (Reducer.act momentsR (weight e) (entry moments x)) ne)
    es

_ : fillsOnceAt "pt" (ptH ∥ ptH) ≡ false
_ = refl

_ : sumw2 (binState "pt" 3 (sample nothing (ptH ∥ ptH) (toyEvent 1 35 2 true true ∷ [])))
    ≡ q 4
_ = refl

_ : kernelSumw2 (ptH ∥ ptH) (toyEvent 1 35 2 true true ∷ []) 3 ≡ q 2
_ = refl

------------------------------------------------------------------------
-- Two histograms of the same events
------------------------------------------------------------------------

private
  oneToy : List (Event Toy)
  oneToy = toyEvent 1 35 2 true true ∷ []

-- Each is uncorrelated within itself, and the two are correlated.
_ : ∀ u → Uncorrelated u basicKinH "pt"
_ = checked-uncorrelated basicKinH "pt" refl

_ : ∀ u → Uncorrelated u basicKinH "njets"
_ = checked-uncorrelated basicKinH "njets" refl

_ : cov (sample nothing basicKinH oneToy) ("pt" , 3) ("njets" , 2) ≡ q 1
_ = refl

------------------------------------------------------------------------
-- A covariance that cancels in one sample
------------------------------------------------------------------------

-- A tagged jet has weight 1 and an untagged one -1.
private
  signed : Analysis Jets
  signed =
    forEach "jets"
      (withSF 0 (ite (# "btag") (litN 1) (lit (negD 1 0)))
        (hist1D "pt" htAxis (# "pt")))

  first second : Event Jets
  first  = jetEvent 1 40 ((60 , true) ∷ (110 , true) ∷ []) true
  second = jetEvent 1 40 ((60 , true) ∷ (110 , false) ∷ []) true

_ : cov (sample nothing signed (first ∷ [])) ("pt" , 2) ("pt" , 4) ≡ q 1
_ = refl

_ : cov (sample nothing signed (second ∷ [])) ("pt" , 2) ("pt" , 4) ≡ - q 1
_ = refl

_ : cov (sample nothing signed (first ∷ second ∷ [])) ("pt" , 2) ("pt" , 4) ≡ 0ℚ
_ = refl

------------------------------------------------------------------------
-- The toy analysis
------------------------------------------------------------------------

_ : ∀ u → Uncorrelated u demoAnalysis "signal/pt"
_ = checked-uncorrelated demoAnalysis "signal/pt" refl

_ : ∀ u es → mergedSumw2 "signal/pt" (2 ∷ 4 ∷ []) (sample u demoAnalysis es)
             ≡ sumw2 (binState "signal/pt" 2 (sample u demoAnalysis es))
               + (sumw2 (binState "signal/pt" 4 (sample u demoAnalysis es)) + 0ℚ)
_ = λ u es →
  uncorrelated-merged u demoAnalysis "signal/pt"
    (checked-uncorrelated demoAnalysis "signal/pt" refl u)
    (((λ ()) ∷ []) ∷ [] ∷ []) es

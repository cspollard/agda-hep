{-# OPTIONS --without-K --safe #-}

-- Verification tests for Pillars 2–4 (`HEP.Reals.*`, `HEP.Jet.*`, `HEP.QBS.*`).
module PillarTests where

open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Product using (_,_)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import HEP.Reals.Kinematics using (ringFromOHF)
open import HEP.Jet.Adapter using (fromJetSafetyPair; certifiedJetObservable)
open import HEP.QBS.Adapter using (QBSStatsKernel; qbsProfileNLL; templateKL)
open import HEP.Physics.Kinematics using (LVec; mkLVec; intRing)
open import HEP.Physics.IRCSafety using (IRCRel; IRCSafeObs; EndToEndIRC)
open import HEP.Stats.Model using (LikelihoodOps; InfoMetrics; StatTemplate)
open import HEP.Variation using (variation)

------------------------------------------------------------------------
-- Pillar 3: `HEP.Jet.Adapter` test
------------------------------------------------------------------------

discRel : IRCRel ℤ
discRel = record
  { SoftEmit       = _≡_
  ; CollinearSplit = _≡_
  ; _≈jets_        = _≡_
  }

obsLen : IRCSafeObs discRel _≡_
obsLen = record
  { obs    = length
  ; obs-ir = λ { refl → refl }
  }

certObs : EndToEndIRC discRel _≡_
certObs = certifiedJetObservable (λ xs → xs) ((λ p → p) , (λ p → p)) obsLen

_ : EndToEndIRC.evalObs certObs (mkLVec (+ 10) (+ 10) (+ 0) (+ 0) ∷ []) ≡ 1
_ = refl

------------------------------------------------------------------------
-- Pillar 4: `HEP.QBS.Adapter` test
------------------------------------------------------------------------

toyKernel : QBSStatsKernel 2 ℤ
toyKernel = record
  { likelihood = record
      { ring        = intRing
      ; negLogPois  = λ obs exp → let d = obs ℤ.- exp in d ℤ.* d
      ; negLogGauss = λ θ → θ ℤ.* θ
      }
  ; metrics = record
      { entropy      = λ _ → + 0
      ; klDivergence = λ p q → + 42
      }
  }

sT : StatTemplate 1 2 ℤ
sT = variation ((+ 10) ∷ (+ 20) ∷ []) (((+ 12) ∷ (+ 18) ∷ []) ∷ [])

bT : StatTemplate 1 2 ℤ
bT = variation ((+ 5) ∷ (+ 5) ∷ []) (((+ 5) ∷ (+ 5) ∷ []) ∷ [])

_ : qbsProfileNLL toyKernel ((+ 15) ∷ (+ 25) ∷ []) (+ 1) sT bT ((+ 0) ∷ []) ≡ + 0
_ = refl

_ : templateKL toyKernel ((+ 15) ∷ (+ 25) ∷ []) ((+ 5) ∷ (+ 5) ∷ []) ≡ + 42
_ = refl

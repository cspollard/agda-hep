{-# OPTIONS --without-K --safe #-}

-- Lowers `HEP.Stats.Model` (`linearTemplate`, `profileNLL`) directly into
-- `agda-mlir`'s free cartesian category `Syntax.Free ΣHEP`, compiles through
-- `Codegen.Functor ΣHEP.emit`, and renders real SSA-named MLIR text via
-- `Codegen.Emit`!
--
-- The output calls `@hep_neg_log_*`, which nothing implements, so it does not
-- link.
module HEP.MLIR.LowerStats where

open import Data.List.Base using ([]; _∷_)
open import Data.Nat.Base using (ℕ)
open import Data.String.Base using (String)

open import Syntax.Ty using (Obj; 𝟙; _×_)
open import Codegen.Emit using (module Emit)

open import HEP.Physics.Kinematics using (RingOps)
open import HEP.Stats.Model using (LikelihoodOps; StatTemplate; NuisanceParams; linearTemplate; profileNLL)
open import HEP.MLIR.Sig using (ΣHEP; F64; one; constF; addF; subF; mulF; negLogPois; negLogGauss)
open import HEP.DSL.Types using (natD)
open import Syntax.Free ΣHEP using (_⇒_; id; _∘_; gen; !; π₁; π₂; ⟨_,_⟩)

open import HEP.MLIR.Body using (printHEP)
open Emit printHEP using (func; render)

-- Symbolic scalar terms over a fixed input object `Γ` in `agda-mlir`'s `Free ΣHEP`.
-- Any `RingOps (Γ ⇒ F64)` and `LikelihoodOps (Γ ⇒ F64)` lets us reuse the
-- EXACT polymorphic `linearTemplate` and `profileNLL` definitions from
-- `HEP.Stats.Model` to generate real MLIR!
ringMLIR : ∀ {Γ : Obj} → RingOps (Γ ⇒ F64)
ringMLIR = record
  { 0#   = gen (constF one (natD 0)) ∘ !
  ; 1#   = gen (constF one (natD 1)) ∘ !
  ; _+R_ = λ a b → gen (addF one) ∘ ⟨ a , b ⟩
  ; _-R_ = λ a b → gen (subF one) ∘ ⟨ a , b ⟩
  ; _*R_ = λ a b → gen (mulF one) ∘ ⟨ a , b ⟩
  ; negR = λ a → gen (subF one) ∘ ⟨ gen (constF one (natD 0)) ∘ ! , a ⟩
  }

likelihoodMLIR : ∀ {Γ : Obj} → LikelihoodOps (Γ ⇒ F64)
likelihoodMLIR = record
  { ring        = ringMLIR
  ; negLogPois  = λ obs exp → gen negLogPois ∘ ⟨ obs , exp ⟩
  ; negLogGauss = λ θ → gen negLogGauss ∘ θ
  }

-- Reuse `HEP.Stats.Model.profileNLL` verbatim to build a real `Free ΣHEP`
-- morphism and render it through `agda-mlir`'s `Codegen.Functor` + `Codegen.Emit`!
emitProfileNLL
  : ∀ {Γ : Obj}
  → String
  → (Γ ⇒ F64)
  → String
emitProfileNLL name morphism = render (func name _ F64 morphism ∷ [])

-- Concrete 2-bin, 1-variation example:
--   input = (obs₀, obs₁, μ, θ₀) : F64 × F64 × F64 × F64
open import Data.Vec.Base using ([]; _∷_)
open import HEP.Variation using (variation)

ExampleStatsIn : Obj
ExampleStatsIn = F64 × F64 × F64 × F64

exampleProfileNLL : ExampleStatsIn ⇒ F64
exampleProfileNLL =
  let obs₀ = π₁
      obs₁ = π₁ ∘ π₂
      μ    = π₁ ∘ π₂ ∘ π₂
      θ₀   = π₂ ∘ π₂ ∘ π₂
      r    = ringMLIR {ExampleStatsIn}
      c    : ℕ → ExampleStatsIn ⇒ F64
      c    = λ n → gen (constF one (natD n)) ∘ !
      sig  = variation (c 10 ∷ c 20 ∷ []) ((c 12 ∷ c 18 ∷ []) ∷ [])
      bkg  = variation (c 5  ∷ c 5  ∷ []) ((c 5  ∷ c 5  ∷ []) ∷ [])
  in profileNLL likelihoodMLIR (obs₀ ∷ obs₁ ∷ []) μ sig bkg (θ₀ ∷ [])

exampleProfileNLL-MLIR : String
exampleProfileNLL-MLIR = emitProfileNLL "hep_profile_nll" exampleProfileNLL

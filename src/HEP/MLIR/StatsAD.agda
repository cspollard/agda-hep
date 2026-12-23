{-# OPTIONS --without-K --safe #-}

-- Symbolic forward/reverse-mode derivative (dual-number) lowering of
-- `HEP.Stats.Model.profileNLL` into `agda-mlir`'s `Syntax.Free ΣHEP`.
--
-- Using a dual-number `RingOps` (`(val, deriv) : (Γ ⇒ F64) × (Γ ⇒ F64)`)
-- directly computes exact partial derivatives `∂ profileNLL / ∂ θ` (or `∂ μ`)
-- and emits BOTH the value and exact gradient as real SSA-named MLIR via
-- `agda-mlir`'s `Codegen.Functor.emit` + `Codegen.Emit.render`!
--
-- This is not `agda-mlir`'s reverse-mode AD. The likelihood terms here are a
-- quadratic stand-in, and no test compiles or runs the output.
module HEP.MLIR.StatsAD where

open import Data.List.Base using ([]; _∷_)
open import Data.Nat.Base using (ℕ)
open import Data.Product using (_,_) renaming (_×_ to _×ₛ_)
open import Data.String.Base using (String)

open import Syntax.Ty using (Obj; _×_)
open import Codegen.Emit using (module Emit)

open import HEP.Physics.Kinematics using (RingOps)
open import HEP.Stats.Model using (LikelihoodOps; profileNLL)
open import HEP.MLIR.Sig using (ΣHEP; F64; one; constF; addF; subF; mulF; negLogPois; negLogGauss)
open import HEP.DSL.Types using (natD)
open import Syntax.Free ΣHEP using (_⇒_; _∘_; gen; !; π₁; π₂; ⟨_,_⟩)
open import HEP.MLIR.LowerStats using (ExampleStatsIn)
open import Data.Vec.Base using ([]; _∷_)
open import HEP.Variation using (variation)

open import HEP.MLIR.Body using (printHEP)
open Emit printHEP using (func; render)

-- Dual numbers inside `agda-mlir`'s `Free ΣHEP`: `(primal, tangent)`.
Dual : Obj → Set
Dual Γ = (Γ ⇒ F64) ×ₛ (Γ ⇒ F64)

private
  c₀ : ∀ {Γ} → ℕ → Γ ⇒ F64
  c₀ n = gen (constF one (natD n)) ∘ !

  _+f_ : ∀ {Γ} → Γ ⇒ F64 → Γ ⇒ F64 → Γ ⇒ F64
  a +f b = gen (addF one) ∘ ⟨ a , b ⟩

  _-f_ : ∀ {Γ} → Γ ⇒ F64 → Γ ⇒ F64 → Γ ⇒ F64
  a -f b = gen (subF one) ∘ ⟨ a , b ⟩

  _*f_ : ∀ {Γ} → Γ ⇒ F64 → Γ ⇒ F64 → Γ ⇒ F64
  a *f b = gen (mulF one) ∘ ⟨ a , b ⟩

dualRing : ∀ {Γ : Obj} → RingOps (Dual Γ)
dualRing = record
  { 0#   = c₀ 0 , c₀ 0
  ; 1#   = c₀ 1 , c₀ 0
  ; _+R_ = λ (a , a′) (b , b′) → (a +f b) , (a′ +f b′)
  ; _-R_ = λ (a , a′) (b , b′) → (a -f b) , (a′ -f b′)
  ; _*R_ = λ (a , a′) (b , b′) → (a *f b) , ((a′ *f b) +f (a *f b′))
  ; negR = λ (a , a′) → (c₀ 0 -f a) , (c₀ 0 -f a′)
  }

-- Toy differentiable likelihood kernel (squared residual + ½θ²),
-- demonstrating exact AD through `profileNLL` verbatim!
dualQuadLikelihood : ∀ {Γ : Obj} → LikelihoodOps (Dual Γ)
dualQuadLikelihood = record
  { ring        = dualRing
  ; negLogPois  = λ (obs , obs′) (exp , exp′) →
                    let d  = obs -f exp
                        d′ = obs′ -f exp′
                    in (d *f d) , ((c₀ 2 *f d) *f d′)
  ; negLogGauss = λ (θ , θ′) →
                    (θ *f θ) , ((c₀ 2 *f θ) *f θ′)
  }

-- Emit `(NLL, ∂NLL/∂θ₀)` for the 2-bin, 1-variation example in `LowerStats`.
exampleProfileNLL-dθ : ExampleStatsIn ⇒ (F64 × F64)
exampleProfileNLL-dθ =
  let obs₀ = π₁ , c₀ 0
      obs₁ = (π₁ ∘ π₂) , c₀ 0
      μ    = (π₁ ∘ π₂ ∘ π₂) , c₀ 0
      θ₀   = (π₂ ∘ π₂ ∘ π₂) , c₀ 1   -- seed dθ₀ = 1 to differentiate w.r.t. θ₀!
      k    : ℕ → Dual ExampleStatsIn
      k    = λ n → c₀ n , c₀ 0
      sig  = variation (k 10 ∷ k 20 ∷ []) ((k 12 ∷ k 18 ∷ []) ∷ [])
      bkg  = variation (k 5  ∷ k 5  ∷ []) ((k 5  ∷ k 5  ∷ []) ∷ [])
      (val , grad) = profileNLL dualQuadLikelihood (obs₀ ∷ obs₁ ∷ []) μ sig bkg (θ₀ ∷ [])
  in ⟨ val , grad ⟩

exampleProfileNLL-dθ-MLIR : String
exampleProfileNLL-dθ-MLIR = render (func "hep_profile_nll_dtheta" ExampleStatsIn (F64 × F64) exampleProfileNLL-dθ ∷ [])

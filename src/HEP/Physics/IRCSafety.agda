{-# OPTIONS --without-K --safe #-}

-- Abstract Infrared and Collinear (IRC) safety certificate interface.
--
-- Designed as the integration seam for `agda-jet`
-- (`https://github.com/cspollard/agda-jet.git`), which supplies machine-checked
-- ε-δ proofs of IRC safety for e⁺e⁻ kₜ, hadron kₜ, Cambridge/Aachen, and
-- anti-kₜ jet clustering algorithms.
--
-- Key theorem: composing an `IRCSafeAlg` with an `IRCSafeObs` yields an
-- end-to-end `IRCSafeObs` on raw particle lists!
--
-- The analysis pipeline does not use it, so nothing can be said about the IRC
-- safety of an `Expr`. It is used by `HEP.Jet.Adapter`.
module HEP.Physics.IRCSafety where

open import Data.List.Base using (List)
open import Function.Base using (_∘_)

open import HEP.Physics.Kinematics using (LVec)

-- Abstract closeness / equivalence relations representing ε-δ neighborhoods
-- (instantiated with constructive real ε-δ relations from `agda-reals` /
-- `agda-jet`, or propositional equality for exact discrete tests).
record IRCRel (R : Set) : Set₁ where
  field
    -- Soft emission relation: `SoftEmit e₁ e₂` means `e₂` is obtained from
    -- `e₁` by inserting an arbitrarily soft particle.
    SoftEmit : List (LVec R) → List (LVec R) → Set
    -- Collinear split relation: `CollinearSplit e₁ e₂` means `e₂` splits a
    -- particle of `e₁` into two collinear daughters conserving momentum.
    CollinearSplit : List (LVec R) → List (LVec R) → Set
    -- Indistinguishability on clustered jet lists / observables.
    _≈jets_ : List (LVec R) → List (LVec R) → Set

open IRCRel

-- A jet clustering algorithm carrying machine-checked IRC safety witnesses.
record IRCSafeAlg {R : Set} (rel : IRCRel R) : Set₁ where
  field
    cluster : List (LVec R) → List (LVec R)
    ir-safe : ∀ {e₁ e₂} → SoftEmit rel e₁ e₂ → _≈jets_ rel (cluster e₁) (cluster e₂)
    c-safe  : ∀ {e₁ e₂} → CollinearSplit rel e₁ e₂ → _≈jets_ rel (cluster e₁) (cluster e₂)

open IRCSafeAlg public

-- An observable invariant under soft emissions and collinear splits.
record IRCSafeObs {R O : Set} (rel : IRCRel R) (EqO : O → O → Set) : Set₁ where
  field
    obs     : List (LVec R) → O
    obs-ir  : ∀ {e₁ e₂} → _≈jets_ rel e₁ e₂ → EqO (obs e₁) (obs e₂)

open IRCSafeObs public

-- Compositionality theorem: applying an IRC-safe observable to the output of
-- an IRC-safe jet algorithm yields an end-to-end IRC-safe event observable!
record EndToEndIRC {R O : Set} (rel : IRCRel R) (EqO : O → O → Set) : Set₁ where
  field
    evalObs   : List (LVec R) → O
    event-ir  : ∀ {e₁ e₂} → SoftEmit rel e₁ e₂ → EqO (evalObs e₁) (evalObs e₂)
    event-col : ∀ {e₁ e₂} → CollinearSplit rel e₁ e₂ → EqO (evalObs e₁) (evalObs e₂)

composeIRC
  : ∀ {R O : Set} {rel : IRCRel R} {EqO : O → O → Set}
  → IRCSafeAlg rel
  → IRCSafeObs rel EqO
  → EndToEndIRC rel EqO
composeIRC alg o = record
  { evalObs   = obs o ∘ cluster alg
  ; event-ir  = λ p → obs-ir o (ir-safe alg p)
  ; event-col = λ p → obs-ir o (c-safe alg p)
  }

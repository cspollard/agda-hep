{-# OPTIONS --without-K --safe #-}

-- Pillar 3 adapter seam: integrating `agda-jet` (`deps/agda-jet`, library `JetAlg`)
-- with `HEP.Physics.IRCSafety`.
--
-- `agda-jet` provides machine-checked ε-δ IRC safety theorems:
--   * `Jet.Theorems.EEKtTheorems.EE-Kt-isIRCSafe`   (e⁺e⁻ Durham kₜ)
--   * `Jet.Theorems.GenKtTheorems.GenKt-isIRCSafe` (hadron kₜ, C/A, anti-kₜ)
--
-- This module packages a certificate pair `(collinearSafe × infraredSafe)` in
-- `agda-jet`'s shape into an `HEP.Physics.IRCSafety.IRCSafeAlg` so it composes
-- directly with any `IRCSafeObs` via `composeIRC`.
module HEP.Jet.Adapter where

open import Data.List.Base using (List)
open import Data.Product using (_×_; _,_; proj₁; proj₂)

open import HEP.Physics.Kinematics using (LVec)
open import HEP.Physics.IRCSafety using (IRCRel; IRCSafeAlg; IRCSafeObs; EndToEndIRC; composeIRC)

-- Construct an `IRCSafeAlg` directly from a pair `(collinearSafe , infraredSafe)`
-- matching the shape of `Jet.Theorems.EE-Kt-isIRCSafe` and `GenKt-isIRCSafe`.
fromJetSafetyPair
  : ∀ {R : Set} {rel : IRCRel R}
  → (cluster : List (LVec R) → List (LVec R))
  → (∀ {e₁ e₂} → IRCRel.CollinearSplit rel e₁ e₂ → IRCRel._≈jets_ rel (cluster e₁) (cluster e₂))
    × (∀ {e₁ e₂} → IRCRel.SoftEmit rel e₁ e₂ → IRCRel._≈jets_ rel (cluster e₁) (cluster e₂))
  → IRCSafeAlg rel
fromJetSafetyPair cluster (cSafe , irSafe) = record
  { cluster = cluster
  ; ir-safe = irSafe
  ; c-safe  = cSafe
  }

-- Direct pipeline: wrap a certified jet algorithm + an IRC-safe observable
-- into a single end-to-end IRC-safe event observable.
certifiedJetObservable
  : ∀ {R O : Set} {rel : IRCRel R} {EqO : O → O → Set}
  → (cluster : List (LVec R) → List (LVec R))
  → (∀ {e₁ e₂} → IRCRel.CollinearSplit rel e₁ e₂ → IRCRel._≈jets_ rel (cluster e₁) (cluster e₂))
    × (∀ {e₁ e₂} → IRCRel.SoftEmit rel e₁ e₂ → IRCRel._≈jets_ rel (cluster e₁) (cluster e₂))
  → IRCSafeObs rel EqO
  → EndToEndIRC rel EqO
certifiedJetObservable cluster certs o =
  composeIRC (fromJetSafetyPair cluster certs) o

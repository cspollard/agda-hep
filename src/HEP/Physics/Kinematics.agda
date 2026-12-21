{-# OPTIONS --without-K --safe #-}

-- Lorentz 4-vector kinematics parameterized over an abstract ring/field.
--
-- Designed to accept two distinct instantiations without changing physics code:
--   * `agda-reals` (`https://github.com/cspollard/agda-reals.git`) for exact
--     constructive real specification & IRC/numerical proofs;
--   * IEEE `f64` (via `agda-MLIR`) for high-performance compiled execution.
--
-- Core operations (`dotMinkowski`, `mass2`, `pt2`, `addLVec`, `scaleLVec`)
-- require only ring operations, so they stay total, `--without-K --safe`, and
-- testable by `refl` over `ℤ`!
module HEP.Physics.Kinematics where

open import Data.Integer.Base as ℤ using (ℤ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

-- Minimal commutative-ring interface (subset of ordered Heyting field in `agda-reals`).
record RingOps (R : Set) : Set where
  field
    0#    : R
    1#    : R
    _+R_  : R → R → R
    _-R_  : R → R → R
    _*R_  : R → R → R
    negR  : R → R

open RingOps

-- Exact integer ring instance for `refl`-checked unit tests.
intRing : RingOps ℤ
intRing = record
  { 0#   = ℤ.0ℤ
  ; 1#   = ℤ.1ℤ
  ; _+R_ = ℤ._+_
  ; _-R_ = ℤ._-_
  ; _*R_ = ℤ._*_
  ; negR = ℤ.-_
  }

-- Lorentz 4-vector (E, px, py, pz) with signature (+, -, -, -).
record LVec (R : Set) : Set where
  constructor mkLVec
  field
    energy : R
    px     : R
    py     : R
    pz     : R

open LVec public

zeroLVec : ∀ {R} → RingOps R → LVec R
zeroLVec ops = mkLVec (0# ops) (0# ops) (0# ops) (0# ops)

addLVec : ∀ {R} → RingOps R → LVec R → LVec R → LVec R
addLVec ops a b = mkLVec
  (_+R_ ops (energy a) (energy b))
  (_+R_ ops (px a)     (px b))
  (_+R_ ops (py a)     (py b))
  (_+R_ ops (pz a)     (pz b))

scaleLVec : ∀ {R} → RingOps R → R → LVec R → LVec R
scaleLVec ops s a = mkLVec
  (_*R_ ops s (energy a))
  (_*R_ ops s (px a))
  (_*R_ ops s (py a))
  (_*R_ ops s (pz a))

-- Minkowski inner product: a·b = E₁E₂ - (px₁px₂ + py₁py₂ + pz₁pz₂).
dotMinkowski : ∀ {R} → RingOps R → LVec R → LVec R → R
dotMinkowski ops a b =
  let e2  = _*R_ ops (energy a) (energy b)
      px2 = _*R_ ops (px a)     (px b)
      py2 = _*R_ ops (py a)     (py b)
      pz2 = _*R_ ops (pz a)     (pz b)
  in _-R_ ops e2 (_+R_ ops px2 (_+R_ ops py2 pz2))

-- Squared invariant mass: m² = p·p.
mass2 : ∀ {R} → RingOps R → LVec R → R
mass2 ops p = dotMinkowski ops p p

-- Squared transverse momentum: pT² = px² + py².
pt2 : ∀ {R} → RingOps R → LVec R → R
pt2 ops p = _+R_ ops (_*R_ ops (px p) (px p)) (_*R_ ops (py p) (py p))

-- Squared invariant mass of a two-particle system (e.g. Z → μ⁺μ⁻).
invMass2 : ∀ {R} → RingOps R → LVec R → LVec R → R
invMass2 ops a b = mass2 ops (addLVec ops a b)

-- Squared spatial ΔR approximation for rapidity-azimuth pairs (y, φ).
deltaR2 : ∀ {R} → RingOps R → R → R → R → R → R
deltaR2 ops y₁ φ₁ y₂ φ₂ =
  let dy = _-R_ ops y₁ y₂
      dφ = _-R_ ops φ₁ φ₂
  in _+R_ ops (_*R_ ops dy dy) (_*R_ ops dφ dφ)

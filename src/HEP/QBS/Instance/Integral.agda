{-# OPTIONS --without-K --safe --lossy-unification #-}

-- s-finite measures of `qbs` on plain sets, with the integral of a density and the operations of
-- `HEP.Stats.Measures`, and their laws.
--
-- A measure on `X` is kept as a measure on `Maybe X`, and `∫` puts 0 at `nothing`, so nothing there is seen.
-- This is only because a `qbs` pre-measure carries a random element of its space, so there is none, not even
-- the zero measure, on an empty one, while `none : M X` is wanted for every `X`.
open import QBS.Classical using (LEM₁; lemOf)

module HEP.QBS.Instance.Integral (lem₁ : LEM₁) where

open import Level using (lift; lower) renaming (suc to lsuc; zero to lzero)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
open import Data.Product.Base using (_,_)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Category
open import QBS.Limits using (_×Q_)
open import QBS.Colimits using (_+Q_; copair)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SumMeasure using (module SumMeasure)
open import QBS.Continuous.Product using (module Product)

open import HEP.QBS.Instance.Discrete

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A public
  using (_≈_; _+_; _*_; 0#; 1#; refl; sym; trans; *-cong; +-cong; zeroˡ; zeroʳ; *-identityˡ; commutativeSemiring)
  renaming (Carrier to W)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; TQ; ∫ᴹ; ∫ᶠ; ∫ᴹ-map; ∫ᴹ-cong; ∫ᴹ-η; ∫ᴹ-join; mapM; joinPre; module C)
open SFiniteReweight (lemOf lem₁) using (mulH; reweightPre; ∫ᴹ-reweight)
open SumMeasure lem₁ using (_⊕ᴹ_; ∫-⊕)
open Product (lemOf lem₁) using (cmul; ∫-prod; ∫-prod′; intL; intR; intL-pt; intR-pt)

open QBS
open Hom

private variable
  X Y : Set

------------------------------------------------------------------------
-- Measures and integrals
------------------------------------------------------------------------

Ω : Set → QBS S
Ω X = Disc (Maybe X)

M : Set → Set (lsuc lzero)
M X = C.Pre (XW (Ω X))

ext : (X → W) → Maybe X → W
ext f = maybe′ f 0#

T : (X → W) → Hom S (Ω X) WQ
T f = mor (ext f)

∫ : M X → (X → W) → W
∫ {X} μ f = ∫ᴹ {Ω X} μ (T f)

∫-cong : ∀ (μ : M X) {f g} → (∀ x → f x ≈ g x) → ∫ μ f ≈ ∫ μ g
∫-cong {X} μ {f} {g} p = ∫ᴹ-cong {Ω X} μ {T f} {T g} λ where
  (lift nothing)  → refl
  (lift (just x)) → p x

------------------------------------------------------------------------
-- Points, and nothing
------------------------------------------------------------------------

point : Maybe X → M X
point {X} mx = C.ηPre {XW (Ω X)} (1# , lift mx)

∫-point : ∀ (mx : Maybe X) f → ∫ (point mx) f ≈ ext f mx
∫-point {X} mx f = ∫ᴹ-η {Ω X} (lift mx) (T f)

ret : X → M X
ret x = point (just x)

none : M X
none = point nothing

∫-ret : ∀ (x : X) f → ∫ (ret x) f ≈ f x
∫-ret x f = ∫-point (just x) f

∫-none : ∀ (f : X → W) → ∫ none f ≈ 0#
∫-none f = ∫-point nothing f

------------------------------------------------------------------------
-- Kleisli extension
------------------------------------------------------------------------

kern : (X → M Y) → Maybe X → M Y
kern k = maybe′ k none

infixl 5 _>>=_
_>>=_ : M X → (X → M Y) → M Y
_>>=_ {X} {Y} μ k = joinPre {Ω Y} (mapM {Ω X} {TQ (Ω Y)} (mor (kern k)) μ)

∫->>= : ∀ (μ : M X) (k : X → M Y) f → ∫ (μ >>= k) f ≈ ∫ μ (λ x → ∫ (k x) f)
∫->>= {X} {Y} μ k f =
  trans (∫ᴹ-join {Ω Y} (mapM {Ω X} {TQ (Ω Y)} h μ) (T f))
    (trans (∫ᴹ-map {Ω X} {TQ (Ω Y)} h μ (∫ᶠ {Ω Y} (T f)))
      (∫ᴹ-cong {Ω X} μ {_∘H_ S {Ω X} {TQ (Ω Y)} {WQ} (∫ᶠ {Ω Y} (T f)) h} {T (λ x → ∫ (k x) f)} λ where
        (lift nothing)  → ∫-none f
        (lift (just x)) → refl))
  where h = mor {Y = TQ (Ω Y)} (kern k)

------------------------------------------------------------------------
-- Densities and sums
------------------------------------------------------------------------

infixr 7 _⊙_
_⊙_ : (X → W) → M X → M X
_⊙_ {X} d μ = reweightPre {Ω X} (T d) μ

∫-⊙ : ∀ d (μ : M X) f → ∫ (d ⊙ μ) f ≈ ∫ μ (λ x → d x * f x)
∫-⊙ {X} d μ f =
  trans (∫ᴹ-reweight {Ω X} (T d) μ (T f))
    (∫ᴹ-cong {Ω X} μ {mulH {Ω X} (T d) (T f)} {T (λ x → d x * f x)} λ where
      (lift nothing)  → zeroˡ _
      (lift (just x)) → refl)

codiag : Hom S (_+Q_ S (Ω X) (Ω X)) (Ω X)
codiag {X} = copair S (idH S {Ω X}) (idH S {Ω X})

infixl 6 _⊕_
_⊕_ : M X → M X → M X
_⊕_ {X} μ ν = mapM {_+Q_ S (Ω X) (Ω X)} {Ω X} codiag (_⊕ᴹ_ {Ω X} {Ω X} μ ν)

∫-⊕ᴹ : ∀ (μ ν : M X) f → ∫ (μ ⊕ ν) f ≈ ∫ μ f + ∫ ν f
∫-⊕ᴹ {X} μ ν f =
  trans (∫ᴹ-map {_+Q_ S (Ω X) (Ω X)} {Ω X} codiag (_⊕ᴹ_ {Ω X} {Ω X} μ ν) (T f))
    (trans (∫-⊕ {Ω X} {Ω X} μ ν F)
      (+-cong (∫ᴹ-cong {Ω X} μ {_} {T f} (λ _ → refl)) (∫ᴹ-cong {Ω X} ν {_} {T f} (λ _ → refl))))
  where F = _∘H_ S {_+Q_ S (Ω X) (Ω X)} {Ω X} {WQ} (T f) codiag

------------------------------------------------------------------------
-- Scalars, and Fubini
------------------------------------------------------------------------

∫-* : ∀ (μ : M X) c f → ∫ μ (λ x → c * f x) ≈ c * ∫ μ f
∫-* {X} μ c f =
  trans (∫ᴹ-cong {Ω X} μ {T (λ x → c * f x)} {mulH {Ω X} (constW {Ω X} c) (T f)} λ where
      (lift nothing)  → sym (zeroʳ _)
      (lift (just x)) → refl)
    (cmul {Ω X} μ c (T f))

∫-zero : ∀ (μ : M X) → ∫ μ (λ _ → 0#) ≈ 0#
∫-zero μ = trans (∫-cong μ (λ _ → sym (zeroˡ 0#))) (trans (∫-* μ 0# (λ _ → 0#)) (zeroˡ _))

∫-swap : ∀ (μ : M X) (ν : M Y) (f : X → Y → W)
       → ∫ μ (λ x → ∫ ν (f x)) ≈ ∫ ν (λ y → ∫ μ (λ x → f x y))
∫-swap {X} {Y} μ ν f =
  trans (∫ᴹ-cong {Ω X} μ {T (λ x → ∫ ν (f x))} {intR {Ω X} {Ω Y} ν g} ptR)
    (trans (sym (∫-prod′ {Ω X} {Ω Y} μ ν g))
      (trans (∫-prod {Ω X} {Ω Y} μ ν g)
        (∫ᴹ-cong {Ω Y} ν {intL {Ω X} {Ω Y} μ g} {T (λ y → ∫ μ (λ x → f x y))} ptL)))
  where
    row : Maybe X → Hom S (Ω Y) WQ
    row = maybe′ (λ x → T (f x)) (constW {Ω Y} 0#)

    g : Hom S (_×Q_ S (Ω X) (Ω Y)) WQ
    g = mor₂ {B = Ω Y} {Y = WQ} row

    zero-row : ∫ᴹ {Ω Y} ν (constW {Ω Y} 0#) ≈ 0#
    zero-row = trans (∫ᴹ-cong {Ω Y} ν {constW {Ω Y} 0#} {T (λ _ → 0#)} λ where
        (lift nothing)  → refl
        (lift (just _)) → refl)
      (∫-zero ν)

    ptR : ∀ x → map (T (λ x → ∫ ν (f x))) ⟨$⟩ x ≈ map (intR {Ω X} {Ω Y} ν g) ⟨$⟩ x
    ptR (lift nothing)  = sym (trans (intR-pt {Ω X} {Ω Y} ν g (lift nothing))
      (trans (∫ᴹ-cong {Ω Y} ν {_} {constW {Ω Y} 0#} (λ _ → refl)) zero-row))
    ptR (lift (just x)) = sym (trans (intR-pt {Ω X} {Ω Y} ν g (lift (just x)))
      (∫ᴹ-cong {Ω Y} ν {_} {T (f x)} (λ _ → refl)))

    column : (y : Maybe Y) → ∀ x → map g ⟨$⟩ (x , lift y) ≈ map (T (λ x → ext (f x) y)) ⟨$⟩ x
    column nothing  (lift nothing)  = refl
    column nothing  (lift (just x)) = refl
    column (just y) (lift nothing)  = refl
    column (just y) (lift (just x)) = refl

    ptL : ∀ y → map (intL {Ω X} {Ω Y} μ g) ⟨$⟩ y ≈ map (T (λ y → ∫ μ (λ x → f x y))) ⟨$⟩ y
    ptL (lift nothing)  = trans (intL-pt {Ω X} {Ω Y} μ g (lift nothing))
      (trans (∫ᴹ-cong {Ω X} μ {_} {T (λ _ → 0#)} (column nothing)) (∫-zero μ))
    ptL (lift (just y)) = trans (intL-pt {Ω X} {Ω Y} μ g (lift (just y)))
      (∫ᴹ-cong {Ω X} μ {_} {T (λ x → f x y)} (column (just y)))

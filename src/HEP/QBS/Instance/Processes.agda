{-# OPTIONS --without-K --safe --lossy-unification #-}

-- The instance of `HEP.Stats.Poisson.Processes`.
--
-- `restr μ` is `μ` with what it has at `nothing` removed. `Exp μ` is `ExpM (restr μ)` of `qbs`, on `ListQ`, read
-- as lists by `seqH`. `PPP-select` is `PPP-selectM` of `qbs` along `split k`.
open import QBS.Classical using (LEM₁; lemOf)

module HEP.QBS.Instance.Processes (lem₁ : LEM₁) where

open import Level using (Lift; lift; lower) renaming (suc to lsuc; zero to lzero)
open import Data.List.Base using (List; []; _∷_; mapMaybe)
open import Data.Maybe.Base as Maybe using (Maybe; just; nothing; maybe′)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ; _,_)
open import Function.Bundles using (_⟨$⟩_)
open import Relation.Binary.PropositionalEquality.Core using (subst)

open import QBS.Core
open import QBS.Category
open import QBS.Limits using (1Q)
open import QBS.Colimits using (_+Q_)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Exp using (module Exp)
import QBS.Analysis.ExpLower as EL
open import QBS.Analysis.NegExp using (module NegExp)
open import QBS.Analysis.NegExpAdd using (module NegExpAdd)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.ListQ using (module ListQ)
open import QBS.Continuous.ExpMeasure using (module ExpMeasure)
open import QBS.Continuous.PoissonProcess using (module PoissonProcess)
open import QBS.Continuous.PoissonKernel using (module PoissonKernel)
open import QBS.Continuous.PoissonSelect using (module PoissonSelect)

open import HEP.Stats.Measures using (Measures)
import HEP.Stats.Poisson as Poisson
open import HEP.QBS.Instance.Discrete
open import HEP.QBS.Instance.Integral lem₁ hiding (refl; sym; trans; _⊙_; _>>=_; ret; none)
open import HEP.QBS.Instance.Measures lem₁ using (measures)
open import HEP.QBS.Instance.Lists lem₁

open Lebesgue (lemOf lem₁) using (A)
open OmegaSemiring A
  using (_≤_; refl; sym; trans; setoid; ≤-trans; ≤-reflexive)
open import Relation.Binary.Reasoning.Setoid setoid
open Exp A using (natE)
open Bounded A using (Bnd; natE≈nat)
open NegExp (lemOf lem₁) using (negExp; negExp-cong; negExp-zero; negExp-expC-nat)
open NegExpAdd (lemOf lem₁) using (negExp-⊕)
open Weights (lemOf lem₁) using (WQ; constW)
open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-map; ∫ᴹ-cong; _≈ᴹ_; mapM; module C)
open SFiniteReweight (lemOf lem₁) using (mulH; reweightPre; ∫ᴹ-reweight)
open SFiniteNorm (lemOf lem₁) using (massP)
open ListQ lem₁ using (ListQ; prodL)
open ExpMeasure lem₁ using (ExpM; ∫-ExpM; ExpM-cong; ExpM-density)
open PoissonProcess lem₁ using (PPP-∫) renaming (PPP to PPPq)
open PoissonKernel lem₁ using (PPP-cong)
open PoissonSelect lem₁ using (onˡ; selectL; selectM; ∫-selectM; PPP-selectM)
open Measures measures
  using (_⊙_; _>>=_; ret; none; mass; map; constantly; maybe-ret; ∏; ∫-map)
open QBS

private variable
  X Y : Set

------------------------------------------------------------------------
-- What is seen of a measure
------------------------------------------------------------------------

one : X → W
one _ = 1#

restr : M X → M X
restr μ = one ⊙ μ

restr-∫ : ∀ (μ : M X) (G : Hom S (Ω X) WQ) → ∫ᴹ {Ω X} (restr μ) G ≈ ∫ μ (λ x → Hom.map G ⟨$⟩ lift (just x))
restr-∫ {X} μ G =
  trans (∫ᴹ-reweight {Ω X} (T one) μ G)
    (∫ᴹ-cong {Ω X} μ {mulH {Ω X} (T one) G} {T (λ x → Hom.map G ⟨$⟩ lift (just x))} λ where
      (lift nothing)  → zeroˡ _
      (lift (just x)) → *-identityˡ _)

massP-restr : ∀ (μ : M X) → massP {Ω X} (restr μ) ≈ mass μ
massP-restr {X} μ = restr-∫ μ (constW {Ω X} 1#)

------------------------------------------------------------------------
-- The exponential
------------------------------------------------------------------------

opaque
  exp⁻ : W → W
  exp⁻ = negExp

  exp⁻-def : ∀ v → exp⁻ v ≈ negExp v
  exp⁻-def v = refl

  exp⁻-cong : ∀ {a b} → a ≈ b → exp⁻ a ≈ exp⁻ b
  exp⁻-cong {a} {b} = negExp-cong {a} {b}

  exp⁻-0 : exp⁻ 0# ≈ 1#
  exp⁻-0 = negExp-zero

  exp⁻-+ : ∀ a b → exp⁻ (a + b) ≈ exp⁻ a * exp⁻ b
  exp⁻-+ = negExp-⊕

-- a test on lists, as a test on sequences
on : (List X → W) → Hom S (ListQ (Ω X)) WQ
on {X} F = _∘H_ S {ListQ (Ω X)} {Ω (List X)} {WQ} (T F) seqH

Exp : M X → M (List X)
Exp {X} μ = mapM {ListQ (Ω X)} {Ω (List X)} seqH (ExpM {Ω X} (restr μ))

∫-Exp : ∀ (μ : M X) F → ∫ (Exp μ) F ≈ ∫ᴹ {ListQ (Ω X)} (ExpM {Ω X} (restr μ)) (on F)
∫-Exp {X} μ F = ∫ᴹ-map {ListQ (Ω X)} {Ω (List X)} seqH (ExpM {Ω X} (restr μ)) (T F)

Exp-cong : ∀ {μ ν : M X} → (∀ f → ∫ μ f ≈ ∫ ν f) → ∀ F → ∫ (Exp μ) F ≈ ∫ (Exp ν) F
Exp-cong {X} {μ} {ν} e F =
  trans (∫-Exp μ F) (trans (ExpM-cong {Ω X} {restr μ} {restr ν} same (on F)) (sym (∫-Exp ν F)))
  where
    same : _≈ᴹ_ {Ω X} (restr μ) (restr ν)
    same G = trans (restr-∫ μ G) (trans (e _) (sym (restr-∫ ν G)))

Exp-density : ∀ g (ρ : M X) F → ∫ (Exp (g ⊙ ρ)) F ≈ ∫ (∏ g ⊙ Exp ρ) F
Exp-density {X} g ρ F = begin
  ∫ (Exp (g ⊙ ρ)) F                              ≈⟨ ∫-Exp (g ⊙ ρ) F ⟩
  ∫ᴹ {L} (ExpM {Ω X} (restr (g ⊙ ρ))) (on F)     ≈⟨ ExpM-cong {Ω X} {restr (g ⊙ ρ)} {gσ} moved (on F) ⟩
  ∫ᴹ {L} (ExpM {Ω X} gσ) (on F)                  ≈⟨ ExpM-density {Ω X} (T g) (restr ρ) (on F) ⟩
  ∫ᴹ {L} (reweightPre {L} (prodL (T g)) E) (on F)  ≈⟨ ∫ᴹ-reweight {L} (prodL (T g)) E (on F) ⟩
  ∫ᴹ {L} E (mulH {L} (prodL (T g)) (on F))
    ≈⟨ ∫ᴹ-cong {L} E {mulH {L} (prodL (T g)) (on F)} {on (λ ys → ∏ g ys * F ys)} pt ⟩
  ∫ᴹ {L} E (on (λ ys → ∏ g ys * F ys))           ≈⟨ ∫-Exp ρ _ ⟨
  ∫ (Exp ρ) (λ ys → ∏ g ys * F ys)               ≈⟨ ∫-⊙ (∏ g) (Exp ρ) F ⟨
  ∫ (∏ g ⊙ Exp ρ) F ∎
  where
    L = ListQ (Ω X)
    E = ExpM {Ω X} (restr ρ)
    gσ = reweightPre {Ω X} (T g) (restr ρ)

    moved : _≈ᴹ_ {Ω X} (restr (g ⊙ ρ)) gσ
    moved G = begin
      ∫ᴹ {Ω X} (restr (g ⊙ ρ)) G                        ≈⟨ restr-∫ (g ⊙ ρ) G ⟩
      ∫ (g ⊙ ρ) (λ x → Hom.map G ⟨$⟩ lift (just x))     ≈⟨ ∫-⊙ g ρ _ ⟩
      ∫ ρ (λ x → g x * (Hom.map G ⟨$⟩ lift (just x)))   ≈⟨ restr-∫ ρ (mulH {Ω X} (T g) G) ⟨
      ∫ᴹ {Ω X} (restr ρ) (mulH {Ω X} (T g) G)           ≈⟨ ∫ᴹ-reweight {Ω X} (T g) (restr ρ) G ⟨
      ∫ᴹ {Ω X} gσ G ∎

    weigh : ∀ m → ext (∏ g) m * ext F m ≈ ext (λ ys → ∏ g ys * F ys) m
    weigh nothing  = zeroˡ _
    weigh (just _) = refl

    pt : ∀ xs → Hom.map (mulH {L} (prodL (T g)) (on F)) ⟨$⟩ xs ≈ Hom.map (on (λ ys → ∏ g ys * F ys)) ⟨$⟩ xs
    pt xs = trans (*-cong (seq-prod g xs) refl) (weigh (seq xs))

------------------------------------------------------------------------
-- The Poisson process
------------------------------------------------------------------------

PPP : M X → M (List X)
PPP μ = constantly (exp⁻ (mass μ)) (Exp μ)

∫-PPP′ : ∀ (μ : M X) F → ∫ (PPP μ) F ≈ exp⁻ (mass μ) * ∫ᴹ {ListQ (Ω X)} (ExpM {Ω X} (restr μ)) (on F)
∫-PPP′ μ F = trans (∫-⊙ _ (Exp μ) F) (trans (∫-* (Exp μ) _ F) (*-cong refl (∫-Exp μ F)))

∫-PPP : ∀ (μ : M X) F → ∫ (PPP μ) F ≈ ∫ᴹ {ListQ (Ω X)} (PPPq {Ω X} (restr μ)) (on F)
∫-PPP {X} μ F = trans (∫-PPP′ μ F)
  (trans (*-cong (trans (exp⁻-def _) (negExp-cong (sym (massP-restr μ)))) refl)
         (sym (PPP-∫ {Ω X} (restr μ) (on F))))

finite-natE : ∀ {v w} → v ≈ w → Bnd w → Σ ℕ (λ n → v ≤ natE n)
finite-natE e (n , h) = n , ≤-trans (≤-reflexive e) (≤-trans h (≤-reflexive (sym (natE≈nat n))))

PPP-prob′ : ∀ (μ : M X) → Bnd (mass μ) → mass (PPP μ) ≈ 1#
PPP-prob′ {X} μ fin =
  let N , below = finite-natE {x} {mass μ} mx fin
  in begin
    mass (PPP μ)                                       ≈⟨ ∫-PPP′ μ (λ _ → 1#) ⟩
    exp⁻ (mass μ) * ∫ᴹ {L} E (on (λ _ → 1#))
      ≈⟨ *-cong (trans (exp⁻-def _) (negExp-cong (sym mx)))
                (∫ᴹ-cong {L} E {on (λ _ → 1#)} {prodL (T one)} (λ xs → sym (ones xs))) ⟩
    negExp x * ∫ᴹ {L} E (prodL (T one))                ≈⟨ *-cong refl (∫-ExpM {Ω X} (restr μ) (T one)) ⟩
    negExp x * EL.expC (lemOf lem₁) x                  ≈⟨ negExp-expC-nat x N below ⟩
    1# ∎
  where
    L = ListQ (Ω X)
    E = ExpM {Ω X} (restr μ)
    x = ∫ᴹ {Ω X} (restr μ) (T one)

    mx : x ≈ mass μ
    mx = trans (restr-∫ μ (T one)) refl

    ∏-one : ∀ (l : List X) → ∏ one l ≈ 1#
    ∏-one []      = refl
    ∏-one (_ ∷ l) = trans (*-identityˡ _) (∏-one l)

    all-one : ∀ (m : Maybe (List X)) → ext (∏ one) m ≈ ext (λ _ → 1#) m
    all-one nothing  = refl
    all-one (just l) = ∏-one l

    ones : ∀ xs → Hom.map (prodL (T one)) ⟨$⟩ xs ≈ Hom.map (on (λ _ → 1#)) ⟨$⟩ xs
    ones xs = trans (seq-prod one xs) (all-one (seq xs))

------------------------------------------------------------------------
-- Selection
------------------------------------------------------------------------

selected : (X → Maybe Y) → M X → M Y
selected k μ = μ >>= λ x → maybe-ret (k x)

module Selection {X Y : Set} (k : X → Maybe Y) (μ : M X) (fin : Bnd (mass μ)) where

  private
    LX = ListQ (Ω X)
    LY = ListQ (Ω Y)
    σ = restr μ
    h = splitH k

    none₀ : ∣ Ω Y ∣
    none₀ = lift nothing

    -- the library's selected part of `σ`, for which `nothing` is the point that `Ω Y` needs
    σₖ : C.Pre (XW (Ω Y))
    σₖ = selectM {Ω X} {Ω Y} none₀ h σ

    same : _≈ᴹ_ {Ω Y} σₖ (restr (selected k μ))
    same G = begin
      ∫ᴹ {Ω Y} σₖ G                                              ≈⟨ ∫-selectM {Ω X} {Ω Y} none₀ h σ G ⟩
      ∫ᴹ {Ω X} σ (_∘H_ S {Ω X} {_+Q_ S (Ω Y) (1Q S)} {WQ} (onˡ {Ω Y} G) h)  ≈⟨ restr-∫ μ _ ⟩
      ∫ μ (λ x → Hom.map (onˡ {Ω Y} G) ⟨$⟩ branch (k x))         ≈⟨ ∫-cong μ (λ x → cases (k x)) ⟩
      ∫ μ (λ x → ∫ (maybe-ret (k x)) g)                          ≈⟨ ∫->>= μ (λ x → maybe-ret (k x)) g ⟨
      ∫ (selected k μ) g                                         ≈⟨ restr-∫ (selected k μ) G ⟨
      ∫ᴹ {Ω Y} (restr (selected k μ)) G ∎
      where
        g = λ y → Hom.map G ⟨$⟩ lift (just y)

        cases : ∀ r → Hom.map (onˡ {Ω Y} G) ⟨$⟩ branch r ≈ ∫ (maybe-ret r) g
        cases (just y) = sym (∫-ret y g)
        cases nothing  = sym (∫-none g)

  select : ∀ F → ∫ (map (mapMaybe k) (PPP μ)) F ≈ ∫ (PPP (selected k μ)) F
  select F =
    let N , below = finite-natE {massP {Ω X} σ} {mass μ} (massP-restr μ) fin
    in begin
      ∫ (map (mapMaybe k) (PPP μ)) F                             ≈⟨ ∫-map (mapMaybe k) (PPP μ) F ⟩
      ∫ (PPP μ) (λ l → F (mapMaybe k l))                         ≈⟨ ∫-PPP μ _ ⟩
      ∫ᴹ {LX} (PPPq {Ω X} σ) (on (λ l → F (mapMaybe k l)))
        ≈⟨ ∫ᴹ-cong {LX} (PPPq {Ω X} σ) {t} {on (λ l → F (mapMaybe k l))} pt ⟨
      ∫ᴹ {LX} (PPPq {Ω X} σ) t                                   ≈⟨ ∫ᴹ-map {LX} {LY} sel (PPPq {Ω X} σ) (on F) ⟨
      ∫ᴹ {LY} (mapM {LX} {LY} sel (PPPq {Ω X} σ)) (on F)         ≈⟨ PPP-selectM {Ω X} {Ω Y} none₀ h σ N below (on F) ⟩
      ∫ᴹ {LY} (PPPq {Ω Y} σₖ) (on F)                             ≈⟨ PPP-cong {Ω Y} {σₖ} {restr (selected k μ)} same (on F) ⟩
      ∫ᴹ {LY} (PPPq {Ω Y} (restr (selected k μ))) (on F)         ≈⟨ ∫-PPP (selected k μ) F ⟨
      ∫ (PPP (selected k μ)) F ∎
    where
      sel = selectL {Ω X} {Ω Y} {1Q S} h
      t = _∘H_ S {LX} {LY} {WQ} (on F) sel

      relabel : ∀ m → ext F (Maybe.map (mapMaybe k) m) ≈ ext (λ l → F (mapMaybe k l)) m
      relabel nothing  = refl
      relabel (just _) = refl

      pt : ∀ xs → Hom.map t ⟨$⟩ xs ≈ Hom.map (on (λ l → F (mapMaybe k l))) ⟨$⟩ xs
      pt xs = trans (subst (λ m → Hom.map t ⟨$⟩ xs ≈ ext F m) (seq-select k xs) refl)
                    (relabel (seq xs))

processes : Poisson.Processes measures
processes = record
  { exp⁻        = exp⁻
  ; Exp         = Exp
  ; exp⁻-cong   = exp⁻-cong
  ; exp⁻-0      = exp⁻-0
  ; exp⁻-+      = exp⁻-+
  ; Exp-cong    = Exp-cong
  ; Exp-density = Exp-density
  ; PPP-prob    = PPP-prob′
  ; PPP-select  = λ k μ fin → Selection.select k μ fin
  }

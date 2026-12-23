{-# OPTIONS --safe --without-K #-}

-- The exponential of a measure, and the Poisson process, on finite sequences.
-- A prototype written for `agda-hep`, offered to `qbs` (see `docs/qbs-requests.md`
-- there). It checks against `qbs` at 1c89633 (`main`) and adds no assumptions, but is not part of
-- the build of either library.
--   * `ListQ X`, finite sequences: the countable coproduct of the powers of X;
--   * `ExpM μ = ∑ₙ (1/n!) μⁿ` on `ListQ X`, for any s-finite μ;
--   * `∫-ExpM`: ∫ ∏ᵢ g(xᵢ) d(ExpM μ) ≈ exp (∫ g dμ);
--   * `ExpM-density`: ExpM (g ⊙ μ) ≈ (∏ g) ⊙ ExpM μ;  `ExpM-map`: ExpM (h₊ μ) ≈ (ListQ h)₊ (ExpM μ);
--   * `PPP μ = e^{−μ(X)} ExpM μ`, a probability when μ(X) is bounded (`PPP-prob`);
--   * `PPP-likelihood`: PPP (g ⊙ ρ) ≈ L ⊙ ExpM ρ, with L(x₁ … xₙ) = e^{−∫ g dρ} ∏ᵢ g(xᵢ).
-- Route: term by term in n, from `FinProd.∫-rectⁿ`, `ProdReweight.prod-reweight` and `ProdMap.map-prod`.
module PoissonProcess where

open import Level using (Lift; lift; lower)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_)
open import Function.Bundles using (_⟨$⟩_)
open import Relation.Binary.PropositionalEquality.Core using () renaming (refl to ≡refl)
open import Relation.Binary.Bundles using (Setoid)

open import QBS.Core
open import QBS.Analysis.LowerReals using (_⊑_)
open import QBS.Category
open import QBS.Complete using (ΣQ; copairΣ)
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Series using (module Series)
open import QBS.Analysis.Exp using (module Exp)
import QBS.Analysis.ExpLower as EL
open import QBS.Analysis.NegExp using (module NegExp)
open import QBS.Continuous.ProdReweight using (module ProdReweight)
open import QBS.Continuous.ProdMap using (module ProdMap)
open import QBS.Continuous.Product using (module Product)
open import QBS.Limits using (1Q)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteSum using (module SFiniteSum)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.FinProd using (module FinProd)

module PoissonProcess (lem₁ : LEM₁) where
  open Lebesgue (lemOf lem₁) using (A)
  open OmegaSemiring A using (_≈_; _*_; 1#; refl; sym; trans; *-cong; *-assoc; *-identityˡ) renaming (Carrier to ∣A∣)
  open Series A using (∑ᶠ; ∑ᶠ-cong)
  open Exp A using (pw; natE)
  open EL using (expC)
  open Weights (lemOf lem₁) using (WQ; constW)
  open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-map; ∫ᴹ-cong; _≈ᴹ_; mapM; module C)
  open SFiniteSum (lemOf lem₁) using (scalePre; ∫ᴹ-scale; sumPre; ∫ᴹ-sum)
  open FinProd lem₁ using (ΠQ; prodT; ∏ⁿ; prodⁿ; ∫-rectⁿ)
  open SFiniteReweight (lemOf lem₁) using (mulH; reweightPre; ∫ᴹ-reweight)
  open ProdReweight (lemOf lem₁) using (prod-reweight)
  open ProdMap (lemOf lem₁) using (map-prod; _×H_; mapM-id)
  open Product (lemOf lem₁) using (prodPre; prod-cong; cmul)
  open NegExp (lemOf lem₁) using (negExp; negExp-expC-nat)
  open QBS
  open Hom
  open RandomSource S using (idx-const)

  Pow : QBS S → ℕ → QBS S
  Pow X n = ΠQ n (λ _ → X)

  ListQ : QBS S → QBS S
  ListQ X = ΣQ S (λ n → Pow X (lower n))

  inj : ∀ {X} n → Hom S (Pow X n) (ListQ X)
  inj {X} n = record
    { map = record { to = λ x → lift n , x ; cong = λ e → ≡refl , e }
    ; map-random = λ {γ} r → constₛ 0 , idx-const 0 , (λ _ → lift n , γ , r) , λ _ → Setoid.refl (Carrier (ListQ X))
    }

  prodL : ∀ {X} → Hom S X WQ → Hom S (ListQ X) WQ
  prodL {X} g = copairΣ S (λ n → Pow X (lower n)) (λ n → prodT (lower n) (λ _ → X) (λ _ → g))

  fact⁻¹ : ℕ → ∣A∣
  fact⁻¹ = EL.ι (lemOf lem₁)

  layer : ∀ {X} → C.Pre (XW X) → ℕ → C.Pre (XW (ListQ X))
  layer {X} μ n = scalePre {ListQ X} (fact⁻¹ n) (mapM {Pow X n} {ListQ X} (inj n) (prodⁿ n (λ _ → X) (λ _ → μ)))

  ExpM : ∀ {X} → C.Pre (XW X) → C.Pre (XW (ListQ X))
  ExpM {X} μ = sumPre {ListQ X} (layer μ)

  ∏-const : ∀ n a → ∏ⁿ n (λ _ → a) ≈ pw a n
  ∏-const zero a = refl
  ∏-const (suc n) a = *-cong refl (∏-const n a)

  ∫-ExpM : ∀ {X} (μ : C.Pre (XW X)) (g : Hom S X WQ) →
    ∫ᴹ {ListQ X} (ExpM μ) (prodL g) ≈ expC (lemOf lem₁) (∫ᴹ {X} μ g)
  ∫-ExpM {X} μ g = trans (∫ᴹ-sum {ListQ X} (layer μ) (prodL g)) (∑ᶠ-cong term)
    where
      term : ∀ n → ∫ᴹ {ListQ X} (layer μ n) (prodL g) ≈ fact⁻¹ n * pw (∫ᴹ {X} μ g) n
      term n = trans (∫ᴹ-scale {ListQ X} (fact⁻¹ n) _ (prodL g))
        (*-cong refl
          (trans (∫ᴹ-map {Pow X n} {ListQ X} (inj n) (prodⁿ n (λ _ → X) (λ _ → μ)) (prodL g))
            (trans (∫ᴹ-cong {Pow X n} (prodⁿ n (λ _ → X) (λ _ → μ))
                      {_∘H_ S {Pow X n} {ListQ X} {WQ} (prodL g) (inj n)} {prodT n (λ _ → X) (λ _ → g)} (λ _ → refl))
              (trans (∫-rectⁿ n (λ _ → X) (λ _ → μ) (λ _ → g)) (∏-const n _)))))

  layer-∫ : ∀ {X} (μ : C.Pre (XW X)) n F →
    ∫ᴹ {ListQ X} (layer μ n) F ≈ fact⁻¹ n * ∫ᴹ {Pow X n} (prodⁿ n (λ _ → X) (λ _ → μ)) (_∘H_ S {Pow X n} {ListQ X} {WQ} F (inj n))
  layer-∫ {X} μ n F = trans (∫ᴹ-scale {ListQ X} (fact⁻¹ n) _ F)
    (*-cong refl (∫ᴹ-map {Pow X n} {ListQ X} (inj n) (prodⁿ n (λ _ → X) (λ _ → μ)) F))

  -- the density of a power
  pow-density : ∀ {X} (g : Hom S X WQ) (μ : C.Pre (XW X)) n →
    _≈ᴹ_ {Pow X n} (prodⁿ n (λ _ → X) (λ _ → reweightPre {X} g μ))
                   (reweightPre {Pow X n} (prodT n (λ _ → X) (λ _ → g)) (prodⁿ n (λ _ → X) (λ _ → μ)))
  pow-density {X} g μ zero F = sym (trans (∫ᴹ-reweight {1Q S} (prodT zero (λ _ → X) (λ _ → g)) (prodⁿ zero (λ _ → X) (λ _ → μ)) F)
    (∫ᴹ-cong {1Q S} (prodⁿ zero (λ _ → X) (λ _ → μ)) {mulH {1Q S} (prodT zero (λ _ → X) (λ _ → g)) F} {F} (λ _ → *-identityˡ _)))
  pow-density {X} g μ (suc n) F = trans
    (prod-cong {X} {Pow X n} (λ _ → refl) (pow-density {X} g μ n) F)
    (prod-reweight {X} {Pow X n} g (prodT n (λ _ → X) (λ _ → g)) μ (prodⁿ n (λ _ → X) (λ _ → μ)) F)

  -- the likelihood
  ExpM-density : ∀ {X} (g : Hom S X WQ) (μ : C.Pre (XW X)) →
    _≈ᴹ_ {ListQ X} (ExpM (reweightPre {X} g μ)) (reweightPre {ListQ X} (prodL g) (ExpM μ))
  ExpM-density {X} g μ F = trans (∫ᴹ-sum {ListQ X} (layer (reweightPre {X} g μ)) F)
    (trans (∑ᶠ-cong term)
      (sym (trans (∫ᴹ-reweight {ListQ X} (prodL g) (ExpM μ) F) (∫ᴹ-sum {ListQ X} (layer μ) (mulH {ListQ X} (prodL g) F)))))
    where
      term : ∀ n → ∫ᴹ {ListQ X} (layer (reweightPre {X} g μ) n) F ≈ ∫ᴹ {ListQ X} (layer μ n) (mulH {ListQ X} (prodL g) F)
      term n = trans (layer-∫ (reweightPre {X} g μ) n F)
        (trans (*-cong refl (trans (pow-density g μ n (_∘H_ S {Pow X n} {ListQ X} {WQ} F (inj n)))
            (trans (∫ᴹ-reweight {Pow X n} (prodT n (λ _ → X) (λ _ → g)) (prodⁿ n (λ _ → X) (λ _ → μ)) (_∘H_ S {Pow X n} {ListQ X} {WQ} F (inj n)))
              (∫ᴹ-cong {Pow X n} (prodⁿ n (λ _ → X) (λ _ → μ))
                {mulH {Pow X n} (prodT n (λ _ → X) (λ _ → g)) (_∘H_ S {Pow X n} {ListQ X} {WQ} F (inj n))}
                {_∘H_ S {Pow X n} {ListQ X} {WQ} (mulH {ListQ X} (prodL g) F) (inj n)} (λ _ → refl)))))
          (sym (layer-∫ μ n (mulH {ListQ X} (prodL g) F))))

  -- push-forward: a map of the points
  powH : ∀ {X Y} → Hom S X Y → ∀ n → Hom S (Pow X n) (Pow Y n)
  powH h zero    = idH S {1Q S}
  powH h (suc n) = h ×H powH h n

  mapL : ∀ {X Y} → Hom S X Y → Hom S (ListQ X) (ListQ Y)
  mapL {X} {Y} h = copairΣ S (λ n → Pow X (lower n)) (λ n → _∘H_ S (inj {Y} (lower n)) (powH h (lower n)))

  pow-map : ∀ {X Y} (h : Hom S X Y) (μ : C.Pre (XW X)) n →
    _≈ᴹ_ {Pow Y n} (prodⁿ n (λ _ → Y) (λ _ → mapM {X} {Y} h μ)) (mapM {Pow X n} {Pow Y n} (powH h n) (prodⁿ n (λ _ → X) (λ _ → μ)))
  pow-map {X} {Y} h μ zero    F = sym (mapM-id {1Q S} (prodⁿ zero (λ _ → X) (λ _ → μ)) F)
  pow-map {X} {Y} h μ (suc n) F = trans (prod-cong {Y} {Pow Y n} (λ _ → refl) (pow-map h μ n) F)
    (sym (map-prod {X} {Pow X n} {Y} {Pow Y n} h (powH h n) μ (prodⁿ n (λ _ → X) (λ _ → μ)) F))

  ExpM-map : ∀ {X Y} (h : Hom S X Y) (μ : C.Pre (XW X)) →
    _≈ᴹ_ {ListQ Y} (ExpM (mapM {X} {Y} h μ)) (mapM {ListQ X} {ListQ Y} (mapL h) (ExpM μ))
  ExpM-map {X} {Y} h μ F = trans (∫ᴹ-sum {ListQ Y} (layer (mapM {X} {Y} h μ)) F)
    (trans (∑ᶠ-cong term)
      (sym (trans (∫ᴹ-map {ListQ X} {ListQ Y} (mapL h) (ExpM μ) F) (∫ᴹ-sum {ListQ X} (layer μ) (_∘H_ S F (mapL h))))))
    where
      term : ∀ n → ∫ᴹ {ListQ Y} (layer (mapM {X} {Y} h μ) n) F ≈ ∫ᴹ {ListQ X} (layer μ n) (_∘H_ S F (mapL h))
      term n = trans (layer-∫ (mapM {X} {Y} h μ) n F)
        (trans (*-cong refl (trans (pow-map h μ n (_∘H_ S {Pow Y n} {ListQ Y} {WQ} F (inj n)))
            (trans (∫ᴹ-map {Pow X n} {Pow Y n} (powH h n) (prodⁿ n (λ _ → X) (λ _ → μ)) (_∘H_ S {Pow Y n} {ListQ Y} {WQ} F (inj n)))
              (∫ᴹ-cong {Pow X n} (prodⁿ n (λ _ → X) (λ _ → μ))
                {_∘H_ S (_∘H_ S {Pow Y n} {ListQ Y} {WQ} F (inj n)) (powH h n)}
                {_∘H_ S {Pow X n} {ListQ X} {WQ} (_∘H_ S F (mapL h)) (inj n)} (λ _ → refl)))))
          (sym (layer-∫ μ n (_∘H_ S F (mapL h)))))

  -- the Poisson process
  mass : ∀ {X} → C.Pre (XW X) → ∣A∣
  mass {X} μ = ∫ᴹ {X} μ (constW {X} 1#)

  PPP : ∀ {X} → C.Pre (XW X) → C.Pre (XW (ListQ X))
  PPP {X} μ = scalePre {ListQ X} (negExp (mass μ)) (ExpM μ)

  prodT-1 : ∀ {X : QBS S} n xs → map (prodT n (λ _ → X) (λ _ → constW {X} 1#)) ⟨$⟩ xs ≈ 1#
  prodT-1 zero    xs = refl
  prodT-1 {X} (suc n) (x , xs) = trans (*-identityˡ _) (prodT-1 {X} n xs)

  -- a probability, when the mass is finite
  PPP-prob : ∀ {X} (μ : C.Pre (XW X)) N → mass μ ⊑ natE N → mass (PPP μ) ≈ 1#
  PPP-prob {X} μ N b = trans (∫ᴹ-scale {ListQ X} (negExp (mass μ)) (ExpM μ) (constW {ListQ X} 1#))
    (trans (*-cong refl
        (trans (∫ᴹ-cong {ListQ X} (ExpM μ) {constW {ListQ X} 1#} {prodL (constW {X} 1#)}
                 (λ (n , xs) → sym (prodT-1 {X} (lower n) xs)))
               (∫-ExpM μ (constW {X} 1#))))
      (negExp-expC-nat (mass μ) N b))

  -- the extended likelihood e^{-ν} ∏ g(xᵢ), with ν = ∫ g dρ the expected number of points
  L : ∀ {X} → Hom S X WQ → C.Pre (XW X) → Hom S (ListQ X) WQ
  L {X} g ρ = mulH {ListQ X} (constW {ListQ X} (negExp (mass (reweightPre {X} g ρ)))) (prodL g)

  PPP-likelihood : ∀ {X} (g : Hom S X WQ) (ρ : C.Pre (XW X)) →
    _≈ᴹ_ {ListQ X} (PPP (reweightPre {X} g ρ)) (reweightPre {ListQ X} (L g ρ) (ExpM ρ))
  PPP-likelihood {X} g ρ F = trans (∫ᴹ-scale {ListQ X} c (ExpM (reweightPre {X} g ρ)) F)
    (trans (*-cong refl (trans (ExpM-density g ρ F) (∫ᴹ-reweight {ListQ X} (prodL g) (ExpM ρ) F)))
      (trans (sym (cmul (ExpM ρ) c (mulH {ListQ X} (prodL g) F)))
        (trans (∫ᴹ-cong {ListQ X} (ExpM ρ)
            {mulH {ListQ X} (constW {ListQ X} c) (mulH {ListQ X} (prodL g) F)} {mulH {ListQ X} (L g ρ) F}
            (λ _ → sym (*-assoc c _ _)))
          (sym (∫ᴹ-reweight {ListQ X} (L g ρ) (ExpM ρ) F)))))
    where c = negExp (mass (reweightPre {X} g ρ))

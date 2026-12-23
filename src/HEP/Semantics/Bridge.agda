{-# OPTIONS --without-K --safe #-}

-- The bridge to the effects of `docs/Categories.md` §2: a plain step is a
-- Kleisli arrow of `P X = V → ℚ × (1 + X)` (`Sim` of `HEP.Category.Effect`),
-- and it is the map that `𝕄` (`HEP.Semantics.Generators`) gives.
--
--   * `where′`, `weigh′`, `arrow′`: the arrows of a cut, a weight and an arrow
--     between schemas; `simStep` composes them along a plain step.
--   * `𝕄-sim`: in every universe, the rows of `𝕄 u k` are the row of `simStep k`,
--     with its weight, if the event passes. A failed event still has a weight in
--     `Sim`, which `𝕂` does not keep.
--
-- What an analysis gives is not defined here. It is `meaning`
-- (`HEP.Semantics.Meaning`); what a counted step records is
-- `HEP.Semantics.Step.meaning-applyᶜ`.
module HEP.Semantics.Bridge where

open import Data.Bool.Base using (true; false; if_then_else_)
open import Data.Empty using (⊥-elim-irr)
open import Data.List.Base using (List; []; [_])
import Data.List.Properties as LP
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 1ℚ; _*_)
import Data.Rational.Properties as ℚP
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (_◅_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong)

open import Categories.Functor.Core using (Functor)

open import HEP.DSL.Types
open import HEP.DSL.Analysis using (Expr)
open import HEP.DSL.Arrow using (_⇒_)
open import HEP.DSL.Step
open import HEP.DSL.Generators
open import HEP.DSL.Variations using (Universe)
open import HEP.Category.Effect using (Effect; Sim; module Steps)
open import HEP.Semantics.Expr using (evalExpr; ⟦_⟧⇒)
open import HEP.Semantics.Weighted
open import HEP.Semantics.Generators

private variable
  Γ Δ : Schema

-- Variations and weights: `V = Universe`, `K = ℚ` under multiplication.
SimE : Effect
SimE = Sim Universe ℚ 1ℚ _*_ ℚP.*-identityˡ ℚP.*-identityʳ ℚP.*-assoc

open Steps SimE public using (P; η; ext; bind)

-- A step is a Kleisli arrow of `P`.
Arrow : Schema → Schema → Set
Arrow Γ Δ = Row Γ → P (Row Δ)

where′ : Expr Γ bool → Arrow Γ Γ
where′ c r u = 1ℚ , (if evalExpr u r c then just r else nothing)

weigh′ : Expr Γ num → Arrow Γ Γ
weigh′ w r u = evalExpr u r w , just r

arrow′ : Γ ⇒ Δ → Arrow Γ Δ
arrow′ f r u = 1ℚ , just (⟦ f ⟧⇒ u r)

-- A plain step, composed in `Sim`.
simStep : (k : Step Γ Δ) .{_ : Plain k} → Arrow Γ Δ
simStep idˢ                    r = η r
simStep (keepᵍ c ◅ k) {p}      r = bind (simStep k {proj₂ p}) (where′ c r)
simStep (weighᵍ _ w ◅ k) {p}   r = bind (simStep k {proj₂ p}) (weigh′ w r)
simStep (arrᵍ f ◅ k) {p}       r = bind (simStep k {proj₂ p}) (arrow′ f r)
simStep (withinᵍ _ ◅ _) {p}    r = ⊥-elim-irr (proj₁ p)
simStep (eachᵍ _ _ ◅ _) {p}    r = ⊥-elim-irr (proj₁ p)
simStep (bindᵍ _ ◅ _) {p}      r = ⊥-elim-irr (proj₁ p)

-- What `𝕂` keeps of a weighted event that may have failed.
kept : {X : Set} → ℚ × Maybe X → Weighted X
kept (w , just x)  = [ ([] , w) , x ]
kept (w , nothing) = []

private
  kept-unit : {X : Set} (m : ℚ × Maybe X) → kept (1ℚ * proj₁ m , proj₂ m) ≡ kept m
  kept-unit (w , just x)  = cong (λ v → [ ([] , v) , x ]) (ℚP.*-identityˡ w)
  kept-unit (w , nothing) = refl

  kept-stamp : {X : Set} (v : ℚ) (m : ℚ × Maybe X)
             → stamp ([] , v) (kept m) ≡ kept (v * proj₁ m , proj₂ m)
  kept-stamp v (w , just x)  = refl
  kept-stamp v (w , nothing) = refl

𝕄-sim : (k : Step Γ Δ) .{z : Plain k} → ∀ u r
      → Functor.₁ (𝕄 u) k r ≡ kept (simStep k {z} r u)
𝕄-sim idˢ u r = refl
𝕄-sim (keepᵍ c ◅ k) {p} u r =
  trans (𝕄-◅ u (keepᵍ c) k r) (either (evalExpr u r c))
  where
    either : ∀ b → extend (Functor.₁ (𝕄 u) k) (if b then [ 𝟏 , r ] else [])
                   ≡ kept (bind (simStep k {proj₂ p}) (λ _ → 1ℚ , (if b then just r else nothing)) u)
    either true  =
      trans (extend-one (Functor.₁ (𝕄 u) k) r)
        (trans (𝕄-sim k {proj₂ p} u r) (sym (kept-unit (simStep k {proj₂ p} r u))))
    either false = refl
𝕄-sim (weighᵍ s w ◅ k) {p} u r =
  trans (𝕄-◅ u (weighᵍ s w) k r)
    (trans (LP.++-identityʳ _)
      (trans (cong (stamp ([] , evalExpr u r w)) (𝕄-sim k {proj₂ p} u r))
             (kept-stamp (evalExpr u r w) (simStep k {proj₂ p} r u))))
𝕄-sim (arrᵍ f ◅ k) {p} u r =
  trans (𝕄-◅ u (arrᵍ f) k r)
    (trans (extend-one (Functor.₁ (𝕄 u) k) (⟦ f ⟧⇒ u r))
      (trans (𝕄-sim k {proj₂ p} u (⟦ f ⟧⇒ u r))
             (sym (kept-unit (simStep k {proj₂ p} (⟦ f ⟧⇒ u r) u)))))
𝕄-sim (withinᵍ _ ◅ _) {p} u r = ⊥-elim-irr (proj₁ p)
𝕄-sim (eachᵍ _ _ ◅ _) {p} u r = ⊥-elim-irr (proj₁ p)
𝕄-sim (bindᵍ _ ◅ _) {p}   u r = ⊥-elim-irr (proj₁ p)

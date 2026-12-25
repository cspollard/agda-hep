{-# OPTIONS --without-K --safe #-}

-- The bridge to the effects of `docs/Language.md`: a plain step is a
-- Kleisli arrow of `P X = V → ℚ × (1 + X)` (`Sim` of `HEP.Category.Effect`),
-- and it is the map that `𝕄` (`HEP.Semantics.Generators`) gives.
--
--   * `where′`, `weigh′`, `arrow′`: the arrows of a cut, a weight and an arrow
--     between schemas; `simStep` composes them along a plain step.
--   * `rows-sim`: at every point, the rows that `k` passes on are the row of
--     `simStep k`, with its weight, if the event passes. A failed event still has
--     a weight in `Sim`, which `HEP.Semantics.Weighted` does not keep.
--
-- What an analysis gives is not defined here. It is `meaning`
-- (`HEP.Semantics.Meaning`); what a step followed by an analysis records is
-- `HEP.Semantics.Step.meaning-⨾`.
module HEP.Semantics.Bridge where

open import Data.Bool.Base using (true; false; if_then_else_)
open import Data.Empty using (⊥-elim-irr)
open import Data.List.Base using (List; []; [_])
import Data.List.Properties as LP
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 1ℚ; _*_)
import Data.Rational.Properties as ℚP
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong)

open import HEP.DSL.Types
open import HEP.DSL.Analysis using (Expr; empty; _∥_)
open import HEP.DSL.Arrow using (_⇒_)
open import HEP.DSL.Step
open import HEP.DSL.Generators
open import HEP.DSL.Point using (Point)
open import HEP.Category.Effect using (Effect; Sim; module Steps)
open import HEP.Semantics.Expr using (evalExpr; ⟦_⟧⇒)
open import HEP.Semantics.Weighted
open import HEP.Semantics.Generators using (gen)
open import HEP.Semantics.Step using (rows)
open import HEP.Category.FreePresheaf using (module Free)

private
  open module Generic {L : Schema → Set} = Free Gens L using (leaf; act)
  variable
    Γ Δ : Schema

-- Variations and weights: `V = Point`, `K = ℚ` under multiplication.
SimE : Effect
SimE = Sim Point ℚ 1ℚ _*_ ℚP.*-identityˡ ℚP.*-identityʳ ℚP.*-assoc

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

-- A plain generator, as such an arrow.
arrowᵍ : {g : Gen Γ Δ} → Plainly g → Arrow Γ Δ
arrowᵍ (isKeep c)    = where′ c
arrowᵍ (isWeigh _ w) = weigh′ w
arrowᵍ (isArr f)     = arrow′ f

-- A plain step, composed in `Sim`.
simStep : (k : Step Γ Δ) .{_ : Plain k} → Arrow Γ Δ
simStep empty           {p} = ⊥-elim-irr p
simStep (_ ∥ _)         {p} = ⊥-elim-irr p
simStep (leaf (inj₁ _)) {p} = ⊥-elim-irr p
simStep pass                r = η r
simStep (act g k)       {p} r = bind (simStep k {proj₂ p}) (arrowᵍ (plainly g (proj₁ p)) r)

-- What the rows keep of a weighted event that may have failed.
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

private
  -- One plain generator before a step whose rows are known.
  sim-before
    : ∀ {Θ} {g : Gen Γ Δ} (v : Plainly g) (k : Step Δ Θ) (h : Arrow Δ Θ) → ∀ u
    → (∀ r → rows u k r ≡ kept (h r u))
    → ∀ r → rows u (act g k) r ≡ kept (bind h (arrowᵍ v r) u)
  sim-before (isKeep c) k h u ih r = either (evalExpr u r c)
    where
      either : ∀ b → extend (rows u k) (if b then [ 𝟏 , r ] else [])
                     ≡ kept (bind h (λ _ → 1ℚ , (if b then just r else nothing)) u)
      either true  =
        trans (extend-one (rows u k) r) (trans (ih r) (sym (kept-unit (h r u))))
      either false = refl
  sim-before (isWeigh s w) k h u ih r =
    trans (LP.++-identityʳ _)
      (trans (cong (stamp ([] , evalExpr u r w)) (ih r))
             (kept-stamp (evalExpr u r w) (h r u)))
  sim-before (isArr f) k h u ih r =
    trans (extend-one (rows u k) (⟦ f ⟧⇒ u r))
      (trans (ih (⟦ f ⟧⇒ u r)) (sym (kept-unit (h (⟦ f ⟧⇒ u r) u))))

rows-sim : (k : Step Γ Δ) .{z : Plain k} → ∀ u r
         → rows u k r ≡ kept (simStep k {z} r u)
rows-sim empty           {p} u r = ⊥-elim-irr p
rows-sim (_ ∥ _)         {p} u r = ⊥-elim-irr p
rows-sim (leaf (inj₁ _)) {p} u r = ⊥-elim-irr p
rows-sim pass                u r = refl
rows-sim (act g k)       {p} u r =
  sim-before (plainly g (proj₁ p)) k (simStep k {proj₂ p}) u (rows-sim k {proj₂ p} u) r

{-# OPTIONS --without-K --safe #-}

-- The generators of steps and the leaves of analyses, over the library's
-- schemas, expressions and arrows, and what the steps mean.
--
--   * `Term`: analyses as the free presheaf (`HEP.Category.FreePresheaf`);
--   * `𝕂`: schemas, and maps from rows to weighted lists of rows. It is the full
--     subcategory, on rows, of the Kleisli category of `HEP.Semantics.Weighted`;
--   * `𝕄 u`: the functor from chains of generators to `𝕂`, in the universe `u`.
--     It is the one the generators determine, by the adjunction between path
--     categories and quivers.
--
-- The categories and the adjunction are agda-categories'.
module HEP.Semantics.Generators where

open import Data.Bool.Base using (if_then_else_)
open import Data.List.Base using ([]; _∷_; [_]; map)
import Data.List.Properties as LP
open import Data.Product.Base using (_,_)
open import Data.Quiver using (Quiver)
open import Data.Quiver.Morphism using (Morphism)
open import Data.Rational.Base using (1ℚ)
open import Data.String.Base using (String)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; isEquivalence)

open import Categories.Adjoint.Instance.PathsOf using (unwindF)
open import Categories.Category.Core using (Category)
open import Categories.Category.Construction.Kleisli using (Kleisli)
open import Categories.Category.Instance.Sets using (Sets)
open import Categories.Category.SubCategory using (FullSubCategory)
open import Categories.Functor using (_∘F_)
open import Categories.Functor.Construction.PathsOf using (⇒toPathF)
open import Categories.Functor.Core using (Functor)
open import Categories.Functor.Instance.UnderlyingQuiver using (Underlying₀)
open import Categories.Monad.Construction.Kleisli using (Kleisli⇒Monad)

open import HEP.Category.FreePresheaf using (module Free)
open import HEP.DSL.Types
open import HEP.DSL.Analysis using (Expr)
open import HEP.DSL.Arrow using (_⇒_)
open import HEP.DSL.Variations using (Universe)
open import HEP.Backend.Eval using (evalExpr)
open import HEP.Semantics.Arrow using (⟦_⟧⇒)
open import HEP.Semantics.Weighted

private variable
  Γ Δ Θ : Schema

data Gen : Schema → Schema → Set where
  keep   : Expr Γ bool → Gen Γ Γ
  weigh  : Expr Γ num → Gen Γ Γ
  arr    : Γ ⇒ Δ → Gen Γ Δ
  within : String → Gen Γ Γ                                      -- a channel
  over   : ∀ {fs} → Ref Γ (objs fs) → Gen Γ (inner fs Γ)          -- one object at a time

-- A leaf records something. Its name is syntax, not the printed expression.
data Leaf (Γ : Schema) : Set where
  hist  : String → Axis → Expr Γ num → Leaf Γ
  tally : String → Expr Γ bool → Leaf Γ

Gens : Quiver 0ℓ 0ℓ 0ℓ
Gens = record { Obj = Schema ; _⇒_ = Gen ; _≈_ = _≡_ ; equiv = isEquivalence }

open Free Gens Leaf public

𝕂 : Category 0ℓ 0ℓ 0ℓ
𝕂 = FullSubCategory (Kleisli (Kleisli⇒Monad (Sets 0ℓ) weighted)) Row

open Category 𝕂 public using () renaming (_⇒_ to _⇒ᵏ_)

-- Composition in the library's form is `extend`.
∘-extend : (l : Δ ⇒ᵏ Θ) (k : Γ ⇒ᵏ Δ) → ∀ r → Category._∘_ 𝕂 l k r ≡ extend l (k r)
∘-extend l k r =
  trans (sym (extend-extend (λ x → [ 𝟏 , l x ]) (λ m → m) (k r)))
        (LP.concatMap-cong (λ (w , x) → cong (stamp w) (extend-one (λ m → m) (l x))) (k r))

gen : Universe → Gen Γ Δ → Γ ⇒ᵏ Δ
gen u (keep c)   r = if evalExpr u r c then [ 𝟏 , r ] else []
gen u (weigh w)  r = [ ([] , evalExpr u r w) , r ]
gen u (arr f)    r = [ 𝟏 , ⟦ f ⟧⇒ u r ]
gen u (within s) r = [ ([ s ] , 1ℚ) , r ]
gen u (over {fs = fs} c) r = map (λ o → 𝟏 , innerRow {fs} o r) (lookupRow r c)

generators : Universe → Morphism Gens (Underlying₀ 𝕂)
generators u = record { F₀ = λ Γ → Γ ; F₁ = gen u ; F-resp-≈ = λ { refl _ → refl } }

𝕄 : Universe → Functor 𝕊 𝕂
𝕄 u = unwindF 0ℓ 0ℓ 0ℓ 𝕂 ∘F ⇒toPathF (generators u)

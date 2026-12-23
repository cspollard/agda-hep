{-# OPTIONS --without-K --safe #-}

-- What the steps of `HEP.DSL.Generators` mean.
--
--   * `𝕂`: schemas, and maps from rows to weighted lists of rows. It is the full
--     subcategory, on rows, of the Kleisli category of `HEP.Semantics.Weighted`;
--   * `𝕄 u`: the functor from chains of generators to `𝕂`, in the universe `u`.
--     It is the one the generators determine (`gen`), by the adjunction between
--     path categories and quivers. `𝕄-ε` and `𝕄-◅` say what it does to a chain.
--
-- A step writes a channel path and a weight beside each row it gives. A scale
-- factor's slot means nothing here.
--
-- The categories and the adjunction are agda-categories'.
module HEP.Semantics.Generators where

open import Data.Bool.Base using (if_then_else_)
open import Data.List.Base using ([]; _∷_; [_]; map; _++_)
import Data.List.Properties as LP
open import Data.Product.Base using (_,_)
open import Data.Quiver.Morphism using (Morphism)
open import Data.Rational.Base using (1ℚ)
open import Level using (0ℓ)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong)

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

open import HEP.DSL.Types
open import HEP.DSL.Generators
open import HEP.DSL.Analysis using (module FreeAnalyses)
open import HEP.DSL.Variations using (Universe)
open import HEP.Semantics.Expr using (evalExpr; evalExprs; ⟦_⟧⇒)
open import HEP.Semantics.Weighted
open FreeAnalyses using (𝕊; _⇒ˢ_)

private variable
  Γ Δ Θ : Schema

𝕂 : Category 0ℓ 0ℓ 0ℓ
𝕂 = FullSubCategory (Kleisli (Kleisli⇒Monad (Sets 0ℓ) weighted)) Row

open Category 𝕂 public using () renaming (_⇒_ to _⇒ᵏ_)

-- Composition in the library's form is `extend`.
∘-extend : (l : Δ ⇒ᵏ Θ) (k : Γ ⇒ᵏ Δ) → ∀ r → Category._∘_ 𝕂 l k r ≡ extend l (k r)
∘-extend l k r =
  trans (sym (extend-extend (λ x → [ 𝟏 , l x ]) (λ m → m) (k r)))
        (LP.concatMap-cong (λ (w , x) → cong (stamp w) (extend-one (λ m → m) (l x))) (k r))

gen : Universe → Gen Γ Δ → Γ ⇒ᵏ Δ
gen u (withinᵍ s)  r = [ ([ s ] , 1ℚ) , r ]
gen u (keepᵍ c)    r = if evalExpr u r c then [ 𝟏 , r ] else []
gen u (weighᵍ _ w) r = [ ([] , evalExpr u r w) , r ]
gen u (arrᵍ f)     r = [ 𝟏 , ⟦ f ⟧⇒ u r ]
gen u (eachᵍ {fs} c es) r =
  map (λ o → 𝟏 , innerRow {fs} o (bindRow (evalExprs u r es) r)) (lookupRow r c)
gen u (bindᵍ es)   r = [ 𝟏 , bindRow (evalExprs u r es) r ]

generators : Universe → Morphism Gens (Underlying₀ 𝕂)
generators u = record { F₀ = λ Γ → Γ ; F₁ = gen u ; F-resp-≈ = λ { refl _ → refl } }

𝕄 : Universe → Functor 𝕊 𝕂
𝕄 u = unwindF 0ℓ 0ℓ 0ℓ 𝕂 ∘F ⇒toPathF (generators u)

𝕄-ε : ∀ u (r : Row Γ) → Functor.₁ (𝕄 u) ε r ≡ [ 𝟏 , r ]
𝕄-ε u r = refl

𝕄-◅ : ∀ u (g : Gen Γ Δ) (k : Δ ⇒ˢ Θ) r
    → Functor.₁ (𝕄 u) (g ◅ k) r ≡ extend (Functor.₁ (𝕄 u) k) (gen u g r)
𝕄-◅ u g k r = ∘-extend (Functor.₁ (𝕄 u) k) (gen u g) r

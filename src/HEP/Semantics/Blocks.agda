{-# OPTIONS --without-K --safe #-}

-- What a declaration (`HEP.DSL.Blocks`) asks of one event: an integrand on one
-- space of values, the disjoint union, over all the integrals declared, of what
-- is kept for them. So the integrals of all names and points are one vector, and
-- one run estimates them together.
module HEP.Semantics.Blocks where

open import Data.Bool.Base using (if_then_else_)
open import Data.Empty using (⊥)
open import Data.Fin.Base using (toℕ)
open import Data.List.Base using (List; []; _∷_; _++_; map; concatMap; length)
open import Data.Nat.Base as ℕ using (ℕ; _≡ᵇ_)
open import Data.Product.Base using (_×_; _,_; map₂)
open import Data.Rational.Base using (ℚ; 0ℚ)
open import Data.String.Base using (String)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Vec.Base using ([]; _∷_; replicate; concat; tabulate) renaming (_++_ to _++ᵛ_)
open import Relation.Binary.PropositionalEquality using (refl)
open import Relation.Nullary.Decidable.Core using (yes; no)

open import HEP.DSL.Types
open import HEP.DSL.Analysis using (Analysis)
open import HEP.DSL.Blocks
open import HEP.DSL.Dependence using (sameHist)
open import HEP.DSL.Output using (Observable; foldᵒ)
open import HEP.DSL.Point using (nominal)
open import HEP.Semantics.Expr using (evalExprs)
open import HEP.Semantics.Integrals using (ℚ^; Integrand)
open import HEP.Semantics.Output
open import HEP.Semantics.Specification using (meaningEvent)
open import HEP.Semantics.Written using (size; cellOf; toVec)

private variable
  F      : Set
  inputs : Fields
  Γ      : Schema

-- The values with fields `zs` that a record keeps under the path `h`: fills and
-- values of written outputs, but not ticks, whose names are of another kind.
keptFor : String → ∀ zs → Record → List (ℚ × ORow zs)
keptFor h zs (ticked _ _ _ _) = []
keptFor h zs (filled p n x v w) with Observable ≟ᶠˢ zs
... | yes refl = if sameHist (joinPath (at p) n) h then (w , v ∷ []) ∷ [] else []
... | no _     = []
keptFor h zs (keptʳ p n {ys} (foldᵒ _) y w) with ys ≟ᶠˢ zs
... | yes refl = if sameHist (joinPath (at p) n) h then (w , y) ∷ [] else []
... | no _     = []

------------------------------------------------------------------------
-- One entry: the integrals of one name at one point
------------------------------------------------------------------------

dim : Integrals inputs → ℕ
dim q = size (cells q) ℕ.* length (parts q)

-- Cell after cell, and in each its components.
integrandOf : ORow inputs → (q : Integrals inputs) → Integrand (ORow (ys q)) (dim q)
integrandOf θ q y = concat (tabulate {n = size (cells q)} λ c →
  if cellOf (cells q) y ≡ᵇ toℕ c
  then toVec (parts q) (evalExprs nominal (bindRow y (asRow θ)) (integrand q))
  else replicate _ 0ℚ)

------------------------------------------------------------------------
-- A block, and all of them
------------------------------------------------------------------------

Values : List (Integrals inputs) → Set
Values []       = ⊥
Values (q ∷ qs) = ORow (ys q) ⊎ Values qs

dims : List (Integrals inputs) → ℕ
dims []       = 0
dims (q ∷ qs) = dim q ℕ.+ dims qs

beside : ∀ {A B : Set} {d e} → Integrand A d → Integrand B e → Integrand (A ⊎ B) (d ℕ.+ e)
beside f g (inj₁ a) = f a ++ᵛ replicate _ 0ℚ
beside f g (inj₂ b) = replicate _ 0ℚ ++ᵛ g b

either : ∀ {A B : Set} → List (ℚ × A) → List (ℚ × B) → List (ℚ × (A ⊎ B))
either as bs = map (map₂ inj₁) as ++ map (map₂ inj₂) bs

integrandsOf : ORow inputs → (qs : List (Integrals inputs)) → Integrand (Values qs) (dims qs)
integrandsOf θ []       ()
integrandsOf θ (q ∷ qs) = beside (integrandOf θ q) (integrandsOf θ qs)

keptIn : Analysis Γ → (qs : List (Integrals inputs)) → Event Γ → List (ℚ × Values qs)
keptIn a []       e = []
keptIn a (q ∷ qs) e =
  either (concatMap (keptFor (name q) (ys q)) (meaningEvent (pt q) a e)) (keptIn a qs e)

ValuesOf : Declaration F inputs → Set
ValuesOf []       = ⊥
ValuesOf (b ∷ bs) = Values (members b) ⊎ ValuesOf bs

dimension : Declaration F inputs → ℕ
dimension []       = 0
dimension (b ∷ bs) = dims (members b) ℕ.+ dimension bs

declared : ORow inputs → (D : Declaration F inputs) → Integrand (ValuesOf D) (dimension D)
declared θ []       ()
declared θ (b ∷ bs) = beside (integrandsOf θ (members b)) (declared θ bs)

-- The measure that an event gives, on that space.
kept : Analysis Γ → (D : Declaration F inputs) → Event Γ → List (ℚ × ValuesOf D)
kept a []       e = []
kept a (b ∷ bs) e = either (keptIn a (members b) e) (kept a bs e)

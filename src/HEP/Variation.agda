{-# OPTIONS --without-K --safe #-}

-- Pointed finite-index variation family: Variation n A = (⊤ ⊎ Fin n) → A.
--
-- This replaces the dynamic StrictMap T.Text representation in haskell-atlas
-- (and the AVL-tree-based predecessor in ../agda-variation) with a statically
-- indexed family, enabling:
--   * O(1) slot indexing and zero runtime hash-map allocation,
--   * an exact Functor instance in agda-categories,
--   * zip-like Applicative and Monad instances (no Align/These merging!),
--   * pullback along dependency maps (`reindex`) for systematic sharing.
--
-- Analyses do not use this module: there a variation is the expression `varied`
-- (`HEP.DSL.Expr`). `HEP.Stats.Model` and its lowerings use it.
module HEP.Variation where

open import Level using (Level)
open import Data.Unit.Base using (⊤; tt)
open import Data.Fin.Base using (Fin)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Vec.Base using (Vec; lookup; tabulate; replicate)
open import Data.Nat.Base using (ℕ)
open import Function.Base using (_∘_; id)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Categories.Category.Instance.Setoids using (Setoids)
open import Categories.Functor.Core using (Functor)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.Structures using (IsEquivalence)
open import Function.Bundles using (Func; _⟨$⟩_)

private
  variable
    ℓ : Level
    m n k : ℕ
    A B C : Set ℓ

-- Index type for a pointed family of variations:
--   inj₁ tt  = nominal
--   inj₂ i   = i-th systematic variation
Var : ℕ → Set
Var n = ⊤ ⊎ Fin n

nominalIx : Var n
nominalIx = inj₁ tt

shiftIx : Fin n → Var n
shiftIx = inj₂

-- A variation family with 1 nominal slot and n systematic variation slots.
Variation : ℕ → Set ℓ → Set ℓ
Variation n A = Var n → A

-- Projections.
nominal : Variation n A → A
nominal v = v nominalIx

shifted : Variation n A → Fin n → A
shifted v i = v (shiftIx i)

shiftedVec : Variation n A → Vec A n
shiftedVec v = tabulate (shifted v)

-- Smart constructor from nominal + vector of systematic shifts.
variation : A → Vec A n → Variation n A
variation x _  (inj₁ tt) = x
variation _ xs (inj₂ i)  = lookup xs i

-- Constant / unvaried value (pure for the Applicative).
pure : A → Variation n A
pure x _ = x

-- Functorial map.
map : (A → B) → Variation n A → Variation n B
map f v i = f (v i)

-- Zip-like Applicative (pointwise over the fixed finite index set).
ap : Variation n (A → B) → Variation n A → Variation n B
ap vf vx i = vf i (vx i)

zipWith : (A → B → C) → Variation n A → Variation n B → Variation n C
zipWith f va vb i = f (va i) (vb i)

-- Monad (Reader monad on the discrete index set Var n).
join : Variation n (Variation n A) → Variation n A
join vv i = vv i i

bind : Variation n A → (A → Variation n B) → Variation n B
bind v f i = f (v i) i

-- Pullback / reindexing along a dependency map `ρ : Var m → Var n`.
-- Used to represent sparse variation dependencies and systematic sharing:
-- a value depending only on a subset `m` of variations pulls back cleanly
-- into the full variation space `n`.
reindex : (Var m → Var n) → Variation n A → Variation m A
reindex ρ v = v ∘ ρ

-- Pointwise equivalence of variations.
_≗ᵥ_ : Variation n A → Variation n A → Set _
v₁ ≗ᵥ v₂ = ∀ i → v₁ i ≡ v₂ i

-- Reindexing laws (contravariant functoriality).
reindex-id : (v : Variation n A) → reindex id v ≗ᵥ v
reindex-id _ _ = refl

reindex-∘
  : (ρ : Var k → Var m) (σ : Var m → Var n) (v : Variation n A)
  → reindex ρ (reindex σ v) ≗ᵥ reindex (σ ∘ ρ) v
reindex-∘ _ _ _ _ = refl

-- Lift a Setoid to a Variation Setoid (pointwise equality over Var n).
VariationSetoid : ∀ {c ℓ} → ℕ → Setoid c ℓ → Setoid c ℓ
VariationSetoid n S = record
  { Carrier       = Variation n (Setoid.Carrier S)
  ; _≈_           = λ v₁ v₂ → ∀ i → Setoid._≈_ S (v₁ i) (v₂ i)
  ; isEquivalence = record
      { refl  = λ _ → Setoid.refl S
      ; sym   = λ eq i → Setoid.sym S (eq i)
      ; trans = λ eq₁ eq₂ i → Setoid.trans S (eq₁ i) (eq₂ i)
      }
  }

-- Variation n as an endofunctor on `Setoids c ℓ` in agda-categories.
-- Using Setoids avoids needing function extensionality while staying
-- completely `--without-K --safe`.
VariationF : ∀ {c ℓ} → ℕ → Functor (Setoids c ℓ) (Setoids c ℓ)
VariationF n = record
  { F₀           = VariationSetoid n
  ; F₁           = λ f → record
      { to   = map (f ⟨$⟩_)
      ; cong = λ eq i → Func.cong f (eq i)
      }
  ; identity     = λ {A} {x} i → Setoid.refl A
  ; homomorphism = λ {X} {Y} {Z} {f} {g} {x} i → Setoid.refl Z
  ; F-resp-≈     = λ eq {x} i → eq
  }

-- Commutation with any container / functor that preserves pointwise application:
-- e.g. with fixed Var n, `Variation n (Vec A m)` transposes cleanly to
-- `Vec (Variation n A) m` with NO Align/These hash-map merging!
transposeVec : Variation n (Vec A m) → Vec (Variation n A) m
transposeVec v = tabulate (λ j i → lookup (v i) j)

sequenceVec : Vec (Variation n A) m → Variation n (Vec A m)
sequenceVec vs i = tabulate (λ j → lookup vs j i)

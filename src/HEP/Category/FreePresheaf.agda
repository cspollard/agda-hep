{-# OPTIONS --without-K --safe #-}

-- For any quiver of generating steps and any leaves: terms built from the
-- leaves, sums and generators are the free presheaf of commutative monoids on
-- the leaves, over the free category on the steps. So a meaning is determined by
-- what it does to leaves, and is natural. Nothing here mentions physics.
--
-- From the libraries: the category of paths on a quiver, functor categories,
-- families of objects (`Exp`) and what a free object is (agda-categories). Ours:
-- the type of terms with its congruence, and that it is free. agda-categories
-- has no free presheaf of algebras over a category.
module HEP.Category.FreePresheaf where

open import Algebra.Bundles using (CommutativeMonoid)
open import Data.Product.Base using (_,_)
open import Data.Quiver using (Quiver)
open import Data.Quiver.Paths using (module Paths)
open import Function.Bundles using (Func)
open import Level using (0ℓ)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_; _◅◅_)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_)

open import Categories.Category.Core using (Category)
open import Categories.Category.Construction.Functors using (Functors)
open import Categories.Category.Construction.PathCategory using (PathCategory)
open import Categories.Category.Instance.Setoids using (Setoids)
open import Categories.FreeObjects.Free using (FreeObject)
open import Categories.Functor.Core using (Functor)
open import Categories.Functor.Power using (Exp)
open import Categories.NaturalTransformation.Core using (NaturalTransformation; ntHelper)

open import HEP.Category.CMon

module Free (Gen : Quiver 0ℓ 0ℓ 0ℓ) (Leaf : Quiver.Obj Gen → Set) where
  open Quiver Gen using (Obj) renaming (_⇒_ to _⇾_; _≈_ to _≈ᵍ_)

  private variable X Y Z : Obj

  -- Steps: chains of generators.
  𝕊 : Category 0ℓ 0ℓ 0ℓ
  𝕊 = PathCategory Gen

  open Category 𝕊 public using () renaming (_⇒_ to _⇒ˢ_)

  Presheaves : Category _ _ _
  Presheaves = Functors (Category.op 𝕊) CMon

  infixr 4 _⊕_
  data Term (X : Obj) : Set where
    none : Term X
    _⊕_  : Term X → Term X → Term X
    leaf : Leaf X → Term X
    act  : X ⇾ Y → Term Y → Term X

  -- Exactly the laws every meaning must have.
  infix 3 _≈ᵗ_
  data _≈ᵗ_ {X : Obj} : Term X → Term X → Set where
    rfl      : ∀ {a} → a ≈ᵗ a
    sy       : ∀ {a b} → a ≈ᵗ b → b ≈ᵗ a
    tr       : ∀ {a b c} → a ≈ᵗ b → b ≈ᵗ c → a ≈ᵗ c
    ⊕-cong   : ∀ {a a′ b b′} → a ≈ᵗ a′ → b ≈ᵗ b′ → a ⊕ b ≈ᵗ a′ ⊕ b′
    act-cong : {g h : X ⇾ Y} {a b : Term Y} → g ≈ᵍ h → a ≈ᵗ b → act g a ≈ᵗ act h b
    ⊕-assoc  : ∀ a b c → (a ⊕ b) ⊕ c ≈ᵗ a ⊕ (b ⊕ c)
    ⊕-comm   : ∀ a b → a ⊕ b ≈ᵗ b ⊕ a
    ⊕-unitˡ  : ∀ a → none ⊕ a ≈ᵗ a
    act-none : (g : X ⇾ Y) → act g none ≈ᵗ none
    act-⊕    : (g : X ⇾ Y) (a b : Term Y) → act g (a ⊕ b) ≈ᵗ act g a ⊕ act g b

  termMonoid : Obj → CommutativeMonoid 0ℓ 0ℓ
  termMonoid X = record
    { Carrier = Term X ; _≈_ = _≈ᵗ_ ; _∙_ = _⊕_ ; ε = none
    ; isCommutativeMonoid = record
      { isMonoid = record
        { isSemigroup = record
          { isMagma = record { isEquivalence = record { refl = rfl ; sym = sy ; trans = tr }
                             ; ∙-cong = ⊕-cong }
          ; assoc = ⊕-assoc }
        ; identity = ⊕-unitˡ , λ a → tr (⊕-comm a none) (⊕-unitˡ a) }
      ; comm = ⊕-comm } }

  -- A chain of generators on a term.
  actˢ : X ⇒ˢ Y → Term Y → Term X
  actˢ ε       a = a
  actˢ (g ◅ k) a = act g (actˢ k a)

  -- Composite chains act one after the other, on the nose.
  actˢ-◅◅ : (k : X ⇒ˢ Y) (l : Y ⇒ˢ Z) (a : Term Z) → actˢ (k ◅◅ l) a ≡ actˢ k (actˢ l a)
  actˢ-◅◅ ε       l a = ≡.refl
  actˢ-◅◅ (g ◅ k) l a = ≡.cong (act g) (actˢ-◅◅ k l a)

  private
    same : {g : X ⇾ Y} → g ≈ᵍ g
    same = Quiver.Equiv.refl Gen

    actˢ-cong : {k l : X ⇒ˢ Y} → Category._≈_ 𝕊 k l → {a b : Term Y} → a ≈ᵗ b → actˢ k a ≈ᵗ actˢ l b
    actˢ-cong Paths.ε        p = p
    actˢ-cong (q Paths.◅ qs) p = act-cong q (actˢ-cong qs p)

    actˢ-refl : (k : X ⇒ˢ Y) {a b : Term Y} → a ≈ᵗ b → actˢ k a ≈ᵗ actˢ k b
    actˢ-refl k = actˢ-cong {k = k} {l = k} (Category.Equiv.refl 𝕊 {x = k})

    actˢ-none : (k : X ⇒ˢ Y) → actˢ k none ≈ᵗ none
    actˢ-none ε       = rfl
    actˢ-none (g ◅ k) = tr (act-cong (same {g = g}) (actˢ-none k)) (act-none g)

    actˢ-⊕ : (k : X ⇒ˢ Y) (a b : Term Y) → actˢ k (a ⊕ b) ≈ᵗ actˢ k a ⊕ actˢ k b
    actˢ-⊕ ε       a b = rfl
    actˢ-⊕ (g ◅ k) a b = tr (act-cong (same {g = g}) (actˢ-⊕ k a b)) (act-⊕ g _ _)

  -- Terms are a presheaf of commutative monoids on steps.
  Terms : Category.Obj Presheaves
  Terms = record
    { F₀ = termMonoid
    ; F₁ = λ {X} {Y} k → hom {termMonoid X} {termMonoid Y} (actˢ k) (actˢ-refl k) (actˢ-none k) (actˢ-⊕ k)
    ; identity = λ _ → rfl
    ; homomorphism = λ {X} {_} {_} {k} {l} a → CM.reflexive (termMonoid _) (actˢ-◅◅ l k a)
    ; F-resp-≈ = λ p _ → actˢ-cong p rfl }

  -- Forget the sums and the steps: a family of setoids.
  Underlying : Functor Presheaves (Exp (Setoids 0ℓ 0ℓ) Obj)
  Underlying = record
    { F₀ = λ P X → Functor.F₀ Forget (Functor.F₀ P X)
    ; F₁ = λ {P} {Q} θ X → Functor.F₁ Forget {Functor.F₀ P X} {Functor.F₀ Q X} (NaturalTransformation.η θ X)
    ; identity = λ {P} X → CM.refl (Functor.F₀ P X)
    ; homomorphism = λ {_} {_} {R} X → CM.refl (Functor.F₀ R X)
    ; F-resp-≈ = λ p X {x} → p {X} x }

  -- The meaning of terms in a presheaf, given what the leaves mean in it.
  module Extend (P : Category.Obj Presheaves)
                (on : ∀ {X} → Leaf X → CM.Carrier (Functor.F₀ P X)) where
    private
      module P = Functor P
      module M X = CommutativeMonoid (P.F₀ X)
      open M using () renaming (_≈_ to [_]_≈_)

    one : X ⇾ Y → X ⇒ˢ Y
    one g = g ◅ ε

    interpret : Term X → CM.Carrier (P.F₀ X)
    interpret {X} none    = M.ε X
    interpret {X} (a ⊕ b) = M._∙_ X (interpret a) (interpret b)
    interpret (leaf l)    = on l
    interpret (act g a)   = ⟦ P.F₁ (one g) ⟧ʰ (interpret a)

    interpret-cong : {a b : Term X} → a ≈ᵗ b → [ X ] interpret a ≈ interpret b
    interpret-cong {X} rfl          = M.refl X
    interpret-cong {X} (sy p)       = M.sym X (interpret-cong p)
    interpret-cong {X} (tr p q)     = M.trans X (interpret-cong p) (interpret-cong q)
    interpret-cong {X} (⊕-cong p q) = M.∙-cong X (interpret-cong p) (interpret-cong q)
    interpret-cong {X} (act-cong {g = g} e p) =
      M.trans X (⟦⟧-cong (P.F₁ (one g)) (interpret-cong p)) (P.F-resp-≈ (e Paths.◅ Paths.ε) _)
    interpret-cong {X} (⊕-assoc a b c) = M.assoc X _ _ _
    interpret-cong {X} (⊕-comm a b)    = M.comm X _ _
    interpret-cong {X} (⊕-unitˡ a)     = M.identityˡ X _
    interpret-cong     (act-none g)    = ε-homo (P.F₁ (one g))
    interpret-cong     (act-⊕ g a b)   = homo (P.F₁ (one g)) _ _

    -- Naturality: the transport theorem, for every step and every output.
    natural : (k : X ⇒ˢ Y) (a : Term Y) → [ X ] interpret (actˢ k a) ≈ ⟦ P.F₁ k ⟧ʰ (interpret a)
    natural {X} ε       a = M.sym X (P.identity (interpret a))
    natural {X} (g ◅ k) a =
      M.trans X (⟦⟧-cong (P.F₁ (one g)) (natural k a))
                (M.sym X (P.homomorphism {f = k} {g = one g} (interpret a)))

    interpretation : NaturalTransformation Terms P
    interpretation = ntHelper record
      { η = λ X → hom {termMonoid X} {P.F₀ X} interpret interpret-cong (M.refl X) (λ _ _ → M.refl X)
      ; commute = natural }

    unique : (θ : NaturalTransformation Terms P)
           → (∀ {X} (l : Leaf X) → [ X ] ⟦ NaturalTransformation.η θ X ⟧ʰ (leaf l) ≈ on l)
           → ∀ {X} (a : Term X) → [ X ] ⟦ NaturalTransformation.η θ X ⟧ʰ a ≈ interpret a
    unique θ q {X} none      = ε-homo (NaturalTransformation.η θ X)
    unique θ q {X} (a ⊕ b)   = M.trans X (homo (NaturalTransformation.η θ X) a b)
                                         (M.∙-cong X (unique θ q a) (unique θ q b))
    unique θ q     (leaf l)  = q l
    unique θ q {X} (act g a) = M.trans X (NaturalTransformation.commute θ (one g) a)
                                         (⟦⟧-cong (P.F₁ (one g)) (unique θ q a))

  -- Terms are the free presheaf on the leaves.
  free : FreeObject Underlying (λ X → ≡.setoid (Leaf X))
  free = record
    { FX = Terms
    ; η = λ X → record { to = leaf ; cong = λ { ≡.refl → rfl } }
    ; _* = λ {P} f → Extend.interpretation P (λ {X} → Func.to (f X))
    ; *-lift = λ {P} f X → CM.refl (Functor.F₀ P X)
    ; *-uniq = λ {P} f θ q a → Extend.unique P (λ {X} → Func.to (f X)) θ (λ {X} l → q X {l}) a }

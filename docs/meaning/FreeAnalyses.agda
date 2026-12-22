{-# OPTIONS --without-K --safe #-}

-- For any objects, generating steps and leaves: analyses are the free
-- presheaf of commutative monoids on the leaves, over the free category on
-- the steps. So a meaning is determined by what it does to leaves, and is
-- natural. Nothing here mentions physics.
module FreeAnalyses where

open import Algebra.Bundles using (CommutativeMonoid)
open import Data.Product.Base using (_,_)
open import Level using (0ℓ; suc)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; ε; _◅_; _◅◅_)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive.Properties using (◅◅-assoc)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_)

open import Categories.Category.Core using (Category)
open import Categories.Category.Helper using (categoryHelper)
open import Categories.Functor.Core using (Functor)
open import Categories.NaturalTransformation.Core using (NaturalTransformation; ntHelper)

module CM = CommutativeMonoid

record Hom (A B : CommutativeMonoid 0ℓ 0ℓ) : Set where
  private module A = CommutativeMonoid A
          module B = CommutativeMonoid B
  field
    fun    : A.Carrier → B.Carrier
    resp   : ∀ {x y} → x A.≈ y → fun x B.≈ fun y
    ε-homo : fun A.ε B.≈ B.ε
    ∙-homo : ∀ x y → fun (x A.∙ y) B.≈ fun x B.∙ fun y
open Hom public

CMon : Category (suc 0ℓ) 0ℓ 0ℓ
CMon = categoryHelper record
  { Obj = CommutativeMonoid 0ℓ 0ℓ ; _⇒_ = Hom
  ; _≈_ = λ {A} {B} f g → ∀ x → CM._≈_ B (fun f x) (fun g x)
  ; id = λ {A} → record { fun = λ x → x ; resp = λ p → p
                        ; ε-homo = CM.refl A ; ∙-homo = λ _ _ → CM.refl A }
  ; _∘_ = λ {A} {B} {C} g f → record
      { fun = λ x → fun g (fun f x) ; resp = λ p → resp g (resp f p)
      ; ε-homo = CM.trans C (resp g (ε-homo f)) (ε-homo g)
      ; ∙-homo = λ x y → CM.trans C (resp g (∙-homo f x y)) (∙-homo g _ _) }
  ; assoc = λ {_} {_} {_} {D} _ → CM.refl D
  ; identityˡ = λ {_} {B} _ → CM.refl B
  ; identityʳ = λ {_} {B} _ → CM.refl B
  ; equiv = λ {_} {B} → record { refl = λ _ → CM.refl B ; sym = λ p x → CM.sym B (p x)
                               ; trans = λ p q x → CM.trans B (p x) (q x) }
  ; ∘-resp-≈ = λ {_} {_} {C} {f} {h} {g} {i} p q x → CM.trans C (resp f (q x)) (p (fun i x))
  }

module Free {Obj : Set} (Gen : Obj → Obj → Set) (Leaf : Obj → Set) where

  private variable X Y Z : Obj

  -- Steps: chains of generators.
  𝕊 : Category 0ℓ 0ℓ 0ℓ
  𝕊 = categoryHelper record
    { Obj = Obj ; _⇒_ = Star Gen ; _≈_ = _≡_ ; id = ε ; _∘_ = λ l k → k ◅◅ l
    ; assoc = λ {_} {_} {_} {_} {f} {g} {h} → ≡.sym (◅◅-assoc f g h)
    ; identityˡ = λ {_} {_} {f} → unit f ; identityʳ = ≡.refl
    ; equiv = ≡.isEquivalence ; ∘-resp-≈ = ≡.cong₂ (λ l k → k ◅◅ l) }
    where
      unit : (f : Star Gen X Y) → f ◅◅ ε ≡ f
      unit ε       = ≡.refl
      unit (g ◅ f) = ≡.cong (g ◅_) (unit f)

  infixr 4 _∥_
  data Analysis (X : Obj) : Set where
    ∅    : Analysis X
    _∥_  : Analysis X → Analysis X → Analysis X
    leaf : Leaf X → Analysis X
    act  : Gen X Y → Analysis Y → Analysis X

  -- Exactly the laws every meaning must have.
  infix 3 _≋_
  data _≋_ {X : Obj} : Analysis X → Analysis X → Set where
    rfl   : ∀ {a} → a ≋ a
    sy    : ∀ {a b} → a ≋ b → b ≋ a
    tr    : ∀ {a b c} → a ≋ b → b ≋ c → a ≋ c
    par   : ∀ {a a′ b b′} → a ≋ a′ → b ≋ b′ → a ∥ b ≋ a′ ∥ b′
    under : (g : Gen X Y) {a b : Analysis Y} → a ≋ b → act g a ≋ act g b
    assoc : ∀ a b c → (a ∥ b) ∥ c ≋ a ∥ (b ∥ c)
    comm  : ∀ a b → a ∥ b ≋ b ∥ a
    unitˡ : ∀ a → ∅ ∥ a ≋ a
    act-∅ : (g : Gen X Y) → act g ∅ ≋ ∅
    act-∥ : (g : Gen X Y) (a b : Analysis Y) → act g (a ∥ b) ≋ act g a ∥ act g b

  analyses : Obj → CommutativeMonoid 0ℓ 0ℓ
  analyses X = record
    { Carrier = Analysis X ; _≈_ = _≋_ ; _∙_ = _∥_ ; ε = ∅
    ; isCommutativeMonoid = record
      { isMonoid = record
        { isSemigroup = record
          { isMagma = record { isEquivalence = record { refl = rfl ; sym = sy ; trans = tr }
                             ; ∙-cong = par }
          ; assoc = assoc }
        ; identity = unitˡ , λ a → tr (comm a ∅) (unitˡ a) }
      ; comm = comm } }

  via : Star Gen X Y → Analysis Y → Analysis X
  via ε       a = a
  via (g ◅ k) a = act g (via k a)

  private
    via-cong : (k : Star Gen X Y) {a b : Analysis Y} → a ≋ b → via k a ≋ via k b
    via-cong ε       p = p
    via-cong (g ◅ k) p = under g (via-cong k p)

    via-∅ : (k : Star Gen X Y) → via k ∅ ≋ ∅
    via-∅ ε       = rfl
    via-∅ (g ◅ k) = tr (under g (via-∅ k)) (act-∅ g)

    via-∥ : (k : Star Gen X Y) (a b : Analysis Y) → via k (a ∥ b) ≋ via k a ∥ via k b
    via-∥ ε       a b = rfl
    via-∥ (g ◅ k) a b = tr (under g (via-∥ k a b)) (act-∥ g _ _)

    via-⨾ : (k : Star Gen X Y) (l : Star Gen Y Z) (a : Analysis Z)
          → via (k ◅◅ l) a ≋ via k (via l a)
    via-⨾ ε       l a = rfl
    via-⨾ (g ◅ k) l a = under g (via-⨾ k l a)

  -- Analyses are a presheaf of commutative monoids on steps.
  𝔸 : Functor (Category.op 𝕊) CMon
  𝔸 = record
    { F₀ = analyses
    ; F₁ = λ k → record { fun = via k ; resp = via-cong k ; ε-homo = via-∅ k ; ∙-homo = via-∥ k }
    ; identity = λ _ → rfl
    ; homomorphism = λ {_} {_} {_} {k} {l} a → via-⨾ l k a
    ; F-resp-≈ = λ { ≡.refl _ → rfl } }

  -- The free one on the leaves: a meaning in any presheaf is what it does to
  -- leaves, extended in the only possible way.
  module Extend (P : Functor (Category.op 𝕊) CMon)
                (ℓ : ∀ {X} → Leaf X → CM.Carrier (Functor.F₀ P X)) where
    private
      module P = Functor P
      module M X = CommutativeMonoid (P.F₀ X)
      open M using () renaming (_≈_ to [_]_≈_)

    one : Gen X Y → Star Gen X Y
    one g = g ◅ ε

    ⟦_⟧ : Analysis X → CM.Carrier (P.F₀ X)
    ⟦_⟧ {X} ∅ = M.ε X
    ⟦_⟧ {X} (a ∥ b) = M._∙_ X ⟦ a ⟧ ⟦ b ⟧
    ⟦ leaf l ⟧  = ℓ l
    ⟦ act g a ⟧ = fun (P.F₁ (one g)) ⟦ a ⟧

    ⟦⟧-cong : {a b : Analysis X} → a ≋ b → [ X ] ⟦ a ⟧ ≈ ⟦ b ⟧
    ⟦⟧-cong {X} rfl           = M.refl X
    ⟦⟧-cong {X} (sy p)        = M.sym X (⟦⟧-cong p)
    ⟦⟧-cong {X} (tr p q)      = M.trans X (⟦⟧-cong p) (⟦⟧-cong q)
    ⟦⟧-cong {X} (par p q)     = M.∙-cong X (⟦⟧-cong p) (⟦⟧-cong q)
    ⟦⟧-cong     (under g p)   = resp (P.F₁ (one g)) (⟦⟧-cong p)
    ⟦⟧-cong {X} (assoc a b c) = M.assoc X _ _ _
    ⟦⟧-cong {X} (comm a b)    = M.comm X _ _
    ⟦⟧-cong {X} (unitˡ a)     = M.identityˡ X _
    ⟦⟧-cong     (act-∅ g)     = ε-homo (P.F₁ (one g))
    ⟦⟧-cong     (act-∥ g a b) = ∙-homo (P.F₁ (one g)) _ _

    -- Naturality: the transport theorem, for every step and every output.
    natural : (k : Star Gen X Y) (a : Analysis Y) → [ X ] ⟦ via k a ⟧ ≈ fun (P.F₁ k) ⟦ a ⟧
    natural {X} ε       a = M.sym X (P.identity ⟦ a ⟧)
    natural {X} (g ◅ k) a =
      M.trans X (resp (P.F₁ (one g)) (natural k a))
                (M.sym X (P.homomorphism {f = k} {g = one g} ⟦ a ⟧))

    meaning : NaturalTransformation 𝔸 P
    meaning = ntHelper record
      { η = λ X → record { fun = ⟦_⟧ ; resp = ⟦⟧-cong ; ε-homo = M.refl X ; ∙-homo = λ _ _ → M.refl X }
      ; commute = natural }

    -- The only one.
    unique : (θ : NaturalTransformation 𝔸 P)
           → (∀ {X} (l : Leaf X) → [ X ] fun (NaturalTransformation.η θ X) (leaf l) ≈ ℓ l)
           → ∀ {X} (a : Analysis X) → [ X ] fun (NaturalTransformation.η θ X) a ≈ ⟦ a ⟧
    unique θ on {X} ∅        = ε-homo (NaturalTransformation.η θ X)
    unique θ on {X} (a ∥ b)  = M.trans X (∙-homo (NaturalTransformation.η θ X) a b)
                                         (M.∙-cong X (unique θ on a) (unique θ on b))
    unique θ on     (leaf l) = on l
    unique θ on {X} (act g a) = M.trans X (NaturalTransformation.commute θ (one g) a)
                                          (resp (P.F₁ (one g)) (unique θ on a))

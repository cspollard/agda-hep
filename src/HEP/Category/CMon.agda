{-# OPTIONS --without-K --safe #-}

-- The category of commutative monoids.
--
-- Objects and arrows are the standard library's `CommutativeMonoid` and
-- `MonoidHomomorphism`, with its identity and composite. The category itself is
-- ours: neither the standard library nor agda-categories has it
-- (`Categories.Category.CMonoidEnriched` is categories enriched in commutative
-- monoids, and there is no category of them).
module HEP.Category.CMon where

open import Algebra.Bundles using (CommutativeMonoid)
open import Algebra.Morphism.Bundles using (MonoidHomomorphism)
import Algebra.Morphism.Construct.Composition as Compose
import Algebra.Morphism.Construct.Identity as Identity
open import Function.Bundles using (Func)
open import Level using (0ℓ; suc)

open import Categories.Category.Core using (Category)
open import Categories.Category.Helper using (categoryHelper)
open import Categories.Category.Instance.Setoids using (Setoids)
open import Categories.Functor.Core using (Functor)

module CM = CommutativeMonoid
open MonoidHomomorphism public using (ε-homo; homo; ⟦⟧-cong) renaming (⟦_⟧ to ⟦_⟧ʰ)

CMon : Category (suc 0ℓ) 0ℓ 0ℓ
CMon = categoryHelper record
  { Obj = CommutativeMonoid 0ℓ 0ℓ
  ; _⇒_ = λ A B → MonoidHomomorphism (CM.rawMonoid A) (CM.rawMonoid B)
  ; _≈_ = λ {_} {B} f g → ∀ x → CM._≈_ B (⟦ f ⟧ʰ x) (⟦ g ⟧ʰ x)
  ; id = λ {A} → record { isMonoidHomomorphism = Identity.isMonoidHomomorphism _ (CM.refl A) }
  ; _∘_ = λ {_} {_} {C} g f → record
      { isMonoidHomomorphism = Compose.isMonoidHomomorphism (CM.trans C)
          (MonoidHomomorphism.isMonoidHomomorphism f) (MonoidHomomorphism.isMonoidHomomorphism g) }
  ; assoc = λ {_} {_} {_} {D} _ → CM.refl D
  ; identityˡ = λ {_} {B} _ → CM.refl B
  ; identityʳ = λ {_} {B} _ → CM.refl B
  ; equiv = λ {_} {B} → record { refl = λ _ → CM.refl B ; sym = λ p x → CM.sym B (p x)
                               ; trans = λ p q x → CM.trans B (p x) (q x) }
  ; ∘-resp-≈ = λ {_} {_} {C} {f} {_} {_} {i} p q x → CM.trans C (⟦⟧-cong f (q x)) (p (⟦ i ⟧ʰ x))
  }

-- A homomorphism from its four parts. The monoids usually have to be given.
hom : {A B : CommutativeMonoid 0ℓ 0ℓ} (f : CM.Carrier A → CM.Carrier B)
    → (∀ {x y} → CM._≈_ A x y → CM._≈_ B (f x) (f y))
    → CM._≈_ B (f (CM.ε A)) (CM.ε B)
    → (∀ x y → CM._≈_ B (f (CM._∙_ A x y)) (CM._∙_ B (f x) (f y)))
    → Category._⇒_ CMon A B
hom f cong f-ε f-∙ = record { ⟦_⟧ = f ; isMonoidHomomorphism = record
  { isMagmaHomomorphism = record { isRelHomomorphism = record { cong = cong } ; homo = f-∙ }
  ; ε-homo = f-ε } }

Forget : Functor CMon (Setoids 0ℓ 0ℓ)
Forget = record
  { F₀ = CM.setoid ; F₁ = λ f → record { to = ⟦ f ⟧ʰ ; cong = ⟦⟧-cong f }
  ; identity = λ {A} → CM.refl A ; homomorphism = λ {_} {_} {C} → CM.refl C
  ; F-resp-≈ = λ p {x} → p x }

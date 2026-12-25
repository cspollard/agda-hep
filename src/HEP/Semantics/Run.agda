{-# OPTIONS --without-K --safe #-}

-- WHAT AN OUTPUT IS, and what a run gives (`docs/Language.md`).
--
-- An analysis turns an event into a finite bag of weighted values,
-- `m e ∈ Bag(ℚ × Y)`. An *output* is a commutative monoid `N` and a function
-- `φ : Bag(ℚ × Y) → N`. A *run* is the monoid homomorphism `Bag(Event) → N`
-- with `e ↦ φ (m e)`. So an output is an integrand, and a run is the Monte Carlo
-- estimate of its integral (`HEP.Stats.Estimate.unbiased-run`).
--
-- A run is a homomorphism over events. `φ` need not be one within an event: a
-- bin squares an event's total.
--
-- Nothing here depends on the DSL: its syntax writes some of these `φ`
-- (`HEP.DSL.Output`, `HEP.Semantics.Written`).
--
-- A bag is a list up to `_↭_`. Proved here, for every output: a run is a
-- homomorphism over chunks of a sample; it depends on neither the order of the
-- events nor that of an event's values; it is the only homomorphism that extends
-- `e ↦ φ (m e)`; a homomorphism `N → N′` may be applied before or after it; and
-- keeping everything is an output that every other one factors through.
module HEP.Semantics.Run where

open import Algebra.Bundles using (CommutativeMonoid)
open import Data.List.Base using (List; []; _∷_; [_]; _++_; map; foldr)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; refl; ↭⇒↭ₛ′)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties
  using (map⁺; ++-commutativeMonoid)
import Data.List.Relation.Binary.Permutation.Setoid as SetoidPerm
import Data.List.Relation.Binary.Permutation.Setoid.Properties as SetoidPermP
open import Data.Product.Base using (_×_)
open import Data.Rational.Base using (ℚ)
open import Level using (0ℓ)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.PropositionalEquality using (_≡_)
import Relation.Binary.PropositionalEquality as ≡

open import Categories.Category.Core using (Category)

open import HEP.Category.CMon

private
  variable
    Y E : Set

  _⇒ᵐ_ : CommutativeMonoid 0ℓ 0ℓ → CommutativeMonoid 0ℓ 0ℓ → Set
  _⇒ᵐ_ = Category._⇒_ CMon

-- Bags of `A`.
Bags : (A : Set) → CommutativeMonoid 0ℓ 0ℓ
Bags A = ++-commutativeMonoid {A = A}

record Output (Y : Set) : Set₁ where
  field
    values : CommutativeMonoid 0ℓ 0ℓ                 -- `N`

  open CommutativeMonoid values using (Carrier; _≈_)

  field
    of   : List (ℚ × Y) → Carrier                    -- `φ`
    of-↭ : ∀ {xs ys} → xs ↭ ys → of xs ≈ of ys       -- it is a function of bags

open Output public

-- An output that gives nothing for an event that keeps nothing. A run may then
-- leave such events out, as kernels do (`run-skip`). `φ` need not be so:
-- keeping everything records that there was an event.
Skips : Output Y → Set
Skips O = CommutativeMonoid._≈_ (values O) (of O []) (CommutativeMonoid.ε (values O))

-- Adding up bags of elements of a commutative monoid does not depend on order.
foldr-↭ : (N : CommutativeMonoid 0ℓ 0ℓ) (open CommutativeMonoid N)
        → ∀ {xs ys} → xs ↭ ys → foldr _∙_ ε xs ≈ foldr _∙_ ε ys
foldr-↭ N p =
  SetoidPermP.foldr-commMonoid (CommutativeMonoid.setoid N)
    (CommutativeMonoid.isCommutativeMonoid N)
    (↭⇒↭ₛ′ (CommutativeMonoid.isEquivalence N) p)

------------------------------------------------------------------------
-- A run
------------------------------------------------------------------------

module _ (O : Output Y) where
  private module N = CommutativeMonoid (values O)
  open N using (_∙_; _≈_; ε)

  module _ (m : E → List (ℚ × Y)) where

    run : List E → N.Carrier
    run = foldr (λ e s → of O (m e) ∙ s) ε

    private
      run-map : ∀ es → run es ≡ foldr _∙_ ε (map (λ e → of O (m e)) es)
      run-map []       = ≡.refl
      run-map (e ∷ es) = ≡.cong (of O (m e) ∙_) (run-map es)

    -- Chunks of a sample.
    run-++ : ∀ xs ys → run (xs ++ ys) ≈ run xs ∙ run ys
    run-++ []       ys = N.sym (N.identityˡ _)
    run-++ (x ∷ xs) ys = N.trans (N.∙-congˡ (run-++ xs ys)) (N.sym (N.assoc _ _ _))

    -- The order of the events.
    run-↭ : ∀ {xs ys} → xs ↭ ys → run xs ≈ run ys
    run-↭ {xs} {ys} p =
      ≡.subst₂ _≈_ (≡.sym (run-map xs)) (≡.sym (run-map ys))
        (foldr-↭ (values O) (map⁺ (λ e → of O (m e)) p))

    -- A run is a homomorphism out of bags of events.
    runᵐ : Bags E ⇒ᵐ values O
    runᵐ = hom {Bags E} {values O} run run-↭ N.refl run-++

    -- It is the only one that extends `e ↦ φ (m e)`.
    run-unique : (h : Bags E ⇒ᵐ values O) → (∀ e → ⟦ h ⟧ʰ [ e ] ≈ of O (m e))
               → ∀ es → ⟦ h ⟧ʰ es ≈ run es
    run-unique h one []       = ε-homo h
    run-unique h one (e ∷ es) =
      N.trans (homo h [ e ] es) (N.∙-cong (one e) (run-unique h one es))

    run-skip : Skips O → ∀ e es → m e ≡ [] → run (e ∷ es) ≈ run es
    run-skip skips e es none =
      N.trans (N.∙-congʳ (N.trans (N.reflexive (≡.cong (of O) none)) skips)) (N.identityˡ _)

  -- The order of what one event keeps.
  run-cong : {m m′ : E → List (ℚ × Y)} → (∀ e → m e ↭ m′ e) → ∀ es → run m es ≈ run m′ es
  run-cong p []       = N.refl
  run-cong p (e ∷ es) = N.∙-cong (of-↭ O (p e)) (run-cong p es)

------------------------------------------------------------------------
-- A homomorphism after an output
------------------------------------------------------------------------

after : (O : Output Y) (N′ : CommutativeMonoid 0ℓ 0ℓ) → values O ⇒ᵐ N′ → Output Y
after O N′ g = record
  { values = N′ ; of = λ b → ⟦ g ⟧ʰ (of O b) ; of-↭ = λ p → ⟦⟧-cong g (of-↭ O p) }

run-after : (O : Output Y) (N′ : CommutativeMonoid 0ℓ 0ℓ) (g : values O ⇒ᵐ N′)
          → (m : E → List (ℚ × Y)) → ∀ es
          → CommutativeMonoid._≈_ N′ (⟦ g ⟧ʰ (run O m es)) (run (after O N′ g) m es)
run-after O N′ g m []       = ε-homo g
run-after O N′ g m (e ∷ es) =
  N′.trans (homo g _ _) (N′.∙-congˡ (run-after O N′ g m es))
  where module N′ = CommutativeMonoid N′

------------------------------------------------------------------------
-- Keeping everything
------------------------------------------------------------------------

private
  -- Bags of values, up to order.
  bagSetoid : Set → Setoid 0ℓ 0ℓ
  bagSetoid Y = record
    { Carrier = List (ℚ × Y) ; _≈_ = _↭_
    ; isEquivalence = record { refl = refl ; sym = ↭-sym ; trans = trans } }
    where open import Data.List.Relation.Binary.Permutation.Propositional
                 using (↭-sym; trans)

-- `N = Bag(Bag(ℚ × Y))`, and `φ` takes a bag to the bag that holds only it.
keepAll : (Y : Set) → Output Y
keepAll Y = record
  { values = SetoidPermP.++-commutativeMonoid (bagSetoid Y)
  ; of     = [_]
  ; of-↭   = λ p → SetoidPerm.prep p (SetoidPerm.↭-refl (bagSetoid Y))
  }

module _ (O : Output Y) where
  private module N = CommutativeMonoid (values O)
  open N using (_∙_; _≈_; ε)

  private
    all = values (keepAll Y)

    readAll : List (List (ℚ × Y)) → N.Carrier
    readAll bags = foldr _∙_ ε (map (of O) bags)

    readAll-++ : ∀ xs ys → readAll (xs ++ ys) ≈ readAll xs ∙ readAll ys
    readAll-++ []       ys = N.sym (N.identityˡ _)
    readAll-++ (x ∷ xs) ys = N.trans (N.∙-congˡ (readAll-++ xs ys)) (N.sym (N.assoc _ _ _))

    readAll-↭ : ∀ {xs ys} → CommutativeMonoid._≈_ all xs ys → readAll xs ≈ readAll ys
    readAll-↭ p =
      SetoidPermP.foldr-commMonoid N.setoid N.isCommutativeMonoid
        (SetoidPermP.map⁺ (bagSetoid Y) N.setoid (of-↭ O) p)

  -- Every output is this homomorphism after keeping everything, ...
  reading : all ⇒ᵐ values O
  reading = hom {all} {values O} readAll readAll-↭ N.refl readAll-++

  factors : (m : E → List (ℚ × Y)) → ∀ es
          → ⟦ reading ⟧ʰ (run (keepAll Y) m es) ≈ run O m es
  factors m []       = N.refl
  factors m (e ∷ es) = N.∙-congˡ (factors m es)

  -- ... and no other homomorphism takes each event's bag to `φ` of it.
  reading-unique : (g : all ⇒ᵐ values O) → (∀ b → ⟦ g ⟧ʰ [ b ] ≈ of O b)
                 → ∀ bags → ⟦ g ⟧ʰ bags ≈ ⟦ reading ⟧ʰ bags
  reading-unique g one []         = ε-homo g
  reading-unique g one (b ∷ bags) =
    N.trans (homo g [ b ] bags) (N.∙-cong (one b) (reading-unique g one bags))

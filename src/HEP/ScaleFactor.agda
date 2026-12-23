{-# OPTIONS --without-K --safe #-}

-- Statically indexed scale factors with compile-time duplicate prevention.
--
-- In haskell-atlas, `SF = HashMap T.Text (Product Double)` uses a runtime
-- hash map to prevent silently double-counting the same correction (e.g. a
-- lepton ID SF). Here, the slot set is a static bitmask `SFSlots n`, and
-- combining two SF records requires a proof that their slots are `Disjoint`.
--
-- The analysis pipeline does not use this module. There `withSF` takes a plain
-- slot number, and nesting a slot is detected by `HEP.Backend.Static`.
module HEP.ScaleFactor where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; not)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec; []; _∷_; replicate; tabulate; lookup; foldr; zipWith)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Relation.Nullary using (¬_)

-- A static bitmask of which scale-factor slots (out of n) are populated.
SFSlots : ℕ → Set
SFSlots n = Vec Bool n

emptySlots : ∀ {n} → SFSlots n
emptySlots = replicate _ false

singleSlot : ∀ {n} → Fin n → SFSlots n
singleSlot i = tabulate (λ j → doesEq j i)
  where
    open import Data.Fin.Properties using (_≟_)
    open import Relation.Nullary.Decidable using (does)
    doesEq : ∀ {n} → Fin n → Fin n → Bool
    doesEq a b = does (a ≟ b)

-- Union of two slot bitmasks.
_∪ₛ_ : ∀ {n} → SFSlots n → SFSlots n → SFSlots n
_∪ₛ_ = zipWith _∨_

-- Disjointness proof: no slot index is active in both masks.
-- Requiring this proof prevents double-counting scale factors at compile time.
Disjoint : ∀ {n} → SFSlots n → SFSlots n → Set
Disjoint s₁ s₂ = ∀ i → lookup s₁ i ≡ true → lookup s₂ i ≡ true → ⊥
  where
    open import Data.Empty using (⊥)

-- Helper: emptySlots is disjoint from every slot mask.
open import Data.Vec.Properties using (lookup-replicate)

emptyDisjointˡ : ∀ {n} (s : SFSlots n) → Disjoint emptySlots s
emptyDisjointˡ s i p _ with lookup-replicate i false
... | eq rewrite eq with p
...   | ()

-- A scale factor record indexed by its exact active slot mask.
-- Unpopulated slots carry the multiplicative unit `1#`.
record SF {n : ℕ} (s : SFSlots n) (A : Set) : Set where
  constructor mkSF
  field
    values : Vec A n

open SF public

-- Empty scale factor (all slots inactive, filled with unit `1#`).
emptySF : ∀ {n A} → A → SF {n} emptySlots A
emptySF one = mkSF (replicate _ one)

-- Construct a single-slot scale factor.
singleSF : ∀ {n A} → A → (i : Fin n) → A → SF (singleSlot i) A
singleSF {n} {A} one i val = mkSF (tabulate pick)
  where
    open import Data.Fin.Properties using (_≟_)
    open import Relation.Nullary.Decidable using (does)
    pick : Fin n → A
    pick j with does (j ≟ i)
    ... | true  = val
    ... | false = one

-- Combine two scale factors whose active slot masks are provably disjoint.
-- At each index: take the active slot's value, or multiply (which equals the
-- other slot's value when one is `1#`).
combineSF
  : ∀ {n A} {s₁ s₂ : SFSlots n}
  → (_∙_ : A → A → A)
  → Disjoint s₁ s₂
  → SF s₁ A
  → SF s₂ A
  → SF (s₁ ∪ₛ s₂) A
combineSF _∙_ _ (mkSF v₁) (mkSF v₂) = mkSF (zipWith _∙_ v₁ v₂)

-- Fold all slots into a single scalar weight using multiplication and unit.
runSF : ∀ {n A} {s : SFSlots n} → (_∙_ : A → A → A) → A → SF s A → A
runSF _∙_ one (mkSF vs) = foldr _ _∙_ one vs

-- Decidable disjointness checker for ergonomic automatic SF combination!
-- When `s₁` and `s₂` are statically known bitmasks, users can simply pass
-- `refl` for `disjointb s₁ s₂ ≡ true` instead of writing a manual proof.
disjointb : ∀ {n} → SFSlots n → SFSlots n → Bool
disjointb []       []       = true
disjointb (a ∷ as) (b ∷ bs) = not (a ∧ b) ∧ disjointb as bs

-- Soundness: `disjointb s₁ s₂ ≡ true` implies `Disjoint s₁ s₂`.
disjointb-sound
  : ∀ {n} (s₁ s₂ : SFSlots n)
  → disjointb s₁ s₂ ≡ true
  → Disjoint s₁ s₂
disjointb-sound (true  ∷ as) (true  ∷ bs) () Fin.zero
disjointb-sound (false ∷ as) (true  ∷ bs) _  Fin.zero ()
disjointb-sound (true  ∷ as) (false ∷ bs) _  Fin.zero _ ()
disjointb-sound (false ∷ as) (false ∷ bs) _  Fin.zero ()
disjointb-sound (a ∷ as) (b ∷ bs) eq (Fin.suc i) p₁ p₂ =
  disjointb-sound as bs (andʳ eq) i p₁ p₂
  where
    andʳ : ∀ {x y : Bool} → x ∧ y ≡ true → y ≡ true
    andʳ {true}  refl = refl
    andʳ {false} ()

-- Ergonomic auto-checked combinator: double-counting fails to typecheck!
combineSF!
  : ∀ {n A} {s₁ s₂ : SFSlots n}
  → (_∙_ : A → A → A)
  → {auto : disjointb s₁ s₂ ≡ true}
  → SF s₁ A
  → SF s₂ A
  → SF (s₁ ∪ₛ s₂) A
combineSF! {s₁ = s₁} {s₂ = s₂} _∙_ {auto} =
  combineSF _∙_ (disjointb-sound s₁ s₂ auto)

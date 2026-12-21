{-# OPTIONS --without-K --safe #-}

-- Moore machines as the single-pass streaming fold abstraction.
--
-- This replaces Control.Foldl in src/Atlas/Histogramming.hs.
-- A `Moore A B` has an internal accumulator state `S`, an initial state `s₀`,
-- a transition `step : S → A → S`, and a readout `extract : S → B`.
--
-- Key categorical operations:
--   * lmap    : contravariant pullback (maps cleanly to loop fusion!)
--   * rmap    : covariant map on the output
--   * fanout  : applicative / SMC product sharing the input stream (single pass!)
--   * filterM : predicated accumulation (branchless / masked update)
module HEP.Category.Moore where

open import Level using (Level; _⊔_; suc)
open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Function.Base using (_∘_; id)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Categories.Category.Instance.Setoids using (Setoids)
open import Categories.Functor.Core using (Functor)
open import Relation.Binary.Bundles using (Setoid)
open import Function.Bundles using (Func; _⟨$⟩_)

record Moore (A B : Set) : Set₁ where
  constructor mkMoore
  field
    State   : Set
    init    : State
    step    : State → A → State
    extract : State → B

open Moore public

-- Helper fold over states (kept top-level so `runMoore (rmap g m) xs` reduces
-- definitionally to `g (runMoore m xs)`!).
foldState : ∀ {S A : Set} → (S → A → S) → S → List A → S
foldState _ s []       = s
foldState f s (a ∷ as) = foldState f (f s a) as

-- Execute a Moore machine over a list of input events (reference semantics).
runMoore : ∀ {A B : Set} → Moore A B → List A → B
runMoore m xs = extract m (foldState (step m) (init m) xs)

-- Contravariant map on input (pullback / premap).
lmap : ∀ {A B C : Set} → (A → B) → Moore B C → Moore A C
lmap f m = mkMoore (State m) (init m) (λ s a → step m s (f a)) (extract m)

-- Covariant map on output.
rmap : ∀ {A B C : Set} → (B → C) → Moore A B → Moore A C
rmap g m = mkMoore (State m) (init m) (step m) (g ∘ extract m)

-- Constant Moore machine.
pureMoore : ∀ {A B : Set} → B → Moore A B
pureMoore b = mkMoore (State′) unit (λ s _ → s) (λ _ → b)
  where
    open import Data.Unit.Base using (⊤; tt)
    State′ = ⊤
    unit   = tt

-- Symmetric monoidal product / fan-out: shares a single input stream across
-- two Moore machines (single-pass fusion!).
fanout : ∀ {A B C : Set} → Moore A B → Moore A C → Moore A (B × C)
fanout m₁ m₂ = mkMoore
  (State m₁ × State m₂)
  (init m₁ , init m₂)
  (λ (s₁ , s₂) a → (step m₁ s₁ a , step m₂ s₂ a))
  (λ (s₁ , s₂) → (extract m₁ s₁ , extract m₂ s₂))

-- Monoidal combination of two Moore machines outputting into a binary op.
zipMoore : ∀ {A B C D : Set} → (B → C → D) → Moore A B → Moore A C → Moore A D
zipMoore f m₁ m₂ = rmap (λ (b , c) → f b c) (fanout m₁ m₂)

-- Predicated / masked update: only updates accumulator when predicate holds.
-- Directly corresponds to `channel` in haskell-atlas and lowers to `scf.if`
-- or `arith.select` in MLIR.
filterMoore : ∀ {A B : Set} → (A → Bool) → Moore A B → Moore A B
filterMoore p m = mkMoore
  (State m)
  (init m)
  (λ s a → caseBool (p a) (step m s a) s)
  (extract m)
  where
    caseBool : ∀ {X : Set} → Bool → X → X → X
    caseBool true  x _ = x
    caseBool false _ y = y

-- Fusion law: lmap composes functorially (single fused step!).
lmap-comp : ∀ {A B C D : Set} (f : A → B) (g : B → C) (m : Moore C D)
          → (xs : List A)
          → runMoore (lmap f (lmap g m)) xs ≡ runMoore (lmap (g ∘ f) m) xs
lmap-comp _ _ _ _ = refl

-- Observational lemma: rmap commutes with runMoore.
runMoore-rmap : ∀ {A B C : Set} (g : B → C) (m : Moore A B) (xs : List A)
              → runMoore (rmap g m) xs ≡ g (runMoore m xs)
runMoore-rmap g m xs = refl

-- Fixing input A, Moore A defines a Setoid under observational equivalence:
-- two Moore machines are equivalent if they produce equivalent outputs on
-- every input stream.
MooreSetoid : Set → Setoid Level.zero Level.zero → Setoid (Level.suc Level.zero) Level.zero
MooreSetoid A B = record
  { Carrier       = Moore A (Setoid.Carrier B)
  ; _≈_           = λ m₁ m₂ → ∀ xs → Setoid._≈_ B (runMoore m₁ xs) (runMoore m₂ xs)
  ; isEquivalence = record
      { refl  = λ _ → Setoid.refl B
      ; sym   = λ eq xs → Setoid.sym B (eq xs)
      ; trans = λ eq₁ eq₂ xs → Setoid.trans B (eq₁ xs) (eq₂ xs)
      }
  }

-- Fixing input A, Moore A is a covariant functor on `Setoids` in agda-categories!
MooreOutF : Set → Functor (Setoids Level.zero Level.zero) (Setoids (Level.suc Level.zero) Level.zero)
MooreOutF A = record
  { F₀           = MooreSetoid A
  ; F₁           = λ {X} {Y} f → record
      { to   = rmap (f ⟨$⟩_)
      ; cong = λ {m₁} {m₂} eq xs → Func.cong f (eq xs)
      }
  ; identity     = λ {B} {m} xs → Setoid.refl B
  ; homomorphism = λ {X} {Y} {Z} {f} {g} {m} xs → Setoid.refl Z
  ; F-resp-≈     = λ eq {m} xs → eq
  }

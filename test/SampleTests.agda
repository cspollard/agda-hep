{-# OPTIONS --without-K --safe #-}

-- An analysis of a sample of independent events is one homomorphism, given by
-- what it does to an event, and a step is the case of lists (`docs/Model.md`, §2).
-- Here, and not in the library, until the design is agreed (`docs/roadmap.md`,
-- "Under review").
module SampleTests where

open import Algebra.Structures using (IsMonoid)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; [_]; _++_; replicate; concat; map)
open import Data.List.Properties using (++-isMonoid)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; refl; prep; swap; trans)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; cong; cong₂)

open import HEP.Category.CMon using (⟦_⟧ʰ)
open import HEP.Category.Effect using (Effect; Commutative)
open import HEP.Core.Reducer using (Reducer; module Reduce; momentsR; countsR; endBin)
open import HEP.DSL.Analysis using (Analysis)
open import HEP.DSL.Variations using (Universe)
open import HEP.Semantics.Specification
  using (meaningEvent; binContent; binTotal; rowContent; count; Key)
import HEP.Semantics.Weighted as Wt
open import HEP.Stats.Measures using (Measures)

private variable
  A B C : Set

record Mon : Set₁ where
  infixr 5 _∙_
  field
    Carrier  : Set
    _∙_      : Carrier → Carrier → Carrier
    ε        : Carrier
    isMonoid : IsMonoid _≡_ _∙_ ε
  open IsMonoid isMonoid public using (assoc; identityˡ; identityʳ)
open Mon using (Carrier)

free : Set → Mon
free B = record { isMonoid = ++-isMonoid {A = B} }

------------------------------------------------------------------------
-- One definition, for steps and folds
------------------------------------------------------------------------

module Run (E : Effect) where
  open Effect E renaming (N to F; trans to _⟫_)

  private
    ret-cong : {x y : A} → x ≡ y → ret x ≈ ret y
    ret-cong ≡.refl = rfl

    under : (m : F A) {f g : A → F B} → (∀ x → f x ≈ g x) → (m >>= f) ≈ (m >>= g)
    under m = >>=-cong rfl

  module _ (M : Mon) where
    open Mon M using (_∙_; ε)

    -- `F M` is a monoid, as `M` is.
    infixr 5 _⊕_
    _⊕_ : F (Carrier M) → F (Carrier M) → F (Carrier M)
    p ⊕ q = p >>= λ x → q >>= λ y → ret (x ∙ y)

    -- THE definition: what each event gives, added up.
    run : (A → F (Carrier M)) → List A → F (Carrier M)
    run k []       = ret ε
    run k (x ∷ xs) = k x ⊕ run k xs

    ⊕-cong : ∀ {p p′ q q′} → p ≈ p′ → q ≈ q′ → (p ⊕ q) ≈ (p′ ⊕ q′)
    ⊕-cong a b = >>=-cong a λ _ → >>=-cong b λ _ → rfl

    ⊕-identityˡ : ∀ p → (ret ε ⊕ p) ≈ p
    ⊕-identityˡ p = idˡ ε _ ⟫ (under p (λ y → ret-cong (Mon.identityˡ M y)) ⟫ idʳ p)

    ⊕-identityʳ : ∀ p → (p ⊕ ret ε) ≈ p
    ⊕-identityʳ p = under p (λ x → idˡ ε _ ⟫ ret-cong (Mon.identityʳ M x)) ⟫ idʳ p

    ⊕-assoc : ∀ p q r → ((p ⊕ q) ⊕ r) ≈ (p ⊕ (q ⊕ r))
    ⊕-assoc p q r = assoc p _ _ ⟫ under p λ x →
      assoc q _ _ ⟫ (under q (λ y → idˡ _ _ ⟫
        (under r (λ z → ret-cong (Mon.assoc M x y z)) ⟫
          sym (assoc r _ _ ⟫ under r λ z → idˡ _ _)))
      ⟫ sym (assoc q _ _))

    -- It is a homomorphism, and the only one that is `k` on one event.
    run-one : (k : A → F (Carrier M)) → ∀ x → run k [ x ] ≈ k x
    run-one k x = ⊕-identityʳ (k x)

    run-++ : (k : A → F (Carrier M)) → ∀ xs ys → run k (xs ++ ys) ≈ (run k xs ⊕ run k ys)
    run-++ k []       ys = sym (⊕-identityˡ _)
    run-++ k (x ∷ xs) ys = ⊕-cong rfl (run-++ k xs ys) ⟫ sym (⊕-assoc (k x) _ _)

    run-unique : (k : A → F (Carrier M)) (h : List A → F (Carrier M))
               → h [] ≈ ret ε → (∀ x → h [ x ] ≈ k x)
               → (∀ xs ys → h (xs ++ ys) ≈ (h xs ⊕ h ys)) → ∀ xs → h xs ≈ run k xs
    run-unique k h n o a []       = n
    run-unique k h n o a (x ∷ xs) = a [ x ] xs ⟫ ⊕-cong (o x) (run-unique k h n o a xs)

  -- A step: the free monoid.
  each-one : (A → F B) → A → F (List B)
  each-one k x = k x >>= λ b → ret [ b ]

  step : (A → F B) → List A → F (List B)
  step {B = B} k = run (free B) (each-one k)

  step-id : (xs : List A) → step ret xs ≈ ret xs
  step-id []       = rfl
  step-id (x ∷ xs) =
    ⊕-cong (free _) (idˡ x _) (step-id xs) ⟫ (idˡ [ x ] _ ⟫ idˡ xs _)

  module _ (comm : Commutative E) where

    -- A step, then a fold, is one fold.
    step-run : ∀ M (k : A → F B) (h : B → F (Carrier M)) → ∀ xs
             → (step k xs >>= run M h) ≈ run M (λ x → k x >>= h) xs
    step-run M k h []       = idˡ [] _
    step-run M k h (x ∷ xs) =
      assoc (each-one k x) _ _ ⟫ (assoc (k x) _ _ ⟫
      (under (k x) (λ b → idˡ [ b ] _ ⟫ (assoc (step k xs) _ _ ⟫
        (under (step k xs) (λ bs → idˡ (b ∷ bs) _) ⟫
        (comm (step k xs) (h b) _ ⟫
         under (h b) λ m → sym (assoc (step k xs) (run M h) _)
                           ⟫ >>=-cong (step-run M k h xs) λ _ → rfl))))
      ⟫ sym (assoc (k x) h _)))

    -- So steps compose.
    step-step : (k : A → F B) (l : B → F C) → ∀ xs
              → (step k xs >>= step l) ≈ step (λ x → k x >>= l) xs
    step-step {C = C} k l xs = step-run (free C) k (each-one l) xs ⟫ go xs
      where
        go : ∀ xs → run (free C) (λ x → k x >>= each-one l) xs ≈ step (λ x → k x >>= l) xs
        go []       = rfl
        go (x ∷ xs) = ⊕-cong (free C) (sym (assoc (k x) l _)) (go xs)

    -- The order of the events does not matter, if it does not in `M`.
    module _ (M : Mon) (∙-comm : ∀ x y → Mon._∙_ M x y ≡ Mon._∙_ M y x) where

      private
        ⊕-comm : ∀ p q → (_⊕_ M p q) ≈ (_⊕_ M q p)
        ⊕-comm p q = comm p q _ ⟫ under q λ y → under p λ x → ret-cong (∙-comm x y)

      run-↭ : (k : A → F (Carrier M)) → ∀ {xs ys} → xs ↭ ys → run M k xs ≈ run M k ys
      run-↭ k refl       = rfl
      run-↭ k (prep x p) = ⊕-cong M rfl (run-↭ k p)
      run-↭ k (swap {ys = ys} x y p) =
        ⊕-cong M (rfl {m = k x}) (⊕-cong M (rfl {m = k y}) (run-↭ k p)) ⟫
        (sym (⊕-assoc M (k x) (k y) (run M k ys)) ⟫
        (⊕-cong M (⊕-comm (k x) (k y)) rfl ⟫ ⊕-assoc M (k y) (k x) (run M k ys)))
      run-↭ k (trans p q) = run-↭ k p ⟫ run-↭ k q

------------------------------------------------------------------------
-- Independent draws, in the measures of `HEP.Stats`
------------------------------------------------------------------------

module Draws {ℓ} (𝕄 : Measures ℓ) where
  open Measures 𝕄
  open import Algebra.Bundles using (CommutativeSemiring)
  private module V = CommutativeSemiring numbers

  traverse : (A → M B) → List A → M (List B)
  traverse k []       = ret []
  traverse k (x ∷ xs) = k x >>= λ y → traverse k xs >>= λ ys → ret (y ∷ ys)

  ∫-traverse : (k : A → M B) → ∀ x xs f
             → ∫ (traverse k (x ∷ xs)) f ≈ ∫ (k x) (λ y → ∫ (traverse k xs) (λ ys → f (y ∷ ys)))
  ∫-traverse k x xs f = V.trans (∫->>= (k x) _ f) (∫-cong (k x) λ y →
    V.trans (∫->>= (traverse k xs) _ f) (∫-cong (traverse k xs) λ ys → ∫-ret (y ∷ ys) f))

  -- A step on `n` independent draws gives `n` independent draws.
  draws-step : ∀ n (P : M A) (k : A → M B) → (draws n P >>= traverse k) ≈ᴹ draws n (P >>= k)
  draws-step zero    P k f = V.trans (∫->>= (ret []) _ f) (∫-ret [] _)
  draws-step (suc n) P k f =
    V.trans (∫->>= (draws (suc n) P) _ f)
    (V.trans (∫-draws-suc n P _)
    (V.trans (∫-cong P λ x →
        V.trans (∫-cong (draws n P) λ xs → ∫-traverse k x xs f)
        (V.trans (∫-swap (draws n P) (k x) _)
        (∫-cong (k x) λ y →
          V.trans (V.sym (∫->>= (draws n P) (traverse k) (λ ys → f (y ∷ ys))))
                  (draws-step n P k (λ ys → f (y ∷ ys))))))
    (V.trans (V.sym (∫->>= P k _)) (V.sym (∫-draws-suc n (P >>= k) f)))))

------------------------------------------------------------------------
-- What cannot go in `F`
------------------------------------------------------------------------

maybe : Effect
maybe = record
  { N = Maybe ; _≈_ = _≡_ ; rfl = refl ; sym = ≡.sym ; trans = ≡.trans ; ret = just
  ; _>>=_ = bind
  ; >>=-cong = λ { {m = just x} refl q → q x ; {m = nothing} refl q → refl }
  ; idˡ = λ _ _ → refl
  ; idʳ = λ { (just _) → refl ; nothing → refl }
  ; assoc = λ { (just _) _ _ → refl ; nothing _ _ → refl } }
  where
    bind : ∀ {X Y : Set} → Maybe X → (X → Maybe Y) → Maybe Y
    bind (just x) f = f x
    bind nothing  f = nothing

-- A cut there: one event that fails loses the sample.
cut-in-F : Run.step maybe (λ b → if b then just b else nothing) (true ∷ false ∷ true ∷ []) ≡ nothing
cut-in-F = refl

-- Events must stay apart: the square of a total is not a sum over rows. One
-- event with two rows of weight 1, squared per event and per row.
square : ℕ → ℕ
square n = n * n

sum : List ℕ → ℕ
sum []       = 0
sum (n ∷ ns) = n + sum ns

per-event : sum (map (λ rows → square (sum rows)) ((1 ∷ 1 ∷ []) ∷ [])) ≡ 4
per-event = refl
per-row : sum (map square (concat ((1 ∷ 1 ∷ []) ∷ []))) ≡ 2
per-row = refl

------------------------------------------------------------------------
-- Within an event: every monoid has a form on which weights act
------------------------------------------------------------------------

module Weights {X : Set} where
  open Wt using (W; _·_; 𝟏)

  act : W → (W → X) → W → X
  act v o w = o (w · v)

  act-𝟏 : ∀ o w → act 𝟏 o w ≡ o w
  act-𝟏 o w = cong o (Wt.·-identityʳ w)

  act-· : ∀ u v o w → act u (act v o) w ≡ act (u · v) o w
  act-· u v o w = cong o (Wt.·-assoc w u v)

------------------------------------------------------------------------
-- The outputs of today are runs
------------------------------------------------------------------------

bin-is-run : ∀ {Γ} u (a : Analysis Γ) h b es
           → binContent u a h b es
             ≡ Reduce.reduce momentsR (λ e → endBin (⟦ binTotal h b ⟧ʰ (meaningEvent u a e))) es
bin-is-run u a h b es =
  Reduce.reduce-map momentsR (λ m → endBin (⟦ binTotal h b ⟧ʰ m)) (meaningEvent u a) es

row-is-run : ∀ {Γ} u (a : Analysis Γ) (K : Key) es
           → rowContent u a K es ≡ Reduce.reduce countsR (λ e → count K (meaningEvent u a e)) es
row-is-run u a K es = Reduce.reduce-map countsR (count K) (meaningEvent u a) es

-- An event that records nothing adds nothing, so it may be dropped.
end-nothing : endBin (Reducer.ε momentsR) ≡ Reducer.ε momentsR
end-nothing = refl

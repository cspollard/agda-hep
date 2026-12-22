{-# OPTIONS --without-K --safe #-}

-- Steps with effects (`docs/Categories.md` §2.2, §2.3, §2.6).
--
--   * `Effect`: a monad `N` with its own equality on results.
--   * `Steps E`: `P X = N (1 + X)`, its Kleisli composition, observations and
--     counted steps, and object selections (`sel`, which fuses when `N` is
--     commutative).
--   * `E ⟶ F`: a monad map, which carries steps and selections across.
--   * `Data` (no effect) and `Sim` (variations and weights), with maps both ways.
module HEP.Category.Effect where

open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Function.Base using (_∘_; id)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; cong; cong₂)

private variable
  X Y Z W : Set

------------------------------------------------------------------------
-- 1. Effects: a monad N, with its own equality on results
------------------------------------------------------------------------
record Effect : Set₁ where
  infix  4 _≈_
  infixl 5 _>>=_
  field
    N     : Set → Set
    _≈_   : N X → N X → Set
    rfl   : {m : N X} → m ≈ m
    sym   : {m n : N X} → m ≈ n → n ≈ m
    trans : {m n o : N X} → m ≈ n → n ≈ o → m ≈ o
    ret   : X → N X
    _>>=_ : N X → (X → N Y) → N Y
    >>=-cong : {m n : N X} {f g : X → N Y} → m ≈ n → (∀ x → f x ≈ g x) → (m >>= f) ≈ (n >>= g)
    idˡ   : (x : X) (f : X → N Y) → (ret x >>= f) ≈ f x
    idʳ   : (m : N X) → (m >>= ret) ≈ m
    assoc : (m : N X) (f : X → N Y) (g : Y → N Z) → ((m >>= f) >>= g) ≈ (m >>= λ x → f x >>= g)

Commutative : Effect → Set₁
Commutative E = ∀ {X Y Z} (m : N X) (n : N Y) (f : X → Y → N Z)
              → (m >>= λ x → n >>= f x) ≈ (n >>= λ y → m >>= λ x → f x y)
  where open Effect E

module Steps (E : Effect) where
  open Effect E

  -- P X = N (1 + X)
  P : Set → Set
  P X = N (Maybe X)

  η : X → P X
  η = ret ∘ just

  ext : (X → P Y) → Maybe X → P Y
  ext k nothing  = ret nothing
  ext k (just x) = k x

  bind : (X → P Y) → P X → P Y
  bind k m = m >>= ext k

  bind-cong : (k : X → P Y) {m n : P X} → m ≈ n → bind k m ≈ bind k n
  bind-cong k p = >>=-cong p λ _ → rfl

  η-bind : (k : X → P Y) (x : X) → bind k (η x) ≈ k x
  η-bind k x = idˡ (just x) (ext k)

  bind-η : (m : P X) → bind η m ≈ m
  bind-η m = trans (>>=-cong rfl λ { nothing → rfl ; (just _) → rfl }) (idʳ m)

  bind-bind : (k : X → P Y) (l : Y → P Z) (m : P X) → bind l (bind k m) ≈ bind (bind l ∘ k) m
  bind-bind k l m = trans (assoc m _ _)
    (>>=-cong rfl λ { nothing → idˡ nothing (ext l) ; (just _) → rfl })

  -- Observations of one event, in any monoid. They must respect ≈.
  module Observe (R : Set) (e : R) (_⊕_ : R → R → R)
    (lid : ∀ a → e ⊕ a ≡ a) (rid : ∀ a → a ⊕ e ≡ a)
    (assR : ∀ a b c → (a ⊕ b) ⊕ c ≡ a ⊕ (b ⊕ c)) where

    record Obs (X : Set) : Set where
      constructor obs
      field
        see  : P X → R
        resp : ∀ {m n} → m ≈ n → see m ≡ see n
    open Obs

    via : (X → P Y) → Obs Y → Obs X
    via k o = obs (see o ∘ bind k) (resp o ∘ bind-cong k)

    _∥_ : Obs X → Obs X → Obs X
    a ∥ b = obs (λ m → see a m ⊕ see b m) (λ p → cong₂ _⊕_ (resp a p) (resp b p))

    via-η : (o : Obs X) → ∀ m → see (via η o) m ≡ see o m
    via-η o m = resp o (bind-η m)
    via-⨾ : (k : X → P Y) (l : Y → P Z) (o : Obs Z)
          → ∀ m → see (via (bind l ∘ k) o) m ≡ see (via k (via l o)) m
    via-⨾ k l o m = resp o (sym (bind-bind k l m))
    via-∥ : (k : X → P Y) (a b : Obs Y) → ∀ m → see (via k (a ∥ b)) m ≡ see (via k a ∥ via k b) m
    via-∥ k a b m = ≡.refl

    CStep : Set → Set → Set
    CStep X Y = Obs X × (X → P Y)
    _⊙_ : CStep X Y → CStep Y Z → CStep X Z
    (o , k) ⊙ (p , l) = (o ∥ via k p) , bind l ∘ k
    apply : CStep X Y → Obs Y → Obs X
    apply (o , k) p = o ∥ via k p

    apply-⊙ : (s : CStep X Y) (t : CStep Y Z) (q : Obs Z)
            → ∀ m → see (apply (s ⊙ t) q) m ≡ see (apply s (apply t q)) m
    apply-⊙ (o , k) (p , l) q m = ≡.trans (assR _ _ _)
      (cong (λ z → see o m ⊕ (see p (bind k m) ⊕ z)) (resp q (sym (bind-bind k l m))))

  -- Object selections (`wither`).
  consM : Maybe X → List X → List X
  consM (just x) = x ∷_
  consM nothing  = id

  sel : (X → P Y) → List X → N (List Y)
  sel k []       = ret []
  sel k (x ∷ xs) = k x >>= λ my → sel k xs >>= λ ys → ret (consM my ys)

  sel-η : (xs : List X) → sel η xs ≈ ret xs
  sel-η []       = rfl
  sel-η (x ∷ xs) = trans (idˡ _ _) (trans (>>=-cong (sel-η xs) λ _ → rfl) (idˡ _ _))

  module _ (comm : Commutative E) where
    sel-⨾ : (k : X → P Y) (l : Y → P Z) → ∀ xs → (sel k xs >>= sel l) ≈ sel (bind l ∘ k) xs
    sel-⨾ k l []       = idˡ [] (sel l)
    sel-⨾ {Z = Z} k l (x ∷ xs) =
      trans (assoc (k x) _ _) (trans (>>=-cong rfl one) (sym (assoc (k x) _ _)))
      where
        rest : Maybe Z → N (List Z)
        rest mz = sel (bind l ∘ k) xs >>= λ zs → ret (consM mz zs)

        ih : ∀ mz → (sel k xs >>= λ ys → sel l ys >>= λ zs → ret (consM mz zs)) ≈ rest mz
        ih mz = trans (sym (assoc _ _ _)) (>>=-cong (sel-⨾ k l xs) λ _ → rfl)

        one : ∀ my → ((sel k xs >>= λ ys → ret (consM my ys)) >>= sel l) ≈ (ext l my >>= rest)
        one nothing  = trans (assoc _ _ _) (trans (>>=-cong rfl λ ys → idˡ ys (sel l))
          (trans (sel-⨾ k l xs) (trans (sym (idʳ _)) (sym (idˡ nothing rest)))))
        one (just y) = trans (assoc _ _ _) (trans (>>=-cong rfl λ ys → idˡ _ (sel l))
          (trans (comm (sel k xs) (l y) (λ ys mz → sel l ys >>= λ zs → ret (consM mz zs)))
                 (>>=-cong rfl ih)))

------------------------------------------------------------------------
-- 2. Changing the effect: monad maps carry whole analyses across
------------------------------------------------------------------------
record _⟶_ (E F : Effect) : Set₁ where
  private module E = Effect E
          module F = Effect F
  field
    φ     : E.N X → F.N X
    φ-≈   : {m n : E.N X} → m E.≈ n → φ m F.≈ φ n
    φ-ret : (x : X) → φ (E.ret x) F.≈ F.ret x
    φ->>= : (m : E.N X) (f : X → E.N Y) → φ (m E.>>= f) F.≈ (φ m F.>>= (φ ∘ f))

module Carry {E F : Effect} (h : E ⟶ F) where
  open _⟶_ h
  private module E = Effect E
          module F = Effect F
          module SE = Steps E
          module SF = Steps F

  φ-bind : (k : X → SE.P Y) (m : SE.P X) → φ (SE.bind k m) F.≈ SF.bind (φ ∘ k) (φ m)
  φ-bind k m = F.trans (φ->>= m _)
    (F.>>=-cong F.rfl λ { nothing → φ-ret nothing ; (just _) → F.rfl })

  φ-sel : (k : X → SE.P Y) → ∀ xs → φ (SE.sel k xs) F.≈ SF.sel (φ ∘ k) xs
  φ-sel k []       = φ-ret []
  φ-sel k (x ∷ xs) = F.trans (φ->>= _ _) (F.>>=-cong F.rfl λ my →
    F.trans (φ->>= _ _) (F.>>=-cong (φ-sel k xs) λ ys → φ-ret _))

------------------------------------------------------------------------
-- 3. Instances
------------------------------------------------------------------------
-- Data: no weights, no variations. `P X = 1 + X`.
Data : Effect
Data = record
  { N = id ; _≈_ = _≡_ ; rfl = ≡.refl ; sym = ≡.sym ; trans = ≡.trans ; ret = id
  ; _>>=_ = λ x f → f x ; >>=-cong = λ { ≡.refl g → g _ }
  ; idˡ = λ _ _ → ≡.refl ; idʳ = λ _ → ≡.refl ; assoc = λ _ _ _ → ≡.refl }

data-comm : Commutative Data
data-comm _ _ _ = ≡.refl

-- Simulation: variations and weights. P X = V → K × (1 + X), i.e. PhysObj.
module _ (V K : Set) (ε : K) (_∙_ : K → K → K)
  (lid : ∀ a → ε ∙ a ≡ a) (rid : ∀ a → a ∙ ε ≡ a)
  (ass : ∀ a b c → (a ∙ b) ∙ c ≡ a ∙ (b ∙ c)) where

  Sim : Effect
  Sim = record
    { N = λ X → V → K × X ; _≈_ = λ m n → ∀ v → m v ≡ n v
    ; rfl = λ _ → ≡.refl ; sym = λ p v → ≡.sym (p v) ; trans = λ p q v → ≡.trans (p v) (q v)
    ; ret = λ x _ → ε , x
    ; _>>=_ = λ m f v → proj₁ (m v) ∙ proj₁ (f (proj₂ (m v)) v) , proj₂ (f (proj₂ (m v)) v)
    ; >>=-cong = λ {_} {_} {m} {n} {f} {g} p q v → ≡.trans
        (cong (λ z → proj₁ z ∙ proj₁ (f (proj₂ z) v) , proj₂ (f (proj₂ z) v)) (p v))
        (cong (λ z → proj₁ (n v) ∙ proj₁ z , proj₂ z) (q (proj₂ (n v)) v))
    ; idˡ = λ x f v → cong (_, proj₂ (f x v)) (lid _)
    ; idʳ = λ m v → cong (_, proj₂ (m v)) (rid _)
    ; assoc = λ m f g v → cong (_, _) (ass _ _ _) }

  sim-comm : (∀ a b → a ∙ b ≡ b ∙ a) → Commutative Sim
  sim-comm c m n f v = cong (_, _)
    (≡.trans (≡.sym (ass _ _ _)) (≡.trans (cong (_∙ _) (c _ _)) (ass _ _ _)))

  -- Running an analysis written for simulation on data: nominal, no weights.
  erase : V → Sim ⟶ Data
  erase nom = record { φ = λ m → proj₂ (m nom) ; φ-≈ = λ p → cong proj₂ (p nom)
                     ; φ-ret = λ _ → ≡.refl ; φ->>= = λ _ _ → ≡.refl }

  -- And a selection written for data runs on simulation unchanged.
  embed : Data ⟶ Sim
  embed = record { φ = λ x _ → ε , x ; φ-≈ = λ { ≡.refl _ → ≡.refl }
                 ; φ-ret = λ _ _ → ≡.refl ; φ->>= = λ _ _ _ → cong (_, _) (≡.sym (lid _)) }

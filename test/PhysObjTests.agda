{-# OPTIONS --without-K --safe #-}

-- Steps with weights only, `P X = K × (1 + X)`: laws, and the counterexamples
-- that shaped the design (`docs/Categories.md` §2 and §4). Self-contained; the
-- general versions are in `HEP.Category.Effect`.
module PhysObjTests where

open import Data.List.Base using (List; []; _∷_; _++_; map; concat; concatMap; foldr; catMaybes)
import Data.List.Properties as LP
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; _+_; _*_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; Σ)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Function.Base using (_∘_; id)
open import Relation.Binary.PropositionalEquality
open import Relation.Nullary.Negation using (¬_)

private variable
  A X Y Z C D : Set

------------------------------------------------------------------------
-- 1. PhysObj, for any monoid K of scale factors and any set V of variations
------------------------------------------------------------------------
module PhysObj (K : Set) (ε : K) (_∙_ : K → K → K)
  (idˡ : ∀ a → ε ∙ a ≡ a) (idʳ : ∀ a → a ∙ ε ≡ a)
  (ass : ∀ a b c → (a ∙ b) ∙ c ≡ a ∙ (b ∙ c)) where

  Q : Set → Set                 -- one variation
  Q X = K × Maybe X

  η : X → Q X
  η x = ε , just x

  bind : (X → Q Y) → Q X → Q Y
  bind k (w , nothing) = w , nothing
  bind k (w , just x)  = w ∙ proj₁ (k x) , proj₂ (k x)

  bind-η : (m : Q X) → bind η m ≡ m
  bind-η (w , nothing) = refl
  bind-η (w , just x)  = cong (_, just x) (idʳ w)

  η-bind : (k : X → Q Y) (x : X) → bind k (η x) ≡ k x
  η-bind k x = cong (_, proj₂ (k x)) (idˡ _)

  bind-bind : (k : X → Q Y) (l : Y → Q Z) (m : Q X)
            → bind l (bind k m) ≡ bind (bind l ∘ k) m
  bind-bind k l (w , nothing) = refl
  bind-bind k l (w , just x) with k x
  ... | v , nothing = refl
  ... | v , just y  = cong (_, proj₂ (l y)) (ass w v _)

  module Varied (V : Set) where
    P : Set → Set
    P X = V → Q X

    ηP : X → P X
    ηP x _ = η x

    bindP : (X → P Y) → P X → P Y
    bindP k m v = bind (λ x → k x v) (m v)

    bindP-η : (m : P X) → ∀ v → bindP ηP m v ≡ m v
    bindP-η m v = bind-η (m v)
    ηP-bind : (k : X → P Y) (x : X) → ∀ v → bindP k (ηP x) v ≡ k x v
    ηP-bind k x v = η-bind (λ x → k x v) x
    bindP-bindP : (k : X → P Y) (l : Y → P Z) (m : P X)
                → ∀ v → bindP l (bindP k m) v ≡ bindP (bindP l ∘ k) m v
    bindP-bindP k l m v = bind-bind (λ x → k x v) (λ y → l y v) (m v)

  -- 2. Kl(Q) acts on folds.
  prebind : (X → Q Y) → (List (Q Y) → C) → (List (Q X) → C)
  prebind k f = f ∘ map (bind k)

  prebind-η : (f : List (Q X) → C) → ∀ xs → prebind η f xs ≡ f xs
  prebind-η f xs = cong f (trans (LP.map-cong bind-η xs) (LP.map-id xs))

  prebind-⨾ : (k : X → Q Y) (l : Y → Q Z) (f : List (Q Z) → C) → ∀ xs
            → prebind (bind l ∘ k) f xs ≡ prebind k (prebind l f) xs
  prebind-⨾ k l f xs =
    cong f (trans (LP.map-cong (λ m → sym (bind-bind k l m)) xs) (LP.map-∘ xs))

  -- With variations, running a fold in each one commutes with a step.
  at : {V : Set} → V → List (V → Q X) → List (Q X)
  at v = map (λ m → m v)

  prebind-at : {V : Set} (k : X → V → Q Y) (f : List (Q Y) → C) (v : V)
             → ∀ (ms : List (V → Q X))
             → f (at v (map (λ m v′ → bind (λ x → k x v′) (m v′)) ms))
               ≡ prebind (λ x → k x v) f (at v ms)
  prebind-at k f v ms = cong f (trans (sym (LP.map-∘ ms)) (LP.map-∘ ms))

  -- 2b. Counted steps: a step with what it records on the way. Observations of
  -- one event go to a monoid R; equality is pointwise.
  module Counted (R : Set) (e : R) (_⊕_ : R → R → R)
    (lid : ∀ a → e ⊕ a ≡ a) (rid : ∀ a → a ⊕ e ≡ a)
    (assR : ∀ a b c → (a ⊕ b) ⊕ c ≡ a ⊕ (b ⊕ c)) where

    Obs : Set → Set
    Obs X = Q X → R

    CStep : Set → Set → Set
    CStep X Y = Obs X × (X → Q Y)

    idC : CStep X X
    idC = (λ _ → e) , η

    _⊙_ : CStep X Y → CStep Y Z → CStep X Z
    (o , k) ⊙ (p , l) = (λ m → o m ⊕ p (bind k m)) , bind l ∘ k

    -- Records once, then observes what is left.
    apply : CStep X Y → Obs Y → Obs X
    apply (o , k) p m = o m ⊕ p (bind k m)

    _≐_ : CStep X Y → CStep X Y → Set
    (o , k) ≐ (o′ , k′) = (∀ m → o m ≡ o′ m) × (∀ x → k x ≡ k′ x)

    ⊙-idˡ : (s : CStep X Y) → (idC ⊙ s) ≐ s
    ⊙-idˡ (o , k) = (λ m → trans (lid _) (cong o (bind-η m))) , η-bind k
    ⊙-idʳ : (s : CStep X Y) → (s ⊙ idC) ≐ s
    ⊙-idʳ (o , k) = (λ m → rid _) , (λ x → bind-η (k x))
    ⊙-ass : {W : Set} (s : CStep X Y) (t : CStep Y Z) (u : CStep Z W)
          → ((s ⊙ t) ⊙ u) ≐ (s ⊙ (t ⊙ u))
    ⊙-ass (o , k) (p , l) (q , n) =
      (λ m → trans (assR _ _ _) (cong (λ z → o m ⊕ (p (bind k m) ⊕ q z)) (sym (bind-bind k l m))))
      , (λ x → bind-bind l n (k x))

    apply-id : (o : Obs X) → ∀ m → apply idC o m ≡ o m
    apply-id o m = trans (lid _) (cong o (bind-η m))
    apply-⊙ : (s : CStep X Y) (t : CStep Y Z) (o : Obs Z)
            → ∀ m → apply (s ⊙ t) o m ≡ apply s (apply t o) m
    apply-⊙ (o , k) (p , l) q m =
      trans (assR _ _ _) (cong (λ z → o m ⊕ (p (bind k m) ⊕ q z)) (sym (bind-bind k l m)))

  -- 3. Forgetting failures is a monad map to weighted bags.
  M : Set → Set
  M X = List (K × X)

  _>>=M_ : M X → (X → M Y) → M Y
  m >>=M k = concatMap (λ (w , x) → map (λ (v , y) → (w ∙ v , y)) (k x)) m

  α : Q X → M X
  α (w , nothing) = []
  α (w , just x)  = (w , x) ∷ []

  α-bind : (k : X → Q Y) (m : Q X) → α (bind k m) ≡ (α m >>=M (α ∘ k))
  α-bind k (w , nothing) = refl
  α-bind k (w , just x) with k x
  ... | v , nothing = refl
  ... | v , just y  = refl

  -- Apart: each object carries the event's weight (collapsePO). After
  -- forgetting failures it is "for each object" in the bag.
  split : Q (List X) → List (Q X)
  split (w , nothing) = []
  split (w , just xs) = map (λ x → w , just x) xs

  split-bag : (m : Q (List X))
            → concatMap α (split m) ≡ (α m >>=M map (ε ,_))
  split-bag (w , nothing) = refl
  split-bag (w , just xs) = trans (go xs) (sym (LP.++-identityʳ _))
    where
      go : ∀ xs → concatMap α (map (λ x → w , just x) xs)
                  ≡ map (λ (v , y) → (w ∙ v , y)) (map (ε ,_) xs)
      go []       = refl
      go (x ∷ xs) = cong₂ _∷_ (cong (_, x) (sym (idʳ w))) (go xs)

  -- 4. Joint: select k = catMaybes <$> traverse (try ∘ k).
  try : Q X → Q (Maybe X)
  try (w , m) = w , just m

  mapQ : (X → Y) → Q X → Q Y
  mapQ f = bind (η ∘ f)

  traverse : (X → Q Y) → List X → Q (List Y)
  traverse f []       = η []
  traverse f (x ∷ xs) = bind (λ y → mapQ (y ∷_) (traverse f xs)) (f x)

  select : (X → Q Y) → List X → Q (List Y)
  select k = mapQ catMaybes ∘ traverse (try ∘ k)

  consM : Maybe X → List X → List X
  consM (just x) = x ∷_
  consM nothing  = id

  sel : (X → Q Y) → List X → K × List Y
  sel k []       = ε , []
  sel k (x ∷ xs) = proj₁ (k x) ∙ proj₁ (sel k xs) , consM (proj₂ (k x)) (proj₂ (sel k xs))

  Just : K × X → Q X
  Just (w , x) = w , just x

  private
    catC : (m : Maybe X) (ms : List (Maybe X)) → catMaybes (m ∷ ms) ≡ consM m (catMaybes ms)
    catC (just x) ms = refl
    catC nothing  ms = refl

  -- The formula never fails, and is the obvious loop.
  select-sel : (k : X → Q Y) → ∀ xs → select k xs ≡ Just (sel k xs)
  select-sel k [] = cong (_, just []) (idˡ ε)
  select-sel k (x ∷ xs) with traverse (try ∘ k) xs | select-sel k xs
  ... | v , just ms | e =
    cong₂ (λ a b → a , just b)
      (trans (ass _ _ _) (cong (proj₁ (k x) ∙_)
        (trans (cong (_∙ ε) (idʳ v)) (cong proj₁ e))))
      (trans (catC (proj₂ (k x)) ms) (cong (consM (proj₂ (k x))) (inj (cong proj₂ e))))
    where
      inj : ∀ {a b : X} → just a ≡ just b → a ≡ b
      inj refl = refl
  ... | v , nothing | ()

  sel-η : (xs : List X) → sel η xs ≡ (ε , xs)
  sel-η []       = refl
  sel-η (x ∷ xs) = cong₂ _,_ (trans (idˡ _) (cong proj₁ (sel-η xs))) (cong (x ∷_) (cong proj₂ (sel-η xs)))

  select-η : (xs : List X) → select η xs ≡ η xs
  select-η xs = trans (select-sel η xs) (cong Just (sel-η xs))

  -- Selecting objects and then looping over them is looping and then cutting,
  -- provided the selection applies no weights.
  splitJ : K → List X → List (Q X)
  splitJ w = map (λ x → w , just x)

  select-split : (k : X → Q Y) → (∀ x → proj₁ (k x) ≡ ε) → ∀ w xs
    → proj₁ (sel k xs) ≡ ε
      × concatMap α (splitJ w (proj₂ (sel k xs))) ≡ concatMap (α ∘ bind k) (splitJ w xs)
  select-split k pure w [] = refl , refl
  select-split k pure w (x ∷ xs) with k x | pure x | select-split k pure w xs
  ... | a , nothing | p | (q , r) = trans (cong₂ _∙_ p q) (idˡ ε) , r
  ... | a , just y  | p | (q , r) = trans (cong₂ _∙_ p q) (idˡ ε)
      , cong₂ _∷_ (cong (_, y) (sym (trans (cong (w ∙_) p) (idʳ w)))) r

  -- Two object selections in a row are one, if K is commutative.
  module Comm (comm : ∀ a b → a ∙ b ≡ b ∙ a) where
    swap4 : ∀ a w b v → (a ∙ w) ∙ (b ∙ v) ≡ (a ∙ b) ∙ (w ∙ v)
    swap4 a w b v = trans (ass a w _) (trans (cong (a ∙_)
      (trans (sym (ass w b v)) (trans (cong (_∙ v) (comm w b)) (ass b w v))))
      (sym (ass a b _)))

    sel-⨾ : (k : X → Q Y) (l : Y → Q Z) → ∀ xs
          → (proj₁ (sel k xs) ∙ proj₁ (sel l (proj₂ (sel k xs)))
              , proj₂ (sel l (proj₂ (sel k xs))))
            ≡ sel (bind l ∘ k) xs
    sel-⨾ k l [] = cong (_, []) (idˡ ε)
    sel-⨾ k l (x ∷ xs) with k x | sel-⨾ k l xs
    ... | a , nothing | e =
      cong₂ _,_ (trans (ass a _ _) (cong (a ∙_) (cong proj₁ e))) (cong proj₂ e)
    ... | a , just y  | e =
      cong₂ _,_ (trans (swap4 a _ _ _) (cong ((a ∙ proj₁ (l y)) ∙_) (cong proj₁ e)))
                (cong (consM (proj₂ (l y))) (cong proj₂ e))

    select-⨾ : (k : X → Q Y) (l : Y → Q Z) → ∀ xs
             → bind (select l) (select k xs) ≡ select (bind l ∘ k) xs
    select-⨾ k l xs rewrite select-sel k xs | select-sel l (proj₂ (sel k xs))
                          | select-sel (bind l ∘ k) xs = cong Just (sel-⨾ k l xs)

    -- Independent steps commute once failed weights are forgotten.
    both : Q X → Q Y → Q (X × Y)
    both m n = bind (λ x → mapQ (x ,_) n) m
    both′ : Q X → Q Y → Q (X × Y)
    both′ m n = bind (λ y → mapQ (_, y) m) n

    α-comm : (m : Q X) (n : Q Y) → α (both m n) ≡ α (both′ m n)
    α-comm (w , nothing) (v , nothing) = refl
    α-comm (w , nothing) (v , just y)  = refl
    α-comm (w , just x)  (v , nothing) = refl
    α-comm (w , just x)  (v , just y)  = cong (λ z → (z , (x , y)) ∷ [])
      (trans (cong (w ∙_) (idʳ v)) (trans (comm w v) (cong (v ∙_) (sym (idʳ w)))))

------------------------------------------------------------------------
-- 5. Counterexamples, with K = (ℕ, ×, 1)
------------------------------------------------------------------------
open PhysObj ℕ 1 _*_ ℕP.*-identityˡ ℕP.*-identityʳ ℕP.*-assoc
open Comm ℕP.*-comm

fail : Q ℕ
fail = 1 , nothing

not-commutative : ¬ (both (2 , just 0) fail ≡ both′ (2 , just 0) fail)
not-commutative ()

-- Plain traverse (an object failure fails the event) does not fuse.
k₀ l₀ : ℕ → Q ℕ
k₀ 0 = 1 , just 0
k₀ _ = 2 , just 1
l₀ 0 = 1 , nothing
l₀ _ = 1 , just 0

traverse-no-fusion : ¬ (bind (traverse l₀) (traverse k₀ (0 ∷ 1 ∷ []))
                        ≡ traverse (bind l₀ ∘ k₀) (0 ∷ 1 ∷ []))
traverse-no-fusion ()

-- With weights, "select then loop" and "loop then weigh" differ: the first gives
-- every object the product of all the weights.
kw : ℕ → Q ℕ
kw x = 2 , just x
select-then-loop : concatMap α (split (select kw (0 ∷ 1 ∷ []))) ≡ (4 , 0) ∷ (4 , 1) ∷ []
select-then-loop = refl
loop-then-weigh : concatMap (α ∘ bind kw) (split (η (0 ∷ 1 ∷ []))) ≡ (2 , 0) ∷ (2 , 1) ∷ []
loop-then-weigh = refl

-- A cutflow's pass weight cannot be read off the outcome: on a passing event,
-- "cut then weigh" and "weigh then cut" have one outcome and two pass weights.
data St : Set where
  cut   : Bool → St
  weigh : ℕ → St

outcome : List St → Q ℕ
outcome []              = η 0
outcome (cut b ∷ s)     = bind (λ _ → outcome s) (1 , (if b then just 0 else nothing))
outcome (weigh w ∷ s)   = bind (λ _ → outcome s) (w , just 0)

passAt : ℕ → List St → List ℕ
passAt w []            = []
passAt w (cut b ∷ s)   = if b then w ∷ passAt w s else []
passAt w (weigh v ∷ s) = passAt (w * v) s

s₁ s₂ : List St
s₁ = cut true ∷ weigh 2 ∷ []
s₂ = weigh 2 ∷ cut true ∷ []

same-outcome : outcome s₁ ≡ outcome s₂
same-outcome = refl
different-pass : ¬ (passAt 1 s₁ ≡ passAt 1 s₂)
different-pass ()

-- As counted steps, both columns come out: (weight passing, weight failing).
module CutC where
  open Counted (ℕ × ℕ) (0 , 0) (λ (a , b) (c , d) → a + c , b + d)
    (λ _ → refl) (λ (a , b) → cong₂ _,_ (ℕP.+-identityʳ a) (ℕP.+-identityʳ b))
    (λ (a , b) (c , d) (f , g) → cong₂ _,_ (ℕP.+-assoc a c f) (ℕP.+-assoc b d g))

  cutC : (ℕ → Bool) → CStep ℕ ℕ
  cutC p = tally , λ x → 1 , (if p x then just x else nothing)
    where tally : Obs ℕ
          tally (w , nothing) = 0 , 0
          tally (w , just x)  = if p x then (w , 0) else (0 , w)
  weighC : ℕ → CStep ℕ ℕ
  weighC v = (λ _ → 0 , 0) , λ x → v , just x

  cut-weigh weigh-cut : CStep ℕ ℕ
  cut-weigh = cutC (λ _ → true) ⊙ weighC 2
  weigh-cut = weighC 2 ⊙ cutC (λ _ → true)
  ex₁ : proj₁ cut-weigh (3 , just 0) ≡ (3 , 0)
  ex₁ = refl
  ex₂ : proj₁ weigh-cut (3 , just 0) ≡ (6 , 0)
  ex₂ = refl
  ex₃ : proj₁ (weighC 2 ⊙ cutC (λ _ → false)) (3 , just 0) ≡ (0 , 6)
  ex₃ = refl

-- One key of a left-biased HashMap: joining is not multiplying.
_<>_ : Maybe ℕ → Maybe ℕ → Maybe ℕ
just a  <> _ = just a
nothing <> b = b
runSF : Maybe ℕ → ℕ
runSF (just a) = a
runSF nothing  = 1
left-biased : ¬ (∀ s t → runSF (s <> t) ≡ runSF s * runSF t)
left-biased h with h (just 2) (just 3)
... | ()

------------------------------------------------------------------------
-- 6. Folds are functions out of the sample (T = List)
------------------------------------------------------------------------
record Fold (A B : Set) : Set₁ where
  field
    R     : Set
    e     : R
    _⊕_   : R → R → R
    lid   : ∀ a → e ⊕ a ≡ a
    rid   : ∀ a → a ⊕ e ≡ a
    assoc : ∀ a b c → (a ⊕ b) ⊕ c ≡ a ⊕ (b ⊕ c)
    inj   : A → R
    out   : R → B
  reduce : List A → R
  reduce = foldr (λ x r → inj x ⊕ r) e
  run : List A → B
  run = out ∘ reduce

  reduce-++ : ∀ xs ys → reduce (xs ++ ys) ≡ reduce xs ⊕ reduce ys
  reduce-++ []       ys = sym (lid _)
  reduce-++ (x ∷ xs) ys = trans (cong (inj x ⊕_) (reduce-++ xs ys)) (sym (assoc _ _ _))

  -- Flattening is safe when the inner fold is a homomorphism into R.
  flat : ∀ xss → reduce (concat xss) ≡ foldr (λ xs r → reduce xs ⊕ r) e xss
  flat []         = refl
  flat (xs ∷ xss) = trans (reduce-++ xs _) (cong (reduce xs ⊕_) (flat xss))

open Fold

-- A homomorphism of states that respects both ends.
record _⇒_ (F G : Fold A X) : Set where
  field
    h     : R F → R G
    h-e   : h (e F) ≡ e G
    h-⊕   : ∀ a b → h (_⊕_ F a b) ≡ _⊕_ G (h a) (h b)
    h-inj : ∀ x → h (inj F x) ≡ inj G x
    h-out : ∀ r → out G (h r) ≡ out F r

-- Related folds are the same function,
⇒-run : {F G : Fold A X} → F ⇒ G → ∀ xs → run F xs ≡ run G xs
⇒-run {F = F} {G} m xs = trans (sym (h-out _)) (cong (out G) (go xs))
  where
    open _⇒_ m
    go : ∀ xs → h (reduce F xs) ≡ reduce G xs
    go []       = h-e
    go (x ∷ xs) = trans (h-⊕ _ _) (cong₂ (_⊕_ G) (h-inj x) (go xs))

-- every function is a fold,
free : (List A → X) → Fold A X
free f = record { R = List _ ; e = [] ; _⊕_ = _++_ ; lid = λ _ → refl ; rid = LP.++-identityʳ
                ; assoc = LP.++-assoc ; inj = _∷ [] ; out = f }

run-free : (f : List A → X) → ∀ xs → run (free f) xs ≡ f xs
run-free f xs = cong f (go xs)
  where go : ∀ xs → reduce (free f) xs ≡ xs
        go []       = refl
        go (x ∷ xs) = cong (x ∷_) (go xs)

-- and every fold is related to the free one on its own function.
canonical : (F : Fold A X) → free (run F) ⇒ F
canonical F = record { h = reduce F ; h-e = refl ; h-⊕ = reduce-++ F
                     ; h-inj = λ x → rid F _ ; h-out = λ _ → refl }

-- 7. Folds compose by nesting.
_⟫_ : (List X → Y) → (List Y → Z) → List (List X) → Z
(f ⟫ g) = g ∘ map f

⟫-assoc : (f : List X → Y) (g : List Y → Z) (h : List Z → C)
        → ∀ (xsss : List (List (List X))) → h (map (f ⟫ g) xsss) ≡ (map f ⟫ (g ⟫ h)) (map (λ x → x) xsss)
⟫-assoc f g h xs = cong h (trans (LP.map-∘ xs) (cong (map g ∘ map (map f)) (sym (LP.map-id xs))))

------------------------------------------------------------------------
-- 8. Σw²
------------------------------------------------------------------------
sum sumsq : List ℕ → ℕ
sum   = foldr _+_ 0
sumsq = sum ∘ map (λ y → y * y)

per-event : (sum ⟫ sumsq) ((1 ∷ 1 ∷ []) ∷ []) ≡ 4
per-event = refl
per-fill : sumsq (concat ((1 ∷ 1 ∷ []) ∷ [])) ≡ 2
per-fill = refl

-- Two bins, per event. Equal per-bin (y, y²), different variance once merged.
Bins : Set
Bins = ℕ × ℕ
perBin : List Bins → (ℕ × ℕ) × (ℕ × ℕ)
perBin es = (sum (map proj₁ es) , sumsq (map proj₁ es)) , (sum (map proj₂ es) , sumsq (map proj₂ es))
merged : List Bins → ℕ
merged = sumsq ∘ map (λ (a , b) → a + b)

one two : List Bins
one = (1 , 1) ∷ []
two = (1 , 0) ∷ (0 , 1) ∷ []

no-rebinning : ¬ (Σ ((ℕ × ℕ) × (ℕ × ℕ) → ℕ) λ r → ∀ es → r (perBin es) ≡ merged es)
no-rebinning (r , p) with trans (sym (p one)) (p two)
... | ()

-- With the cross term it works.
withCov : List Bins → ℕ × ℕ × ℕ
withCov es = sumsq (map proj₁ es) , sum (map (λ (a , b) → a * b) es) , sumsq (map proj₂ es)
cov-one : let (a , c , b) = withCov one in a + 2 * c + b ≡ merged one
cov-one = refl
cov-two : let (a , c , b) = withCov two in a + 2 * c + b ≡ merged two
cov-two = refl

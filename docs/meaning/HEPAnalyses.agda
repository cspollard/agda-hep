{-# OPTIONS --without-K --safe #-}

-- `FreeAnalyses` at the library's schemas, expressions and arrows.
module HEPAnalyses where

open import Algebra.Bundles using (CommutativeMonoid)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; map)
import Data.List.Properties as LP
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-refl; ↭-sym; ↭-trans)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties
  using (++-commutativeMonoid)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 1ℚ; _*_)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
open import Level using (0ℓ)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; ε; _◅_; _◅◅_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; isEquivalence)

open import Categories.Category.Core using (Category)
open import Categories.Category.Helper using (categoryHelper)
open import Categories.Functor.Core using (Functor)
open import Categories.Functor using (_∘F_)
open import Categories.NaturalTransformation.Core using (NaturalTransformation; ntHelper; _∘ᵥ_)

open import HEP.DSL.Types
open import HEP.DSL.Analysis using (Expr)
open import HEP.DSL.Arrow using (_⇒_)
open import HEP.DSL.Variations using (Universe)
open import HEP.Backend.Eval using (evalExpr)
open import HEP.Semantics.Arrow using (⟦_⟧⇒)
open import FreeAnalyses

private variable
  Γ Δ : Schema
  A B C : Set

------------------------------------------------------------------------
-- Generators and leaves
------------------------------------------------------------------------

data Gen : Schema → Schema → Set where
  keep   : Expr Γ bool → Gen Γ Γ
  weigh  : Expr Γ num → Gen Γ Γ
  arr    : Γ ⇒ Δ → Gen Γ Δ
  within : String → Gen Γ Γ                                      -- a channel
  over   : ∀ {fs} → Ref Γ (objs fs) → Gen Γ (inner fs Γ)          -- one object at a time

data Leaf (Γ : Schema) : Set where
  hist  : String → Axis → Expr Γ num → Leaf Γ
  -- The name is syntax, like that of a histogram, and not the printed cut.
  tally : String → Expr Γ bool → Leaf Γ

open Free Gen Leaf public

------------------------------------------------------------------------
-- 𝕂: what steps mean
------------------------------------------------------------------------

-- What a step writes: a channel path and a weight.
W : Set
W = List String × ℚ

_·_ : W → W → W
(p , v) · (q , w) = p ++ q , v * w

𝟏 : W
𝟏 = [] , 1ℚ

·-assoc : ∀ u v w → (u · v) · w ≡ u · (v · w)
·-assoc (p , x) (q , y) (r , z) = cong₂ _,_ (LP.++-assoc p q r) (ℚP.*-assoc x y z)
·-idˡ : ∀ w → 𝟏 · w ≡ w
·-idˡ (p , x) = cong (p ,_) (ℚP.*-identityˡ x)
·-idʳ : ∀ w → w · 𝟏 ≡ w
·-idʳ (p , x) = cong₂ _,_ (LP.++-identityʳ p) (ℚP.*-identityʳ x)

M : Set → Set
M A = List (W × A)

scale : W → M A → M A
scale w = map (λ (v , a) → w · v , a)

infixl 4 _>>=_
_>>=_ : M A → (A → M B) → M B
[]            >>= f = []
((w , a) ∷ m) >>= f = scale w (f a) ++ (m >>= f)

scale-++ : ∀ w (m n : M A) → scale w (m ++ n) ≡ scale w m ++ scale w n
scale-++ w = LP.map-++ _

scale-scale : ∀ u v (m : M A) → scale u (scale v m) ≡ scale (u · v) m
scale-scale u v []            = refl
scale-scale u v ((w , a) ∷ m) = cong₂ _∷_ (cong (_, a) (sym (·-assoc u v w))) (scale-scale u v m)

scale-𝟏 : (m : M A) → scale 𝟏 m ≡ m
scale-𝟏 []            = refl
scale-𝟏 ((w , a) ∷ m) = cong₂ _∷_ (cong (_, a) (·-idˡ w)) (scale-𝟏 m)

>>=-++ : (m n : M A) (f : A → M B) → (m ++ n >>= f) ≡ (m >>= f) ++ (n >>= f)
>>=-++ []            n f = refl
>>=-++ ((w , a) ∷ m) n f = trans (cong (scale w (f a) ++_) (>>=-++ m n f))
                                 (sym (LP.++-assoc (scale w (f a)) (m >>= f) _))

scale->>= : ∀ w (m : M A) (f : A → M B) → (scale w m >>= f) ≡ scale w (m >>= f)
scale->>= w []            f = refl
scale->>= w ((v , a) ∷ m) f =
  trans (cong₂ _++_ (sym (scale-scale w v (f a))) (scale->>= w m f))
        (sym (scale-++ w (scale v (f a)) (m >>= f)))

>>=-idʳ : (m : M A) → (m >>= λ a → (𝟏 , a) ∷ []) ≡ m
>>=-idʳ []            = refl
>>=-idʳ ((w , a) ∷ m) = cong₂ _∷_ (cong (_, a) (·-idʳ w)) (>>=-idʳ m)

>>=-idˡ : (a : A) (f : A → M B) → ((𝟏 , a) ∷ [] >>= f) ≡ f a
>>=-idˡ a f = trans (LP.++-identityʳ _) (scale-𝟏 (f a))

>>=-assoc : (m : M A) (f : A → M B) (g : B → M C)
          → (m >>= f >>= g) ≡ (m >>= λ a → f a >>= g)
>>=-assoc []            f g = refl
>>=-assoc ((w , a) ∷ m) f g =
  trans (>>=-++ (scale w (f a)) (m >>= f) g)
        (cong₂ _++_ (scale->>= w (f a) g) (>>=-assoc m f g))

>>=-cong : {m n : M A} {f g : A → M B} → m ≡ n → (∀ a → f a ≡ g a) → (m >>= f) ≡ (n >>= g)
>>=-cong {m = m} refl q = go m
  where
    go : ∀ m → (m >>= _) ≡ (m >>= _)
    go []            = refl
    go ((w , a) ∷ m) = cong₂ _++_ (cong (scale w) (q a)) (go m)

𝕂 : Category 0ℓ 0ℓ 0ℓ
𝕂 = categoryHelper record
  { Obj = Schema ; _⇒_ = λ Γ Δ → Universe → Row Γ → M (Row Δ)
  ; _≈_ = λ f g → ∀ u r → f u r ≡ g u r
  ; id = λ _ r → (𝟏 , r) ∷ []
  ; _∘_ = λ g f u r → f u r >>= g u
  ; assoc = λ {_} {_} {_} {_} {f} {g} {h} u r → sym (>>=-assoc (f u r) (g u) (h u))
  ; identityˡ = λ {_} {_} {f} u r → >>=-idʳ (f u r)
  ; identityʳ = λ {_} {_} {f} u r → >>=-idˡ r (f u)
  ; equiv = record { refl = λ _ _ → refl ; sym = λ p u r → sym (p u r)
                   ; trans = λ p q u r → trans (p u r) (q u r) }
  ; ∘-resp-≈ = λ p q u r → >>=-cong (q u r) (p u) }

gen : Gen Γ Δ → Universe → Row Γ → M (Row Δ)
gen (keep c)   u r = if evalExpr u r c then (𝟏 , r) ∷ [] else []
gen (weigh w)  u r = (([] , evalExpr u r w) , r) ∷ []
gen (arr f)    u r = (𝟏 , ⟦ f ⟧⇒ u r) ∷ []
gen (within s) u r = ((s ∷ [] , 1ℚ) , r) ∷ []
gen (over {fs = fs} c) u r = map (λ o → 𝟏 , innerRow {fs} o r) (lookupRow r c)

steps : Star Gen Γ Δ → Universe → Row Γ → M (Row Δ)
steps ε       u r = (𝟏 , r) ∷ []
steps (g ◅ k) u r = gen g u r >>= steps k u

-- The meaning of steps is a functor.
𝕄 : Functor 𝕊 𝕂
𝕄 = record
  { F₀ = λ Γ → Γ ; F₁ = steps ; identity = λ _ _ → refl
  ; homomorphism = λ {_} {_} {_} {k} {l} → comp k l
  ; F-resp-≈ = λ { refl _ _ → refl } }
  where
    comp : ∀ {Θ} (k : Star Gen Γ Δ) (l : Star Gen Δ Θ) → ∀ u r
         → steps (k ◅◅ l) u r ≡ (steps k u r >>= steps l u)
    comp ε       l u r = sym (>>=-idˡ r (steps l u))
    comp (g ◅ k) l u r = trans (>>=-cong {m = gen g u r} refl (comp k l u))
                               (sym (>>=-assoc (gen g u r) (steps k u) (steps l u)))

------------------------------------------------------------------------
-- Outputs: a presheaf on 𝕂 for each commutative monoid
------------------------------------------------------------------------

module Output (X : CommutativeMonoid 0ℓ 0ℓ) where
  private module X = CommutativeMonoid X
  open X using (_∙_; _≈_)
  open import Algebra.Properties.CommutativeSemigroup X.commutativeSemigroup using (interchange)

  Obs : Schema → Set
  Obs Γ = Universe → W → Row Γ → X.Carrier

  add : (W → A → X.Carrier) → W → M A → X.Carrier
  add o w []            = X.ε
  add o w ((v , a) ∷ m) = o (w · v) a ∙ add o w m

  add-cong : {o o′ : W → A → X.Carrier} → (∀ w a → o w a ≈ o′ w a) → ∀ w m → add o w m ≈ add o′ w m
  add-cong p w []            = X.refl
  add-cong p w ((v , a) ∷ m) = X.∙-cong (p _ a) (add-cong p w m)

  add-ε : ∀ w (m : M A) → add (λ _ _ → X.ε) w m ≈ X.ε
  add-ε w []      = X.refl
  add-ε w (_ ∷ m) = X.trans (X.identityˡ _) (add-ε w m)

  -- Here commutativity is needed: a loop over a sum is the sum of the loops.
  add-∙ : (o o′ : W → A → X.Carrier) → ∀ w m
        → add (λ v a → o v a ∙ o′ v a) w m ≈ add o w m ∙ add o′ w m
  add-∙ o o′ w []            = X.sym (X.identityˡ _)
  add-∙ o o′ w ((v , a) ∷ m) = X.trans (X.∙-congˡ (add-∙ o o′ w m)) (interchange _ _ _ _)

  add-++ : (o : W → A → X.Carrier) → ∀ w m n → add o w (m ++ n) ≈ add o w m ∙ add o w n
  add-++ o w []      n = X.sym (X.identityˡ _)
  add-++ o w (_ ∷ m) n = X.trans (X.∙-congˡ (add-++ o w m n)) (X.sym (X.assoc _ _ _))

  add-scale : (o : W → A → X.Carrier) → ∀ w v m → add o w (scale v m) ≈ add o (w · v) m
  add-scale o w v []            = X.refl
  add-scale o w v ((x , a) ∷ m) =
    X.∙-cong (X.reflexive (cong (λ z → o z a) (sym (·-assoc w v x)))) (add-scale o w v m)

  add->>= : (o : W → B → X.Carrier) (f : A → M B) → ∀ w m
          → add o w (m >>= f) ≈ add (λ v a → add o v (f a)) w m
  add->>= o f w []            = X.refl
  add->>= o f w ((v , a) ∷ m) =
    X.trans (add-++ o w (scale v (f a)) (m >>= f))
            (X.∙-cong (add-scale o w v (f a)) (add->>= o f w m))

  add-one : (o : W → A → X.Carrier) → ∀ w a → add o w ((𝟏 , a) ∷ []) ≈ o w a
  add-one o w a = X.trans (X.identityʳ _) (X.reflexive (cong (λ z → o z a) (·-idʳ w)))

  observations : Schema → CommutativeMonoid 0ℓ 0ℓ
  observations Γ = record
    { Carrier = Obs Γ ; _≈_ = λ o p → ∀ u w r → o u w r ≈ p u w r
    ; _∙_ = λ o p u w r → o u w r ∙ p u w r ; ε = λ _ _ _ → X.ε
    ; isCommutativeMonoid = record
      { isMonoid = record
        { isSemigroup = record
          { isMagma = record
            { isEquivalence = record { refl = λ _ _ _ → X.refl ; sym = λ p u w r → X.sym (p u w r)
                                     ; trans = λ p q u w r → X.trans (p u w r) (q u w r) }
            ; ∙-cong = λ p q u w r → X.∙-cong (p u w r) (q u w r) }
          ; assoc = λ _ _ _ _ _ _ → X.assoc _ _ _ }
        ; identity = (λ _ _ _ _ → X.identityˡ _) , (λ _ _ _ _ → X.identityʳ _) }
      ; comm = λ _ _ _ _ _ → X.comm _ _ } }

  𝕆 : Functor (Category.op 𝕂) CMon
  𝕆 = record
    { F₀ = observations
    ; F₁ = λ k → record
        { fun = λ o u w r → add (o u) w (k u r)
        ; resp = λ p u w r → add-cong (p u) w (k u r)
        ; ε-homo = λ u w r → add-ε w (k u r)
        ; ∙-homo = λ o p u w r → add-∙ (o u) (p u) w (k u r) }
    ; identity = λ o u w r → add-one (o u) w r
    ; homomorphism = λ {_} {_} {_} {f} {g} o u w r → add->>= (o u) (f u) w (g u r)
    ; F-resp-≈ = λ p o u w r → X.reflexive (cong (add (o u) w) (p u r)) }

  -- The same, on syntactic steps.
  outputs : Functor (Category.op 𝕊) CMon
  outputs = 𝕆 ∘F Functor.op 𝕄

-- An output of an output: a homomorphism acts on observations, naturally.
module Post {X Y : CommutativeMonoid 0ℓ 0ℓ} (h : Hom X Y) where
  private module Y = CommutativeMonoid Y
          module OX = Output X
          module OY = Output Y

  add-post : (o : W → A → CM.Carrier X) → ∀ w m
           → fun h (OX.add o w m) Y.≈ OY.add (λ v a → fun h (o v a)) w m
  add-post o w []            = ε-homo h
  add-post o w ((v , a) ∷ m) = Y.trans (∙-homo h _ _) (Y.∙-congˡ (add-post o w m))

  post : NaturalTransformation OX.outputs OY.outputs
  post = ntHelper record
    { η = λ Γ → record { fun = λ o u w r → fun h (o u w r) ; resp = λ p u w r → resp h (p u w r)
                       ; ε-homo = λ _ _ _ → ε-homo h ; ∙-homo = λ _ _ _ _ _ → ∙-homo h _ _ }
    ; commute = λ k o u w r → add-post (o u) w (steps k u r) }

------------------------------------------------------------------------
-- The meaning: bags of records
------------------------------------------------------------------------

-- A record holds values, never expressions.
data Record : Set where
  filled : List String → String → Axis → (value weight : ℚ) → Record
  ticked : List String → String → (passed : Bool) → (weight : ℚ) → Record

Bag : CommutativeMonoid 0ℓ 0ℓ
Bag = ++-commutativeMonoid {A = Record}

record′ : Leaf Γ → Universe → W → Row Γ → List Record
record′ (hist n x e)  u (p , w) r = filled p n x (evalExpr u r e) w ∷ []
record′ (tally n c)   u (p , w) r = ticked p n (evalExpr u r c) w ∷ []

open Output Bag using (outputs)
module Mean = Extend outputs record′

mean : Analysis Γ → Universe → W → Row Γ → List Record
mean = Mean.⟦_⟧

-- Transport along an arrow, for free.
transport : (f : Γ ⇒ Δ) (a : Analysis Δ) → ∀ u w r
          → mean (act (arr f) a) u w r ↭ mean a u w (⟦ f ⟧⇒ u r)
transport f a u w r = Output.add-one Bag (mean a u) w (⟦ f ⟧⇒ u r)

-- Every output that is a homomorphism of bags of records is determined by the
-- records of the leaves: it is `mean`, then the homomorphism.
module Image {X : CommutativeMonoid 0ℓ 0ℓ} (h : Hom Bag X) where
  private module X = CommutativeMonoid X
  module E = Extend (Output.outputs X) (λ l u w r → fun h (record′ l u w r))

  image : (a : Analysis Γ) → ∀ u w r → fun h (mean a u w r) X.≈ E.⟦ a ⟧ u w r
  image = E.unique (Post.post h ∘ᵥ Mean.meaning)
                   (λ _ _ _ _ → X.refl)

{-# OPTIONS --without-K --safe #-}

-- Steps: what is done to an event before it is observed (`docs/Categories.md`
-- §2.2, §2.6). The steps from `Γ` to `Δ` are the chains of generators
-- (`HEP.DSL.Generators`), the maps of the free category on them, and `via k a`,
-- the analysis `a` after the step `k`, is their action on analyses
-- (`HEP.Category.FreePresheaf`). So `⨾` is concatenation, and the laws of
-- composition and action are equalities of syntax.
--
-- A counted step (`Counted`) may also record cutflow rows on the way, so it is
-- not a step. `applyᶜ k a` is the analysis `a` after it, with its records
-- beside it. It is made of cuts, weights and arrows, the generators that give
-- at most one row and name no channel: those of a `Plain` step.
--
-- `HEP.Semantics.Step` has the laws that need the meaning.
module HEP.DSL.Step where

open import Data.Empty using (⊥; ⊥-elim-irr)
open import Data.List.Base using (_∷_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.String.Base using (String)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_; _◅◅_)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive.Properties
  using (◅◅-assoc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Analysis public using (along)
open import HEP.DSL.Generators
open import HEP.DSL.Show using (showExpr)
open import HEP.DSL.Arrow
open FreeAnalyses using (_⇒ˢ_; actˢ; actˢ-◅◅; act)

private variable
  Γ Δ Θ Λ : Schema
  τ       : BTy

------------------------------------------------------------------------
-- Steps
------------------------------------------------------------------------

Step : Schema → Schema → Set
Step = _⇒ˢ_

pattern idˢ = ε

infixr 5 _⨾_

_⨾_ : Step Γ Δ → Step Δ Θ → Step Γ Θ
_⨾_ = _◅◅_

-- The cut, the weight and the arrow, to compose with `⨾`: `where`, `weigh` and
-- `arr` of `docs/Categories.md` §3.
whereˢ : Expr Γ bool → Step Γ Γ
whereˢ c = keepᵍ c ◅ ε

weighˢ : ℕ → Expr Γ num → Step Γ Γ
weighˢ s w = weighᵍ s w ◅ ε

arrˢ : Γ ⇒ Δ → Step Γ Δ
arrˢ f = arrᵍ f ◅ ε

-- One more scalar column, under a name that may hide an old one.
letˢ : (n : String) → Expr Γ τ → Step Γ (n ∶ τ ∷ Γ)
letˢ n e = arrˢ (e ∷ᵉ idᵃ)

-- The analysis after a step.
via : Step Γ Δ → Analysis Δ → Analysis Γ
via = actˢ

⨾-identityˡ : (k : Step Γ Δ) → idˢ ⨾ k ≡ k
⨾-identityˡ k = refl

⨾-identityʳ : (k : Step Γ Δ) → k ⨾ idˢ ≡ k
⨾-identityʳ idˢ     = refl
⨾-identityʳ (g ◅ k) = cong (g ◅_) (⨾-identityʳ k)

⨾-assoc : (k : Step Γ Δ) (l : Step Δ Θ) (m : Step Θ Λ) → (k ⨾ l) ⨾ m ≡ k ⨾ (l ⨾ m)
⨾-assoc = ◅◅-assoc

-- `via` is a (contravariant) action of steps on analyses.
via-id : (a : Analysis Γ) → via idˢ a ≡ a
via-id a = refl

via-⨾ : (k : Step Γ Δ) (l : Step Δ Θ) (a : Analysis Θ) → via (k ⨾ l) a ≡ via k (via l a)
via-⨾ = actˢ-◅◅

------------------------------------------------------------------------
-- Plain steps
------------------------------------------------------------------------

-- A step of cuts, weights and arrows. For a concrete step the proof computes to
-- `tt`s, and is found by itself.
PlainGen : Gen Γ Δ → Set
PlainGen (withinᵍ _) = ⊥
PlainGen (keepᵍ _)   = ⊤
PlainGen (weighᵍ _ _) = ⊤
PlainGen (arrᵍ _)    = ⊤
PlainGen (eachᵍ _ _) = ⊥
PlainGen (bindᵍ _)   = ⊥

Plain : Step Γ Δ → Set
Plain idˢ     = ⊤
Plain (g ◅ k) = PlainGen g × Plain k

Plain-⨾ : (k : Step Γ Δ) (l : Step Δ Θ) → Plain k → Plain l → Plain (k ⨾ l)
Plain-⨾ idˢ     l p       q = q
Plain-⨾ (g ◅ k) l (x , p) q = x , Plain-⨾ k l p q

------------------------------------------------------------------------
-- Counted steps
------------------------------------------------------------------------

-- A sequence of generators, the plain ones and `countᶜ`.
data Counted : Schema → Schema → Set where
  idᶜ    : Counted Γ Γ
  keepᶜ  : Expr Γ bool → Counted Γ Δ → Counted Γ Δ
  weighᶜ : ℕ → Expr Γ num → Counted Γ Δ → Counted Γ Δ
  -- A row in the cutflow. It selects nothing by itself.
  countᶜ : String → Expr Γ bool → Counted Γ Δ → Counted Γ Δ
  arrᶜ   : Γ ⇒ Δ → Counted Δ Θ → Counted Γ Θ

infixr 5 _⨾ᶜ_

_⨾ᶜ_ : Counted Γ Δ → Counted Δ Θ → Counted Γ Θ
idᶜ          ⨾ᶜ l = l
keepᶜ c k    ⨾ᶜ l = keepᶜ c (k ⨾ᶜ l)
weighᶜ s w k ⨾ᶜ l = weighᶜ s w (k ⨾ᶜ l)
countᶜ n c k ⨾ᶜ l = countᶜ n c (k ⨾ᶜ l)
arrᶜ f k     ⨾ᶜ l = arrᶜ f (k ⨾ᶜ l)

-- What a counted step does to the event: its cuts, weights and arrows.
stepOf : Counted Γ Δ → Step Γ Δ
stepOf idᶜ            = idˢ
stepOf (keepᶜ c k)    = whereˢ c ⨾ stepOf k
stepOf (weighᶜ s w k) = weighˢ s w ⨾ stepOf k
stepOf (countᶜ _ _ k) = stepOf k
stepOf (arrᶜ f k)     = arrˢ f ⨾ stepOf k

stepOf-⨾ : (k : Counted Γ Δ) (l : Counted Δ Θ) → stepOf (k ⨾ᶜ l) ≡ stepOf k ⨾ stepOf l
stepOf-⨾ idᶜ            l = refl
stepOf-⨾ (keepᶜ c k)    l = cong (keepᵍ c ◅_) (stepOf-⨾ k l)
stepOf-⨾ (weighᶜ s w k) l = cong (weighᵍ s w ◅_) (stepOf-⨾ k l)
stepOf-⨾ (countᶜ _ _ k) l = stepOf-⨾ k l
stepOf-⨾ (arrᶜ f k)     l = cong (arrᵍ f ◅_) (stepOf-⨾ k l)

-- A plain step, as a counted step that records nothing.
plain : (k : Step Γ Δ) .{_ : Plain k} → Counted Γ Δ
plain idˢ                    = idᶜ
plain (keepᵍ c ◅ k) {p}      = keepᶜ c (plain k {proj₂ p})
plain (weighᵍ s w ◅ k) {p}   = weighᶜ s w (plain k {proj₂ p})
plain (arrᵍ f ◅ k) {p}       = arrᶜ f (plain k {proj₂ p})
plain (withinᵍ _ ◅ _) {p}    = ⊥-elim-irr (proj₁ p)
plain (eachᵍ _ _ ◅ _) {p}    = ⊥-elim-irr (proj₁ p)
plain (bindᵍ _ ◅ _) {p}      = ⊥-elim-irr (proj₁ p)

-- One cutflow row, named or printed.
countAs : String → Expr Γ bool → Counted Γ Γ
countAs n c = countᶜ n c idᶜ

count : Expr Γ bool → Counted Γ Γ
count c = countAs (showExpr c) c

-- A cut that is counted: the step form of `when`.
cutAs : String → Expr Γ bool → Counted Γ Γ
cutAs n c = countᶜ n c (keepᶜ c idᶜ)

cut : Expr Γ bool → Counted Γ Γ
cut c = cutAs (showExpr c) c

applyᶜ : Counted Γ Δ → Analysis Δ → Analysis Γ
applyᶜ idᶜ            a = a
applyᶜ (keepᶜ c k)    a = guard c (applyᶜ k a)
applyᶜ (weighᶜ s w k) a = withSF s w (applyᶜ k a)
applyᶜ (countᶜ n c k) a = tally n c ∥ applyᶜ k a
applyᶜ (arrᶜ f k)     a = along f (applyᶜ k a)

⨾ᶜ-identityˡ : (k : Counted Γ Δ) → idᶜ ⨾ᶜ k ≡ k
⨾ᶜ-identityˡ k = refl

⨾ᶜ-identityʳ : (k : Counted Γ Δ) → k ⨾ᶜ idᶜ ≡ k
⨾ᶜ-identityʳ idᶜ            = refl
⨾ᶜ-identityʳ (keepᶜ c k)    = cong (keepᶜ c) (⨾ᶜ-identityʳ k)
⨾ᶜ-identityʳ (weighᶜ s w k) = cong (weighᶜ s w) (⨾ᶜ-identityʳ k)
⨾ᶜ-identityʳ (countᶜ n c k) = cong (countᶜ n c) (⨾ᶜ-identityʳ k)
⨾ᶜ-identityʳ (arrᶜ f k)     = cong (arrᶜ f) (⨾ᶜ-identityʳ k)

⨾ᶜ-assoc : (k : Counted Γ Δ) (l : Counted Δ Θ) (m : Counted Θ Λ)
         → (k ⨾ᶜ l) ⨾ᶜ m ≡ k ⨾ᶜ (l ⨾ᶜ m)
⨾ᶜ-assoc idᶜ            l m = refl
⨾ᶜ-assoc (keepᶜ c k)    l m = cong (keepᶜ c) (⨾ᶜ-assoc k l m)
⨾ᶜ-assoc (weighᶜ s w k) l m = cong (weighᶜ s w) (⨾ᶜ-assoc k l m)
⨾ᶜ-assoc (countᶜ n c k) l m = cong (countᶜ n c) (⨾ᶜ-assoc k l m)
⨾ᶜ-assoc (arrᶜ f k)     l m = cong (arrᶜ f) (⨾ᶜ-assoc k l m)

applyᶜ-id : (a : Analysis Γ) → applyᶜ idᶜ a ≡ a
applyᶜ-id a = refl

applyᶜ-⨾ : (k : Counted Γ Δ) (l : Counted Δ Θ) (a : Analysis Θ)
         → applyᶜ (k ⨾ᶜ l) a ≡ applyᶜ k (applyᶜ l a)
applyᶜ-⨾ idᶜ            l a = refl
applyᶜ-⨾ (keepᶜ c k)    l a = cong (guard c) (applyᶜ-⨾ k l a)
applyᶜ-⨾ (weighᶜ s w k) l a = cong (withSF s w) (applyᶜ-⨾ k l a)
applyᶜ-⨾ (countᶜ n c k) l a = cong (tally n c ∥_) (applyᶜ-⨾ k l a)
applyᶜ-⨾ (arrᶜ f k)     l a = cong (along f) (applyᶜ-⨾ k l a)

-- `plain` respects composition and application.
plain-⨾ : (k : Step Γ Δ) (l : Step Δ Θ) (p : Plain k) (q : Plain l)
        → plain (k ⨾ l) {Plain-⨾ k l p q} ≡ plain k {p} ⨾ᶜ plain l {q}
plain-⨾ idˢ              l p       q = refl
plain-⨾ (keepᵍ c ◅ k)    l (_ , p) q = cong (keepᶜ c) (plain-⨾ k l p q)
plain-⨾ (weighᵍ s w ◅ k) l (_ , p) q = cong (weighᶜ s w) (plain-⨾ k l p q)
plain-⨾ (arrᵍ f ◅ k)     l (_ , p) q = cong (arrᶜ f) (plain-⨾ k l p q)

applyᶜ-plain : (k : Step Γ Δ) (p : Plain k) (a : Analysis Δ) → applyᶜ (plain k {p}) a ≡ via k a
applyᶜ-plain idˢ              p       a = refl
applyᶜ-plain (keepᵍ c ◅ k)    (_ , p) a = cong (guard c) (applyᶜ-plain k p a)
applyᶜ-plain (weighᵍ s w ◅ k) (_ , p) a = cong (withSF s w) (applyᶜ-plain k p a)
applyᶜ-plain (arrᵍ f ◅ k)     (_ , p) a = cong (along f) (applyᶜ-plain k p a)

------------------------------------------------------------------------
-- The notation of analyses, as steps
------------------------------------------------------------------------

guard-via : (c : Expr Γ bool) (a : Analysis Γ) → guard c a ≡ via (whereˢ c) a
guard-via c a = refl

withSF-via : ∀ s (w : Expr Γ num) a → withSF s w a ≡ via (weighˢ s w) a
withSF-via s w a = refl

along-via : (f : Γ ⇒ Δ) (a : Analysis Δ) → along f a ≡ via (arrˢ f) a
along-via f a = refl

when-apply : (c : Expr Γ bool) (a : Analysis Γ) → when c a ≡ applyᶜ (cut c) a
when-apply c a = refl

branch-apply : (c : Expr Γ bool) (t f : Analysis Γ)
             → branch c t f ≡ applyᶜ (count c) (via (whereˢ c) t ∥ via (whereˢ (notB c)) f)
branch-apply c t f = refl

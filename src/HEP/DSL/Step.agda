{-# OPTIONS --without-K --safe #-}

-- Steps: what is done to an event before it is observed (`docs/Categories.md`
-- §2.2, §2.6). The steps from `Γ` to `Δ` are the chains of generators
-- (`HEP.DSL.Generators`), the maps of the free category on them, and `via k a`,
-- the analysis `a` after the step `k`, is their action on analyses
-- (`HEP.Category.FreePresheaf`). So `⨾` is concatenation, and the laws of
-- composition and action are equalities of syntax.
--
-- A pipeline (`Pipeline`) may also record on the way, a cutflow row or any other
-- analysis, so it is not a step. It is a chain of generators and records, and
-- `applyᶜ k a` is the analysis `a` after it, with each record beside what
-- follows it. So it means a pair: what it records, and its step (`stepOf`).
-- The `do`-notation of `HEP.DSL.Surface` builds pipelines.
--
-- `HEP.Semantics.Step` has the laws that need the meaning.
module HEP.DSL.Step where

open import Data.Empty using (⊥; ⊥-elim-irr)
open import Data.Bool.Base using (Bool; true; false; T)
open import Data.List.Base using (_∷_)
open import Data.Maybe.Base using (just; nothing; is-just)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.String.Base using (String)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_; _◅◅_)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive.Properties
  using (◅◅-assoc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong)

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
PlainGen g = T (is-just (plain? g))

-- What a plain generator is: a cut, a weight or an arrow (`plain?`).
plainly : (g : Gen Γ Δ) → .(PlainGen g) → Plainly g
plainly g p with plain? g
... | just v  = v
... | nothing = ⊥-elim-irr p

Plain : Step Γ Δ → Set
Plain idˢ     = ⊤
Plain (g ◅ k) = PlainGen g × Plain k

Plain-⨾ : (k : Step Γ Δ) (l : Step Δ Θ) → Plain k → Plain l → Plain (k ⨾ l)
Plain-⨾ idˢ     l p       q = q
Plain-⨾ (g ◅ k) l (x , p) q = x , Plain-⨾ k l p q

------------------------------------------------------------------------
-- Pipelines
------------------------------------------------------------------------

-- A sequence of generators and records.
data Pipeline : Schema → Schema → Set where
  idᶜ     : Pipeline Γ Γ
  genᶜ    : Gen Γ Δ → Pipeline Δ Θ → Pipeline Γ Θ
  -- An analysis beside what follows.
  recordᶜ : Analysis Γ → Pipeline Γ Δ → Pipeline Γ Δ

pattern keepᶜ c k    = genᶜ (keepᵍ c) k
pattern weighᶜ s w k = genᶜ (weighᵍ s w) k
pattern arrᶜ f k     = genᶜ (arrᵍ f) k
-- A row in the cutflow. It selects nothing by itself.
pattern countᶜ n c k = recordᶜ (tally n c) k

infixr 5 _⨾ᶜ_

_⨾ᶜ_ : Pipeline Γ Δ → Pipeline Δ Θ → Pipeline Γ Θ
idᶜ         ⨾ᶜ l = l
genᶜ g k    ⨾ᶜ l = genᶜ g (k ⨾ᶜ l)
recordᶜ r k ⨾ᶜ l = recordᶜ r (k ⨾ᶜ l)

-- What a pipeline does to the event: its generators.
stepOf : Pipeline Γ Δ → Step Γ Δ
stepOf idᶜ           = idˢ
stepOf (genᶜ g k)    = g ◅ stepOf k
stepOf (recordᶜ _ k) = stepOf k

stepOf-⨾ : (k : Pipeline Γ Δ) (l : Pipeline Δ Θ) → stepOf (k ⨾ᶜ l) ≡ stepOf k ⨾ stepOf l
stepOf-⨾ idᶜ           l = refl
stepOf-⨾ (genᶜ g k)    l = cong (g ◅_) (stepOf-⨾ k l)
stepOf-⨾ (recordᶜ _ k) l = stepOf-⨾ k l

-- A step, as a pipeline that records nothing.
plain : Step Γ Δ → Pipeline Γ Δ
plain idˢ     = idᶜ
plain (g ◅ k) = genᶜ g (plain k)

stepOf-plain : (k : Step Γ Δ) → stepOf (plain k) ≡ k
stepOf-plain idˢ     = refl
stepOf-plain (g ◅ k) = cong (g ◅_) (stepOf-plain k)

-- No generator of it repeats a row (`kindᵍ`). For a concrete pipeline the proof
-- computes to `tt`s, and is found by itself.
atMostOne : Kind Γ Δ → Bool
atMostOne (filters _) = true
atMostOne maps        = true
atMostOne repeats     = false

OnceGen : Gen Γ Δ → Set
OnceGen g = T (atMostOne (kindᵍ g))

Once : Pipeline Γ Δ → Set
Once idᶜ           = ⊤
Once (genᶜ g k)    = OnceGen g × Once k
Once (recordᶜ _ k) = Once k

-- One cutflow row, named or printed.
countAs : String → Expr Γ bool → Pipeline Γ Γ
countAs n c = countᶜ n c idᶜ

count : Expr Γ bool → Pipeline Γ Γ
count c = countAs (showExpr c) c

-- A cut that is counted: the step form of `when`.
cutAs : String → Expr Γ bool → Pipeline Γ Γ
cutAs n c = countᶜ n c (keepᶜ c idᶜ)

cut : Expr Γ bool → Pipeline Γ Γ
cut c = cutAs (showExpr c) c

applyᶜ : Pipeline Γ Δ → Analysis Δ → Analysis Γ
applyᶜ idᶜ           a = a
applyᶜ (genᶜ g k)    a = act g (applyᶜ k a)
applyᶜ (recordᶜ r k) a = r ∥ applyᶜ k a

⨾ᶜ-identityˡ : (k : Pipeline Γ Δ) → idᶜ ⨾ᶜ k ≡ k
⨾ᶜ-identityˡ k = refl

⨾ᶜ-identityʳ : (k : Pipeline Γ Δ) → k ⨾ᶜ idᶜ ≡ k
⨾ᶜ-identityʳ idᶜ           = refl
⨾ᶜ-identityʳ (genᶜ g k)    = cong (genᶜ g) (⨾ᶜ-identityʳ k)
⨾ᶜ-identityʳ (recordᶜ r k) = cong (recordᶜ r) (⨾ᶜ-identityʳ k)

⨾ᶜ-assoc : (k : Pipeline Γ Δ) (l : Pipeline Δ Θ) (m : Pipeline Θ Λ)
         → (k ⨾ᶜ l) ⨾ᶜ m ≡ k ⨾ᶜ (l ⨾ᶜ m)
⨾ᶜ-assoc idᶜ           l m = refl
⨾ᶜ-assoc (genᶜ g k)    l m = cong (genᶜ g) (⨾ᶜ-assoc k l m)
⨾ᶜ-assoc (recordᶜ r k) l m = cong (recordᶜ r) (⨾ᶜ-assoc k l m)

applyᶜ-id : (a : Analysis Γ) → applyᶜ idᶜ a ≡ a
applyᶜ-id a = refl

applyᶜ-⨾ : (k : Pipeline Γ Δ) (l : Pipeline Δ Θ) (a : Analysis Θ)
         → applyᶜ (k ⨾ᶜ l) a ≡ applyᶜ k (applyᶜ l a)
applyᶜ-⨾ idᶜ           l a = refl
applyᶜ-⨾ (genᶜ g k)    l a = cong (act g) (applyᶜ-⨾ k l a)
applyᶜ-⨾ (recordᶜ r k) l a = cong (r ∥_) (applyᶜ-⨾ k l a)

-- `plain` respects composition and application.
plain-⨾ : (k : Step Γ Δ) (l : Step Δ Θ) → plain (k ⨾ l) ≡ plain k ⨾ᶜ plain l
plain-⨾ idˢ     l = refl
plain-⨾ (g ◅ k) l = cong (genᶜ g) (plain-⨾ k l)

applyᶜ-plain : (k : Step Γ Δ) (a : Analysis Δ) → applyᶜ (plain k) a ≡ via k a
applyᶜ-plain idˢ     a = refl
applyᶜ-plain (g ◅ k) a = cong (act g) (applyᶜ-plain k a)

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

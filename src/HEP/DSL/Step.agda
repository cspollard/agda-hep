{-# OPTIONS --without-K --safe #-}

-- Steps: what is done to an event before it is observed (`docs/Categories.md`
-- §2.2, §2.6). A step from `Γ` to `Δ` cuts, reweights and maps the event by an
-- arrow between schemas (`HEP.DSL.Arrow`), and what comes after it reads `Δ`.
-- Steps compose (`_⨾_`), and `via k a` is the analysis `a` after the step `k`.
--
-- A counted step (`Counted`) may also record cutflow rows on the way, so it is
-- not a step. `applyᶜ k a` is the analysis `a` after it, with its records
-- beside it.
--
-- Running over objects is not a step but `each`, on analyses. The laws here are
-- equalities of syntax, so they hold of fills, cutflows and compiled code.
-- `HEP.Semantics.Step` has the laws that need the meaning.
module HEP.DSL.Step where

open import Data.List.Base using (_∷_)
open import Data.Nat.Base using (ℕ)
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Show using (showExpr)
open import HEP.DSL.Rename using (renameᵃ; idʳ)
open import HEP.DSL.Arrow

private variable
  Γ Δ Θ Λ : Schema
  τ       : BTy

------------------------------------------------------------------------
-- Steps
------------------------------------------------------------------------

-- A step is a sequence of generators, so composition is associative on the
-- nose.
data Step : Schema → Schema → Set where
  idˢ   : Step Γ Γ
  -- A silent cut.
  keep  : Expr Γ bool → Step Γ Δ → Step Γ Δ
  -- A scale factor in slot `s`.
  weigh : ℕ → Expr Γ num → Step Γ Δ → Step Γ Δ
  -- A pure map between schemas.
  arr   : Γ ⇒ Δ → Step Δ Θ → Step Γ Θ

infixr 5 _⨾_

_⨾_ : Step Γ Δ → Step Δ Θ → Step Γ Θ
idˢ         ⨾ l = l
keep c k    ⨾ l = keep c (k ⨾ l)
weigh s w k ⨾ l = weigh s w (k ⨾ l)
arr f k     ⨾ l = arr f (k ⨾ l)

-- The single generators, to compose with `⨾`: `where` and `weigh` of
-- `docs/Categories.md` §3.
whereˢ : Expr Γ bool → Step Γ Γ
whereˢ c = keep c idˢ

weighˢ : ℕ → Expr Γ num → Step Γ Γ
weighˢ s w = weigh s w idˢ

arrˢ : Γ ⇒ Δ → Step Γ Δ
arrˢ f = arr f idˢ

-- One more scalar column, under a name that may hide an old one.
letˢ : (n : String) → Expr Γ τ → Step Γ (n ∶ τ ∷ Γ)
letˢ n e = arrˢ (e ∷ᵉ idᵃ)

-- What an arrow does to an analysis: bind its values, and read them.
along : (f : Γ ⇒ Δ) → Analysis Δ → Analysis Γ
along f a = bind (valuesOf f) (renameᵃ (columnsOf f) a)

-- The analysis after a step: each generator acts by its own constructor.
via : Step Γ Δ → Analysis Δ → Analysis Γ
via idˢ         a = a
via (keep c k)    a = guard c (via k a)
via (weigh s w k) a = withSF s w (via k a)
via (arr f k)     a = along f (via k a)

⨾-identityˡ : (k : Step Γ Δ) → idˢ ⨾ k ≡ k
⨾-identityˡ k = refl

⨾-identityʳ : (k : Step Γ Δ) → k ⨾ idˢ ≡ k
⨾-identityʳ idˢ           = refl
⨾-identityʳ (keep c k)    = cong (keep c) (⨾-identityʳ k)
⨾-identityʳ (weigh s w k) = cong (weigh s w) (⨾-identityʳ k)
⨾-identityʳ (arr f k)     = cong (arr f) (⨾-identityʳ k)

⨾-assoc : (k : Step Γ Δ) (l : Step Δ Θ) (m : Step Θ Λ) → (k ⨾ l) ⨾ m ≡ k ⨾ (l ⨾ m)
⨾-assoc idˢ           l m = refl
⨾-assoc (keep c k)    l m = cong (keep c) (⨾-assoc k l m)
⨾-assoc (weigh s w k) l m = cong (weigh s w) (⨾-assoc k l m)
⨾-assoc (arr f k)     l m = cong (arr f) (⨾-assoc k l m)

-- `via` is a (contravariant) action of steps on analyses.
via-id : (a : Analysis Γ) → via idˢ a ≡ a
via-id a = refl

via-⨾ : (k : Step Γ Δ) (l : Step Δ Θ) (a : Analysis Θ) → via (k ⨾ l) a ≡ via k (via l a)
via-⨾ idˢ           l a = refl
via-⨾ (keep c k)    l a = cong (guard c) (via-⨾ k l a)
via-⨾ (weigh s w k) l a = cong (withSF s w) (via-⨾ k l a)
via-⨾ (arr f k)     l a = cong (along f) (via-⨾ k l a)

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

-- A step, as a counted step that records nothing.
plain : Step Γ Δ → Counted Γ Δ
plain idˢ           = idᶜ
plain (keep c k)    = keepᶜ c (plain k)
plain (weigh s w k) = weighᶜ s w (plain k)
plain (arr f k)     = arrᶜ f (plain k)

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
plain-⨾ : (k : Step Γ Δ) (l : Step Δ Θ) → plain (k ⨾ l) ≡ plain k ⨾ᶜ plain l
plain-⨾ idˢ           l = refl
plain-⨾ (keep c k)    l = cong (keepᶜ c) (plain-⨾ k l)
plain-⨾ (weigh s w k) l = cong (weighᶜ s w) (plain-⨾ k l)
plain-⨾ (arr f k)     l = cong (arrᶜ f) (plain-⨾ k l)

applyᶜ-plain : (k : Step Γ Δ) (a : Analysis Δ) → applyᶜ (plain k) a ≡ via k a
applyᶜ-plain idˢ           a = refl
applyᶜ-plain (keep c k)    a = cong (guard c) (applyᶜ-plain k a)
applyᶜ-plain (weigh s w k) a = cong (withSF s w) (applyᶜ-plain k a)
applyᶜ-plain (arr f k)     a = cong (along f) (applyᶜ-plain k a)

------------------------------------------------------------------------
-- The constructors and combinators of `Analysis`, as steps
------------------------------------------------------------------------

guard-via : (c : Expr Γ bool) (a : Analysis Γ) → guard c a ≡ via (whereˢ c) a
guard-via c a = refl

withSF-via : ∀ s (w : Expr Γ num) a → withSF s w a ≡ via (weighˢ s w) a
withSF-via s w a = refl

bind-along : (f : Γ ⇒ Δ) (a : Analysis Δ) → along f a ≡ via (arrˢ f) a
bind-along f a = refl

when-apply : (c : Expr Γ bool) (a : Analysis Γ) → when c a ≡ applyᶜ (cut c) a
when-apply c a = refl

branch-apply : (c : Expr Γ bool) (t f : Analysis Γ)
             → branch c t f ≡ applyᶜ (count c) (via (whereˢ c) t ∥ via (whereˢ (notB c)) f)
branch-apply c t f = refl

{-# OPTIONS --without-K --safe #-}

-- Steps: what is done to an event before it is observed. A step from `Γ` to `Δ`
-- cuts, reweights and runs over objects, and what comes after it reads `Δ`.
-- Steps compose (`_⨾_`), and `via k a` is the analysis `a` after the step `k`.
-- `HEP.Semantics.Step` gives steps their meaning as arrows of `HEP.Category.Bag`.
--
-- See `docs/Categories.md`.
module HEP.DSL.Step where

open import Data.Bool.Base using (T)
open import Data.List.Base using () renaming (_++_ to _++ˡ_)
open import Data.Maybe.Base using (is-just)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (proj₁; proj₂)
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)

open import HEP.DSL.Types
open import HEP.DSL.Analysis

private variable
  Γ Δ Θ Λ : Schema

-- A step is a sequence of generators, so composition is associative on the
-- nose.
data Step : Schema → Schema → Set where
  idˢ   : Step Γ Γ
  -- A silent cut.
  keep  : Expr Γ bool → Step Γ Δ → Step Γ Δ
  -- A row in the cutflow. It selects nothing by itself.
  count : Expr Γ bool → Step Γ Δ → Step Γ Δ
  -- A scale factor in slot `k`.
  weigh : ℕ → Expr Γ num → Step Γ Δ → Step Γ Δ
  -- Once per object of a collection, with values computed once per event.
  enter : ∀ {fs vs} → Ref Γ (objs fs) → Exprs Γ vs
        → Step (inner fs (vars vs ++ˡ Γ)) Δ → Step Γ Δ

infixr 5 _⨾_

_⨾_ : Step Γ Δ → Step Δ Θ → Step Γ Θ
idˢ          ⨾ l = l
keep c k     ⨾ l = keep c (k ⨾ l)
count c k    ⨾ l = count c (k ⨾ l)
weigh s w k  ⨾ l = weigh s w (k ⨾ l)
enter c es k ⨾ l = enter c es (k ⨾ l)

-- The single generators, to compose with `⨾`.
select : Expr Γ bool → Step Γ Γ
select c = keep c idˢ

-- A cut that is counted: the step form of `when`.
cut : Expr Γ bool → Step Γ Γ
cut c = count c (keep c idˢ)

scaleBy : ℕ → Expr Γ num → Step Γ Γ
scaleBy s w = weigh s w idˢ

forObjects : (name : String) {p : T (is-just (findColl name Γ))}
           → Step Γ (inner (proj₁ (fromIsJust (findColl name Γ) p)) Γ)
forObjects {Γ} name {p} = enter (proj₂ (fromIsJust (findColl name Γ) p)) done idˢ

-- The analysis after a step: each generator acts by its own constructor.
via : Step Γ Δ → Analysis Δ → Analysis Γ
via idˢ          a = a
via (keep c k)    a = guard c (via k a)
via (count c k)   a = tally c ∥ via k a
via (weigh s w k) a = withSF s w (via k a)
via (enter c es k) a = each c es (via k a)

------------------------------------------------------------------------
-- Laws that hold of the syntax, so of fills, cutflows and compiled code
------------------------------------------------------------------------

⨾-identityʳ : (k : Step Γ Δ) → k ⨾ idˢ ≡ k
⨾-identityʳ idˢ            = refl
⨾-identityʳ (keep c k)     = cong (keep c) (⨾-identityʳ k)
⨾-identityʳ (count c k)    = cong (count c) (⨾-identityʳ k)
⨾-identityʳ (weigh s w k)  = cong (weigh s w) (⨾-identityʳ k)
⨾-identityʳ (enter c es k) = cong (enter c es) (⨾-identityʳ k)

⨾-assoc : (k : Step Γ Δ) (l : Step Δ Θ) (m : Step Θ Λ) → (k ⨾ l) ⨾ m ≡ k ⨾ (l ⨾ m)
⨾-assoc idˢ            l m = refl
⨾-assoc (keep c k)     l m = cong (keep c) (⨾-assoc k l m)
⨾-assoc (count c k)    l m = cong (count c) (⨾-assoc k l m)
⨾-assoc (weigh s w k)  l m = cong (weigh s w) (⨾-assoc k l m)
⨾-assoc (enter c es k) l m = cong (enter c es) (⨾-assoc k l m)

-- `via` is a (contravariant) action of steps on analyses.
via-⨾ : (k : Step Γ Δ) (l : Step Δ Θ) (a : Analysis Θ) → via (k ⨾ l) a ≡ via k (via l a)
via-⨾ idˢ            l a = refl
via-⨾ (keep c k)     l a = cong (guard c) (via-⨾ k l a)
via-⨾ (count c k)    l a = cong (tally c ∥_) (via-⨾ k l a)
via-⨾ (weigh s w k)  l a = cong (withSF s w) (via-⨾ k l a)
via-⨾ (enter c es k) l a = cong (each c es) (via-⨾ k l a)

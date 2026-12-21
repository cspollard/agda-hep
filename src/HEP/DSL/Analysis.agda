{-# OPTIONS --without-K --safe #-}

-- Deep-embedded HEP Analysis DSL, indexed by a column `Schema`.
--
-- Design goals (from docs/Design-notes.md):
--   1. No opaque host closures: every expression and branch is inspectable AST.
--   2. Applicative / SMC fan-out (`empty`, `_∥_`) for multi-histogram analyses.
--   3. Selective branching (`when`, `branch`) for cuts, triggers, and
--      conditional scale factors — lowering to `scf.if` or `arith.select`.
--   4. Explicit SF slot nodes (`withSF`) and systematic variations (`varied`)
--      so static-analysis backends can collect slots and variations without
--      running a single event.
--   5. Backends are algebras (see `HEP.DSL.Algebra`), i.e. catamorphisms out
--      of this initial syntax!
module HEP.DSL.Analysis where

open import Data.Bool.Base using (Bool; T)
open import Data.Maybe.Base using (is-just)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (proj₁; proj₂)
open import Data.String.Base using (String)

open import HEP.DSL.Types

-- The one expression language: typed, first-order, reading columns of `Γ`.
data Expr (Γ : Schema) : BTy → Set where
  col   : ∀ {τ} → Ref Γ (val τ) → Expr Γ τ
  lit   : Decimal → Expr Γ num
  litB  : Bool → Expr Γ bool
  add   : Expr Γ num → Expr Γ num → Expr Γ num
  mul   : Expr Γ num → Expr Γ num → Expr Γ num
  ge    : Expr Γ num → Expr Γ num → Expr Γ bool
  eqN   : Expr Γ num → Expr Γ num → Expr Γ bool
  andB  : Expr Γ bool → Expr Γ bool → Expr Γ bool
  orB   : Expr Γ bool → Expr Γ bool → Expr Γ bool
  notB  : Expr Γ bool → Expr Γ bool
  -- Branchless conditional (lowers to MLIR `arith.select`).
  ite   : ∀ {τ} → Expr Γ bool → Expr Γ τ → Expr Γ τ → Expr Γ τ
  -- Systematic variation: `varied v nominal shifted` is `shifted` while the
  -- analysis is being run under variation `v`, and `nominal` otherwise. It may
  -- appear in cuts, weights and observables alike.
  varied : ∀ {τ} → ℕ → Expr Γ τ → Expr Γ τ → Expr Γ τ
  -- Sum over the objects of a collection. The body reads the object's fields
  -- and the event's scalars, so sums do not nest.
  sum    : ∀ {fs} → Ref Γ (objs fs) → Expr (inner fs Γ) num → Expr Γ num

litN : ∀ {Γ} → ℕ → Expr Γ num
litN n = lit (natD n)

-- Column access by name: `# "pt"`. A missing column or a type mismatch is a
-- type error. The schema must be known from the context.
infix 10 #_

#_ : ∀ {Γ τ} (name : String) {_ : T (is-just (findRef name (val τ) Γ))} → Expr Γ τ
#_ {Γ} {τ} name {p} = col (fromIsJust (findRef name (val τ) Γ) p)

-- `sumOver "jets" (# "pt")` is the scalar sum of jet `pt`.
sumOver : ∀ {Γ} (name : String) {p : T (is-just (findColl name Γ))}
        → Expr (inner (proj₁ (fromIsJust (findColl name Γ) p)) Γ) num → Expr Γ num
sumOver {Γ} name {p} body = sum (proj₂ (fromIsJust (findColl name Γ) p)) body

-- The number of objects in a collection.
countOf : ∀ {Γ} (name : String) {_ : T (is-just (findColl name Γ))} → Expr Γ num
countOf name {p} = sumOver name {p} (litN 1)

-- Composable Analysis DSL (free SMC + Selective + scoped SF/Var effects).
data Analysis (Γ : Schema) : Set where
  -- Applicative / monoidal unit and fan-out (shares one event stream!).
  empty    : Analysis Γ
  _∥_      : Analysis Γ → Analysis Γ → Analysis Γ
  -- Named channel scoping (corresponds to `channelWithLabel`).
  channel  : String → Analysis Γ → Analysis Γ
  -- Selective control flow: no opaque `A → Analysis` continuation!
  when     : Expr Γ bool → Analysis Γ → Analysis Γ
  branch   : Expr Γ bool → Analysis Γ → Analysis Γ → Analysis Γ
  -- Named scale-factor slot application (slot id + weight expression).
  withSF   : ℕ → Expr Γ num → Analysis Γ → Analysis Γ
  -- Leaf reduction: 1D histogram fill (name, axis, observable).
  hist1D   : String → Axis → Expr Γ num → Analysis Γ

infixr 4 _∥_

-- Convenience combinator matching `channelsWithLabels` in haskell-atlas.
channelWithCut : ∀ {Γ} → String → Expr Γ bool → Analysis Γ → Analysis Γ
channelWithCut label pred body = channel label (when pred body)

-- Convenience combinator for conditional scale factors (e.g. barrel vs. endcap).
condSF : ∀ {Γ} → Expr Γ bool → ℕ → Expr Γ num → Expr Γ num → Analysis Γ → Analysis Γ
condSF cond slotId thenW elseW body =
  branch cond
    (withSF slotId thenW body)
    (withSF slotId elseW body)

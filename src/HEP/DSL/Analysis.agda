{-# OPTIONS --without-K --safe #-}

-- Deep-embedded HEP Analysis DSL, indexed by a column `Schema`.
--
-- Design goals (from docs/Design-notes.md):
--   1. No opaque host closures: every expression and branch is inspectable AST.
--   2. Applicative / SMC fan-out (`empty`, `_∥_`) for multi-histogram analyses.
--   3. Selective branching (`when`, `branch`) for cuts, triggers, and
--      conditional scale factors — lowered to masked updates.
--   4. Explicit SF slot nodes (`withSF`) and systematic variations (`varied`)
--      so static-analysis backends can collect slots and variations without
--      running a single event.
--   5. Backends are algebras (see `HEP.DSL.Algebra`), i.e. catamorphisms out
--      of this initial syntax!
module HEP.DSL.Analysis where

open import Data.Bool.Base using (Bool; T)
open import Data.List.Base using ([]; _∷_) renaming (_++_ to _++ˡ_)
open import Data.Maybe.Base using (is-just)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.String.Base using (String)

open import HEP.DSL.Types

-- The one expression language: typed, first-order, reading columns of `Γ`.
data Expr (Γ : Schema) : BTy → Set
data Exprs (Γ : Schema) : Fields → Set

data Expr Γ where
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
  -- The fold over the objects of a collection, in order: an algebra of
  -- `X ↦ 1 + X × item` (`HEP.Core.Algebra`). Each object is mapped to a tuple
  -- of items, which read its fields and the event's scalars, so folds do not
  -- nest. The state, another tuple, starts at `start`; `step` gives the new
  -- state from the old one and the items; `result` reads the final state.
  fold   : ∀ {fs it st τ} → Ref Γ (objs fs)
         → (items : Exprs (inner fs Γ) it)
         → (start : Exprs [] st)
         → (step  : Exprs (vars (st ++ˡ it)) st)
         → (result : Expr (vars st) τ)
         → Expr Γ τ

-- A tuple of named expressions: `"n" ≔ e ⨾ "s" ≔ f ⨾ done`.
data Exprs Γ where
  done  : Exprs Γ []
  _≔_⨾_ : ∀ {τ fs} (n : String) → Expr Γ τ → Exprs Γ fs → Exprs Γ ((n , τ) ∷ fs)

infixr 4 _≔_⨾_

litN : ∀ {Γ} → ℕ → Expr Γ num
litN n = lit (natD n)

-- Column access by name: `# "pt"`. A missing column or a type mismatch is a
-- type error. The schema must be known from the context.
infix 10 #_

#_ : ∀ {Γ τ} (name : String) {_ : T (is-just (findRef name (val τ) Γ))} → Expr Γ τ
#_ {Γ} {τ} name {p} = col (fromIsJust (findRef name (val τ) Γ) p)

-- Composable Analysis DSL. An analysis is an observation of an event: the
-- constructors are what can be observed (`hist1D`, `tally`), how observations
-- combine (`empty`, `∥`, `channel`), and the action of each generating step on
-- them (`guard`, `withSF`, `each`; see `HEP.DSL.Step`).
data Analysis (Γ : Schema) : Set where
  -- Applicative / monoidal unit and fan-out (shares one event stream!).
  empty    : Analysis Γ
  _∥_      : Analysis Γ → Analysis Γ → Analysis Γ
  -- Named channel scoping (corresponds to `channelWithLabel`).
  channel  : String → Analysis Γ → Analysis Γ
  -- A silent cut: nothing is counted. `when` is the counted one.
  guard    : Expr Γ bool → Analysis Γ → Analysis Γ
  -- One cutflow row: how many pass the condition and how many fail it, under
  -- the enclosing cuts and weights. It fills no histogram.
  tally    : Expr Γ bool → Analysis Γ
  -- Named scale-factor slot application (slot id + weight expression).
  withSF   : ℕ → Expr Γ num → Analysis Γ → Analysis Γ
  -- Leaf reduction: 1D histogram fill (name, axis, observable).
  hist1D   : String → Axis → Expr Γ num → Analysis Γ
  -- Run the body once per object of a collection. It is an ordinary analysis,
  -- so cuts, scale factors and histograms work per object. It reads the
  -- object's fields, the event's scalars, and the named values, which are
  -- computed once per event (and so can use folds). It cannot nest.
  each     : ∀ {fs vs} → Ref Γ (objs fs) → Exprs Γ vs
           → Analysis (inner fs (vars vs ++ˡ Γ)) → Analysis Γ
  -- New scalar columns, computed once per event, in front of the schema. A new
  -- name hides an old one. It is what an arrow between schemas does to an
  -- analysis (`HEP.DSL.Step`).
  bind     : ∀ {vs} → Exprs Γ vs → Analysis (vars vs ++ˡ Γ) → Analysis Γ

infixr 4 _∥_

-- A cut that is counted in the cutflow.
when : ∀ {Γ} → Expr Γ bool → Analysis Γ → Analysis Γ
when c a = tally c ∥ guard c a

-- Two complementary cuts with one cutflow row (pass is the first arm).
branch : ∀ {Γ} → Expr Γ bool → Analysis Γ → Analysis Γ → Analysis Γ
branch c t f = tally c ∥ (guard c t ∥ guard (notB c) f)

-- `each` by name: `forEach "jets" (hist1D "pt" axis (# "pt"))`, or, to read
-- event values inside, `forEachWith "jets" ("ht" ≔ … ⨾ done) (…)`.
forEachWith : ∀ {Γ vs} (name : String) {p : T (is-just (findColl name Γ))}
              (values : Exprs Γ vs)
            → Analysis (inner (proj₁ (fromIsJust (findColl name Γ) p)) (vars vs ++ˡ Γ))
            → Analysis Γ
forEachWith {Γ} name {p} values body =
  each (proj₂ (fromIsJust (findColl name Γ) p)) values body

forEach : ∀ {Γ} (name : String) {p : T (is-just (findColl name Γ))}
        → Analysis (inner (proj₁ (fromIsJust (findColl name Γ) p)) Γ) → Analysis Γ
forEach name {p} body = forEachWith name {p} done body

-- Convenience combinator matching `channelsWithLabels` in haskell-atlas.
channelWithCut : ∀ {Γ} → String → Expr Γ bool → Analysis Γ → Analysis Γ
channelWithCut label pred body = channel label (when pred body)

-- Convenience combinator for conditional scale factors (e.g. barrel vs. endcap).
condSF : ∀ {Γ} → Expr Γ bool → ℕ → Expr Γ num → Expr Γ num → Analysis Γ → Analysis Γ
condSF cond slotId thenW elseW body =
  branch cond
    (withSF slotId thenW body)
    (withSF slotId elseW body)

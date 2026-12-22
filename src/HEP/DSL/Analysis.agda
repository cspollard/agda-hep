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

open import Data.Bool.Base using (T)
open import Data.List.Base using ([]) renaming (_++_ to _++ˡ_)
open import Data.Maybe.Base using (is-just)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.String.Base using (String)

open import HEP.DSL.Types
open import HEP.DSL.Expr using (showExpr)
open import HEP.DSL.Expr public
  using (Expr; Exprs; col; lit; litB; add; mul; ge; eqN; andB; orB; notB; ite;
         varied; fold; done; _≔_⨾_; litN; #_)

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
  -- One cutflow row: its name, and how many pass the condition and how many
  -- fail it, under the enclosing cuts and weights. It fills no histogram. A row
  -- is identified by its channel path and name, so `HEP.Backend.Check` refuses
  -- a name repeated in a channel. No rewrite or renaming touches the name.
  tally    : String → Expr Γ bool → Analysis Γ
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

-- A cut that is counted in the cutflow, in a row called `name`.
whenAs : ∀ {Γ} → String → Expr Γ bool → Analysis Γ → Analysis Γ
whenAs name c a = tally name c ∥ guard c a

-- The same, with the row named by the printed cut.
when : ∀ {Γ} → Expr Γ bool → Analysis Γ → Analysis Γ
when c = whenAs (showExpr c) c

-- Two complementary cuts with one cutflow row (pass is the first arm).
branchAs : ∀ {Γ} → String → Expr Γ bool → Analysis Γ → Analysis Γ → Analysis Γ
branchAs name c t f = tally name c ∥ (guard c t ∥ guard (notB c) f)

branch : ∀ {Γ} → Expr Γ bool → Analysis Γ → Analysis Γ → Analysis Γ
branch c = branchAs (showExpr c) c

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

-- The same, with a name for the cutflow row.
channelWithCutAs : ∀ {Γ} → String → String → Expr Γ bool → Analysis Γ → Analysis Γ
channelWithCutAs label name pred body = channel label (whenAs name pred body)

-- Convenience combinator for conditional scale factors (e.g. barrel vs. endcap).
condSFAs : ∀ {Γ} → String → Expr Γ bool → ℕ → Expr Γ num → Expr Γ num
         → Analysis Γ → Analysis Γ
condSFAs name cond slotId thenW elseW body =
  branchAs name cond
    (withSF slotId thenW body)
    (withSF slotId elseW body)

condSF : ∀ {Γ} → Expr Γ bool → ℕ → Expr Γ num → Expr Γ num → Analysis Γ → Analysis Γ
condSF cond = condSFAs (showExpr cond) cond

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

open import Data.Bool.Base using (Bool; true; false; T)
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
  -- state from the old one and the items; one component is the result.
  fold   : ∀ {fs it st τ} → Ref Γ (objs fs)
         → (items : Exprs (inner fs Γ) it)
         → (start : Exprs [] st)
         → (step  : Exprs (vars (st ++ˡ it)) st)
         → Ref (vars st) (val τ)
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

------------------------------------------------------------------------
-- Folds, by name
------------------------------------------------------------------------

private
  Coll : String → Schema → Set
  Coll name Γ = T (is-just (findColl name Γ))

  fieldsOf : (name : String) (Γ : Schema) → Coll name Γ → Fields
  fieldsOf name Γ p = proj₁ (fromIsJust (findColl name Γ) p)

  collRef : (name : String) (Γ : Schema) (p : Coll name Γ)
          → Ref Γ (objs (fieldsOf name Γ p))
  collRef name Γ p = proj₂ (fromIsJust (findColl name Γ) p)

-- The general form, with the collection and the result given by name.
foldOver : ∀ {Γ it st τ} (name : String) {p : Coll name Γ}
         → Exprs (inner (fieldsOf name Γ p) Γ) it → Exprs [] st
         → Exprs (vars (st ++ˡ it)) st
         → (result : String) {_ : T (is-just (findRef result (val τ) (vars st)))}
         → Expr Γ τ
foldOver {Γ} {st = st} {τ} name {p} items start step result {q} =
  fold (collRef name Γ p) items start step
       (fromIsJust (findRef result (val τ) (vars st)) q)

-- The rest are particular algebras.
sumFold : ∀ {Γ fs} → Ref Γ (objs fs) → Expr (inner fs Γ) num → Expr Γ num
sumFold c body =
  fold c ("x" ≔ body ⨾ done) ("s" ≔ litN 0 ⨾ done)
       ("s" ≔ add (col here) (col (there here)) ⨾ done) here

-- `sumOver "jets" (# "pt")` is the scalar sum of jet `pt`.
sumOver : ∀ {Γ} (name : String) {p : Coll name Γ}
        → Expr (inner (fieldsOf name Γ p) Γ) num → Expr Γ num
sumOver {Γ} name {p} body = sumFold (collRef name Γ p) body

-- The number of objects in a collection.
countOf : ∀ {Γ} (name : String) {_ : Coll name Γ} → Expr Γ num
countOf name {p} = sumOver name {p} (litN 1)

-- The largest value of `body`, and `empty` if there is no larger one.
maxOver : ∀ {Γ} (name : String) {p : Coll name Γ} → Decimal
        → Expr (inner (fieldsOf name Γ p) Γ) num → Expr Γ num
maxOver {Γ} name {p} empty body =
  fold (collRef name Γ p) ("x" ≔ body ⨾ done) ("m" ≔ lit empty ⨾ done)
       ("m" ≔ ite (ge (col (there here)) (col here)) (col (there here)) (col here) ⨾ done) here

anyOf allOf : ∀ {Γ} (name : String) {p : Coll name Γ}
            → Expr (inner (fieldsOf name Γ p) Γ) bool → Expr Γ bool
anyOf {Γ} name {p} body =
  fold (collRef name Γ p) ("x" ≔ body ⨾ done) ("s" ≔ litB false ⨾ done)
       ("s" ≔ orB (col here) (col (there here)) ⨾ done) here
allOf {Γ} name {p} body =
  fold (collRef name Γ p) ("x" ≔ body ⨾ done) ("s" ≔ litB true ⨾ done)
       ("s" ≔ andB (col here) (col (there here)) ⨾ done) here

-- `value` of the object with the largest `key` (the first such), and `empty`
-- if there are no objects. The state is three values: whether an object has
-- been seen, the best key so far and its value.
leadingOf : ∀ {Γ} (name : String) {p : Coll name Γ}
          → (key value : Expr (inner (fieldsOf name Γ p) Γ) num) → Decimal → Expr Γ num
leadingOf {Γ} name {p} key value empty =
  fold (collRef name Γ p)
       ("k" ≔ key ⨾ "v" ≔ value ⨾ done)
       ("found" ≔ litB false ⨾ "best" ≔ litN 0 ⨾ "out" ≔ lit empty ⨾ done)
       (  "found" ≔ litB true
        ⨾ "best"  ≔ ite take k best
        ⨾ "out"   ≔ ite take v out
        ⨾ done)
       (there (there here))
  where
    Step : Schema
    Step = vars (("found" , bool) ∷ ("best" , num) ∷ ("out" , num)
                 ∷ ("k" , num) ∷ ("v" , num) ∷ [])

    found : Expr Step bool
    found = col here
    best out k v : Expr Step num
    best = col (there here)
    out  = col (there (there here))
    k    = col (there (there (there here)))
    v    = col (there (there (there (there here))))
    take : Expr Step bool
    take = orB (notB found) (notB (ge best k))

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

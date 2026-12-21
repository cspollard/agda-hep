{-# OPTIONS --without-K --safe #-}

-- Deep-embedded HEP Analysis DSL.
--
-- Design goals (from docs/Design-notes.md):
--   1. No opaque host closures: every expression and branch is inspectable AST.
--   2. Applicative / SMC fan-out (`empty`, `_∥_`) for multi-histogram analyses.
--   3. Selective branching (`when`, `branch`) for cuts, triggers, and
--      conditional scale factors — lowering to `scf.if` or `arith.select`.
--   4. Explicit SF slot nodes (`withSF`) and variation scopes (`withVar`) so
--      static-analysis backends can verify schema & SF disjointness without
--      running a single event.
--   5. Backends are algebras (see `HEP.DSL.Algebra`), i.e. catamorphisms out
--      of this initial syntax!
module HEP.DSL.Analysis where

open import Data.Bool.Base using (Bool)
open import Data.Nat.Base using (ℕ)
open import Data.String.Base using (String)

-- First-order observable / predicate expression AST.
-- Keeping expressions inspectable allows lowering to vectorized MLIR `arith` ops.
data Expr : Set where
  -- Numeric expressions (using ℕ constants for clean --safe proofs; a
  -- production frontend can generalize literals to Float/Fixed).
  litN     : ℕ → Expr
  varPt    : Expr
  varNJets : Expr
  add      : Expr → Expr → Expr
  mul      : Expr → Expr → Expr
  -- Boolean / predicate expressions.
  litB     : Bool → Expr
  varTrig  : Expr
  varBarrel : Expr
  ge       : Expr → Expr → Expr
  eqN      : Expr → Expr → Expr
  andB     : Expr → Expr → Expr
  notB     : Expr → Expr
  -- Branchless conditional (lowers to MLIR `arith.select`).
  ite      : Expr → Expr → Expr → Expr

-- Composable Analysis DSL (free SMC + Selective + scoped SF/Var effects).
data Analysis : Set where
  -- Applicative / monoidal unit and fan-out (shares one event stream!).
  empty    : Analysis
  _∥_      : Analysis → Analysis → Analysis
  -- Named channel scoping (corresponds to `channelWithLabel`).
  channel  : String → Analysis → Analysis
  -- Selective control flow: no opaque `A → Analysis` continuation!
  when     : Expr → Analysis → Analysis
  branch   : Expr → Analysis → Analysis → Analysis
  -- Named scale-factor slot application (slot id + weight expression).
  withSF   : ℕ → Expr → Analysis → Analysis
  -- Systematic variation dependency scope (variation id).
  withVar  : ℕ → Analysis → Analysis
  -- Leaf reduction: 1D histogram fill (name, nBins, observable expr).
  hist1D   : String → ℕ → Expr → Analysis

infixr 4 _∥_

-- Convenience combinator matching `channelsWithLabels` in haskell-atlas.
channelWithCut : String → Expr → Analysis → Analysis
channelWithCut label pred body = channel label (when pred body)

-- Convenience combinator for conditional scale factors (e.g. barrel vs. endcap).
condSF : Expr → ℕ → Expr → Expr → Analysis → Analysis
condSF cond slotId thenW elseW body =
  branch cond
    (withSF slotId thenW body)
    (withSF slotId elseW body)

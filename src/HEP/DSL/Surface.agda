{-# OPTIONS --without-K --safe #-}

-- Ergonomic user-facing surface DSL for `agda-hep`.
--
-- Mirrors the readability of `src/Atlas/Histogramming.hs` while compiling
-- directly into the inspectable `Analysis` AST:
--   * Applicative / monoidal fan-out: `channelsWithLabels` (schema-specific
--     bundles such as `ptH` live with their schema, see `HEP.Examples.Toy`)
--   * Selective control flow: `cut`, `whenS`, `condSF`
--   * Pipelines in `do`-notation. A `do` block builds a `Pipeline`
--     (`HEP.DSL.Step`): syntax, with a composition and its laws, applied to a
--     body with `runPipeline`. It carries NO static grading; variation and SF
--     usage are checked afterwards by `HEP.Backend.Static.analyze`.
module HEP.DSL.Surface where

open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (ℕ)
open import Data.Product using (_×_; _,_)
open import Data.String.Base using (String)

open import HEP.DSL.Types using (Schema; BTy; num; bool; _∶_; Axis)
open import HEP.DSL.Analysis
  using (Expr; Analysis; empty; _∥_; ite; when; whenAs; hist1D; channelWithCut)
open import HEP.DSL.Arrow using (_⇒_)
open import HEP.DSL.Generators using (withinᵍ)
open import HEP.DSL.Show using (showExpr)
import HEP.DSL.Step as S
open S public using (Pipeline)

------------------------------------------------------------------------
-- Channel & cut combinators (Selective, statically inspectable)
------------------------------------------------------------------------

-- Apply a cut predicate to a sub-analysis (kernels mask the updates).
cut : ∀ {Γ} → Expr Γ bool → Analysis Γ → Analysis Γ
cut = when

cutAs : ∀ {Γ} → String → Expr Γ bool → Analysis Γ → Analysis Γ
cutAs = whenAs

-- Route a single analysis bundle into multiple labeled channels in one pass,
-- mirroring `channelsWithLabels` in `src/Atlas/Histogramming.hs`.
channelsWithLabels : ∀ {Γ} → List (String × Expr Γ bool) → Analysis Γ → Analysis Γ
channelsWithLabels []                    _    = empty
channelsWithLabels ((label , pred) ∷ []) body = channelWithCut label pred body
channelsWithLabels ((label , pred) ∷ xs) body =
  channelWithCut label pred body ∥ channelsWithLabels xs body

------------------------------------------------------------------------
-- Pipelines (Agda `do`-notation)
------------------------------------------------------------------------

private
  variable
    Γ Δ Θ : Schema
    τ     : BTy

-- One step, then the next (inside the same fused event pass).
infixr 1 _>>_

_>>_ : Pipeline Γ Δ → Pipeline Δ Θ → Pipeline Γ Θ
_>>_ = S._⨾ᶜ_

-- A cut, counted in the cutflow.
require : Expr Γ bool → Pipeline Γ Γ
require = S.cut

requireAs : String → Expr Γ bool → Pipeline Γ Γ
requireAs = S.cutAs

-- A scale factor, in a slot.
applySFStep : ℕ → Expr Γ num → Pipeline Γ Γ
applySFStep slotId wExpr = S.weighᶜ slotId wExpr S.idᶜ

inChannel : String → Pipeline Γ Γ
inChannel label = S.genᶜ (withinᵍ label) S.idᶜ

-- A conditional scale factor: one row in the cutflow for the condition, and one
-- weight that chooses. What follows runs once, not once in each arm as in
-- `condSF` (`HEP.Semantics.Step.meaning-condSF`).
applyCondSFAs : String → Expr Γ bool → ℕ → Expr Γ num → Expr Γ num → Pipeline Γ Γ
applyCondSFAs name cond slotId thenSF elseSF =
  S.countᶜ name cond (S.weighᶜ slotId (ite cond thenSF elseSF) S.idᶜ)

applyCondSF : Expr Γ bool → ℕ → Expr Γ num → Expr Γ num → Pipeline Γ Γ
applyCondSF cond = applyCondSFAs (showExpr cond) cond

-- One more scalar column for the steps that follow, under a name that may hide
-- an old one.
letStep : (name : String) → Expr Γ τ → Pipeline Γ (name ∶ τ ∷ Γ)
letStep name e = S.plain (S.letˢ name e)

-- What follows reads the columns that the arrow makes.
alongStep : Γ ⇒ Δ → Pipeline Γ Δ
alongStep f = S.arrᶜ f S.idᶜ

-- Emit a histogram fill alongside the rest of the pipeline (single fused pass).
fillHist : String → Axis → Expr Γ num → Pipeline Γ Γ
fillHist name x obs = S.recordᶜ (hist1D name x obs) S.idᶜ

-- Run a sub-pipeline without leaking its cuts/SFs to following steps.
scoped : Pipeline Γ Δ → Pipeline Γ Γ
scoped p = S.recordᶜ (S.applyᶜ p empty) S.idᶜ

-- The analysis after a pipeline: around a body, or with `empty`.
runPipeline : Pipeline Γ Δ → Analysis Δ → Analysis Γ
runPipeline = S.applyᶜ

buildAnalysis : Pipeline Γ Δ → Analysis Γ
buildAnalysis p = S.applyᶜ p empty

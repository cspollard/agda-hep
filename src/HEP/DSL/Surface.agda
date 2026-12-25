{-# OPTIONS --without-K --safe #-}

-- Ergonomic user-facing surface DSL for `agda-hep`.
--
-- Mirrors the readability of `src/Atlas/Histogramming.hs` while compiling
-- directly into the inspectable `Analysis` AST:
--   * Applicative / monoidal fan-out: `channelsWithLabels` (schema-specific
--     bundles such as `ptH` live with their schema, see `HEP.Examples.Toy`)
--   * Selective control flow: `cut`, `whenS`, `condSF`
--   * Selections in `do`-notation. A `do` block builds a `Step`
--     (`HEP.DSL.Step`) from the row to the row, which may record on the way,
--     applied to a body with `runPipeline`. It carries NO static grading;
--     variation and SF usage are checked afterwards by
--     `HEP.Backend.Static.analyze`.
module HEP.DSL.Surface where

open import Data.List.Base using (List; []; _∷_)
open import Data.Product using (_×_; _,_)
open import Data.String.Base using (String)

open import HEP.DSL.Types using (Schema; BTy; num; bool; _∶_; Axis)
open import HEP.DSL.Analysis
  using (Expr; Analysis; empty; _∥_; ite; when; whenAs; hist1D; tally; channel; channelWithCut)
open import HEP.DSL.Arrow using (_⇒_)
open import HEP.DSL.Show using (showExpr)
import HEP.DSL.Step as S
open S public using (Step)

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
-- Selections in Agda `do`-notation
------------------------------------------------------------------------

private
  variable
    Γ Δ Θ : Schema
    τ     : BTy

-- One step, then the next (inside the same fused event pass).
infixr 1 _>>_

_>>_ : Step Γ Δ → Step Δ Θ → Step Γ Θ
_>>_ = S._⨾_

-- A cut, counted in the cutflow.
require : Expr Γ bool → Step Γ Γ
require = S.cut

requireAs : String → Expr Γ bool → Step Γ Γ
requireAs = S.cutAs

-- A scale factor, in a slot.
applySFStep : String → Expr Γ num → Step Γ Γ
applySFStep = S.weighˢ

inChannel : String → Step Γ Γ
inChannel label = channel label S.pass

-- A conditional scale factor: one row in the cutflow for the condition, and one
-- weight that chooses. What follows runs once, not once in each arm as in
-- `condSF` (`HEP.Semantics.Step.meaning-condSF`).
applyCondSFAs : String → Expr Γ bool → String → Expr Γ num → Expr Γ num → Step Γ Γ
applyCondSFAs name cond slot thenSF elseSF =
  S.aside (tally name cond) ∥ S.weighˢ slot (ite cond thenSF elseSF)

applyCondSF : Expr Γ bool → String → Expr Γ num → Expr Γ num → Step Γ Γ
applyCondSF cond = applyCondSFAs (showExpr cond) cond

-- One more scalar column for the steps that follow, under a name that may hide
-- an old one.
letStep : (name : String) → Expr Γ τ → Step Γ (name ∶ τ ∷ Γ)
letStep = S.letˢ

-- What follows reads the columns that the arrow makes.
alongStep : Γ ⇒ Δ → Step Γ Δ
alongStep = S.arrˢ

-- Emit a histogram fill alongside the rest of the block (single fused pass).
fillHist : String → Axis → Expr Γ num → Step Γ Γ
fillHist name x obs = S.aside (hist1D name x obs) ∥ S.pass

-- Run a block without leaking its cuts/SFs to following steps.
scoped : Step Γ Δ → Step Γ Γ
scoped p = S.aside (S._⨾_ p empty) ∥ S.pass

-- The analysis after a block: around a body, or with `empty`.
runPipeline : Step Γ Δ → Analysis Δ → Analysis Γ
runPipeline = S._⨾_

buildAnalysis : Step Γ Δ → Analysis Γ
buildAnalysis p = S._⨾_ p empty

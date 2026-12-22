{-# OPTIONS --without-K --safe #-}

-- Ergonomic user-facing surface DSL for `agda-hep`.
--
-- Mirrors the readability of `src/Atlas/Histogramming.hs` while compiling
-- directly into the inspectable `Analysis` AST:
--   * Applicative / monoidal fan-out: `channelsWithLabels` (schema-specific
--     bundles such as `ptH` live with their schema, see `HEP.Examples.Toy`)
--   * Selective control flow: `cut`, `whenS`, `condSF`
--   * `GStep`: a writer-style `do`-notation wrapper. It builds an
--     `Analysis → Analysis` function and carries NO static grading; variation
--     and SF usage are checked afterwards by `HEP.Backend.Static.analyze`.
module HEP.DSL.Surface where

open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (ℕ)
open import Data.Product using (_×_; _,_)
open import Data.String.Base using (String)
open import Data.Unit.Base using (⊤; tt)

open import HEP.DSL.Types using (Schema; num; bool; Axis)
open import HEP.DSL.Analysis
  using (Expr; Analysis; empty; _∥_; channel; when; whenAs; withSF; hist1D;
         channelWithCut; condSF; condSFAs)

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
-- Per-event pipeline wrapper (supports clean Agda `do`-notation!)
------------------------------------------------------------------------

-- An analysis step: an `Analysis` transformer plus a returned value.
-- (Ungraded: nothing about variations or SF slots appears in the type.)
-- Binding composes steps sequentially (inside the same fused event pass).
record GStep (Γ : Schema) (A : Set) : Set where
  constructor mkStep
  field
    wrap  : Analysis Γ → Analysis Γ
    value : A

open GStep public

infixl 1 _>>=_ _>>_

private
  variable
    Γ : Schema
    A B : Set

returnG : A → GStep Γ A
returnG a = mkStep (λ body → body) a

_>>=_ : GStep Γ A → (A → GStep Γ B) → GStep Γ B
(mkStep w₁ a) >>= f =
  let mkStep w₂ b = f a
  in mkStep (λ body → w₁ (w₂ body)) b

_>>_ : GStep Γ A → GStep Γ B → GStep Γ B
m >> n = m >>= λ _ → n

-- Lift DSL guards, SFs, variations, and channels into `GStep` for `do`-notation:
require : Expr Γ bool → GStep Γ ⊤
require pred = mkStep (when pred) tt

requireAs : String → Expr Γ bool → GStep Γ ⊤
requireAs name pred = mkStep (whenAs name pred) tt

applySFStep : ℕ → Expr Γ num → GStep Γ ⊤
applySFStep slotId wExpr = mkStep (withSF slotId wExpr) tt

inChannel : String → GStep Γ ⊤
inChannel label = mkStep (channel label) tt

applyCondSF : Expr Γ bool → ℕ → Expr Γ num → Expr Γ num → GStep Γ ⊤
applyCondSF cond slotId thenSF elseSF = mkStep (condSF cond slotId thenSF elseSF) tt

applyCondSFAs : String → Expr Γ bool → ℕ → Expr Γ num → Expr Γ num → GStep Γ ⊤
applyCondSFAs name cond slotId thenSF elseSF =
  mkStep (condSFAs name cond slotId thenSF elseSF) tt

-- Emit a histogram fill alongside the rest of the pipeline (single fused pass).
fillHist : String → Axis → Expr Γ num → GStep Γ ⊤
fillHist name x obs = mkStep (λ rest → hist1D name x obs ∥ rest) tt

-- Run a sub-pipeline without leaking its cuts/SFs to following steps.
scoped : GStep Γ A → GStep Γ ⊤
scoped (mkStep w _) = mkStep (λ rest → w empty ∥ rest) tt

-- Finalize a `GStep` pipeline around a leaf histogram bundle, or with `empty`.
runPipeline : GStep Γ A → Analysis Γ → Analysis Γ
runPipeline (mkStep w _) body = w body

buildAnalysis : GStep Γ A → Analysis Γ
buildAnalysis (mkStep w _) = w empty

{-# OPTIONS --without-K --safe #-}

-- Ergonomic user-facing surface DSL for `agda-hep`.
--
-- Mirrors the readability of `src/Atlas/Histogramming.hs` while compiling
-- directly into the inspectable `Analysis` AST:
--   * Applicative / monoidal fan-out: `ptH`, `nJetsH`, `basicKinH`, `channelsWithLabels`
--   * Selective control flow: `cut`, `whenS`, `condSF`
--   * `GStep`: a writer-style `do`-notation wrapper. It builds an
--     `Analysis → Analysis` function and carries NO static grading; variation
--     and SF usage are checked afterwards by `HEP.Backend.Static.analyze`.
module HEP.DSL.Surface where

open import Data.List.Base using (List; []; _∷_; foldr)
open import Data.Nat.Base using (ℕ)
open import Data.Product using (_×_; _,_)
open import Data.String.Base using (String)
open import Data.Unit.Base using (⊤; tt)

open import HEP.DSL.Analysis
  using (Expr; Analysis; empty; _∥_; channel; when; branch; withSF; withVar; hist1D;
         varPt; varNJets; varTrig; varBarrel; ge; andB; litN; channelWithCut; condSF)

------------------------------------------------------------------------
-- Standard histogram combinators (matching `Atlas.Histogramming`)
------------------------------------------------------------------------

ptH : Analysis
ptH = hist1D "pt" 30 varPt

nJetsH : Analysis
nJetsH = hist1D "njets" 10 varNJets

-- Fan-out bundle sharing a single pass over the event stream.
basicKinH : Analysis
basicKinH = ptH ∥ nJetsH

------------------------------------------------------------------------
-- Channel & cut combinators (Selective, statically inspectable)
------------------------------------------------------------------------

-- Apply a cut predicate to a sub-analysis (lowers to `scf.if` or `arith.select`).
cut : Expr → Analysis → Analysis
cut = when

-- Route a single analysis bundle into multiple labeled channels in one pass,
-- mirroring `channelsWithLabels` in `src/Atlas/Histogramming.hs`.
channelsWithLabels : List (String × Expr) → Analysis → Analysis
channelsWithLabels []                    _    = empty
channelsWithLabels ((label , pred) ∷ []) body = channelWithCut label pred body
channelsWithLabels ((label , pred) ∷ xs) body =
  channelWithCut label pred body ∥ channelsWithLabels xs body

-- Common ATLAS selection predicate helpers.
trigAndPt : ℕ → Expr
trigAndPt minPt = andB varTrig (ge varPt (litN minPt))

------------------------------------------------------------------------
-- Graded per-event pipeline wrapper (supports clean Agda `do`-notation!)
------------------------------------------------------------------------

-- An analysis step: an `Analysis` transformer plus a returned value.
-- (Ungraded: nothing about variations or SF slots appears in the type.)
-- Binding composes steps sequentially (inside the same fused event pass).
record GStep (A : Set) : Set where
  constructor mkStep
  field
    wrap  : Analysis → Analysis
    value : A

open GStep public

infixl 1 _>>=_ _>>_

returnG : ∀ {A : Set} → A → GStep A
returnG a = mkStep (λ body → body) a

_>>=_ : ∀ {A B : Set} → GStep A → (A → GStep B) → GStep B
(mkStep w₁ a) >>= f =
  let mkStep w₂ b = f a
  in mkStep (λ body → w₁ (w₂ body)) b

_>>_ : ∀ {A B : Set} → GStep A → GStep B → GStep B
m >> n = m >>= λ _ → n

-- Lift DSL guards, SFs, variations, and channels into `GStep` for `do`-notation:
require : Expr → GStep ⊤
require pred = mkStep (when pred) tt

applySFStep : ℕ → Expr → GStep ⊤
applySFStep slotId wExpr = mkStep (withSF slotId wExpr) tt

inChannel : String → GStep ⊤
inChannel label = mkStep (channel label) tt

underVar : ℕ → GStep ⊤
underVar varId = mkStep (withVar varId) tt

applyCondSF : Expr → ℕ → Expr → Expr → GStep ⊤
applyCondSF cond slotId thenSF elseSF = mkStep (condSF cond slotId thenSF elseSF) tt

-- Emit a histogram fill alongside the rest of the pipeline (single fused pass).
fillHist : String → ℕ → Expr → GStep ⊤
fillHist name nBins obs = mkStep (λ rest → hist1D name nBins obs ∥ rest) tt

-- Emit a histogram fill tagged with systematic variation `v`.
fillVar : ℕ → String → ℕ → Expr → GStep ⊤
fillVar v name nBins obs = mkStep (λ rest → withVar v (hist1D name nBins obs) ∥ rest) tt

-- Run a sub-pipeline without leaking its cuts/SFs/variations to following steps.
scoped : ∀ {A : Set} → GStep A → GStep ⊤
scoped (mkStep w _) = mkStep (λ rest → w empty ∥ rest) tt

-- Finalize a `GStep` pipeline around a leaf histogram bundle, or with `empty`.
runPipeline : ∀ {A : Set} → GStep A → Analysis → Analysis
runPipeline (mkStep w _) body = w body

buildAnalysis : ∀ {A : Set} → GStep A → Analysis
buildAnalysis (mkStep w _) = w empty

{-# OPTIONS --without-K --safe #-}

-- Lowers a complete `HEP.DSL.Analysis.Analysis` into a real `agda-mlir`
-- `Syntax.Prog ΣHEP` program and emits SSA-named MLIR (with `scf.for`,
-- CSE via `eqHEP`, static-shape `tensor<nVars x nHists x maxBins x 3 x f64>`,
-- branchless masked cuts, and register-level scale factors).
--
-- See `docs/TensorPlan.md` for the full vectorization and runtime roadmap.
module HEP.MLIR.LowerKernel where

open import Data.Bool.Base using (true; false)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _⊔_)
open import Data.Nat.Properties using (_≟_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.String.Base using (String; _++_)
import Data.String.Properties as StrP
open import Relation.Nullary.Decidable using (does)

open import Syntax.Ty using (Obj; 𝟙) renaming (_×_ to _×ₒ_)
open import HEP.MLIR.Sig
  using (ΣHEP; printHEP; eqHEP; F64; I1; I32; IDX; HistTensor;
         constF64; constI1; constI32; constIdx;
         mulF64; cmpGeF64; andI1; notI1;
         loadEvent; binIndex; zeroHist; histAccum)
open import Syntax.Free ΣHEP using (_⇒_; id; _∘_; gen; !; π₁; π₂; ⟨_,_⟩)
open import Syntax.Prog ΣHEP using (Prog; ret; for; share)
import Codegen.Prog as CP

open import HEP.DSL.Analysis using (Expr; Analysis)
open import HEP.DSL.Algebra using (AnalysisAlg; foldAnalysis)
open import HEP.Backend.Static using (StaticReport; analyze; hists; varIds)
open import HEP.MLIR.LowerAnalysis using (EventObj; lowerExpr)

open CP printHEP eqHEP using (program)

------------------------------------------------------------------------
-- Static schema & index lookup helpers (zero runtime string matching)
------------------------------------------------------------------------

private
  joinPath : String → String → String
  joinPath "" name = name
  joinPath p  name = p ++ "/" ++ name

  maxBinsOf : List (String × ℕ) → ℕ
  maxBinsOf []            = 1
  maxBinsOf ((_ , b) ∷ xs) = b ⊔ maxBinsOf xs

  -- Index of a histogram name inside `StaticReport.hists` (0 if absent).
  findHistIdx : String → List (String × ℕ) → ℕ
  findHistIdx _ []               = 0
  findHistIdx k ((nm , _) ∷ xs)  with does (k StrP.≟ nm)
  ... | true  = 0
  ... | false = suc (findHistIdx k xs)

  -- Index of a variation ID inside `StaticReport.varIds`
  -- (0 = nominal, 1..n = systematic variations).
  findVarIdx : Maybe ℕ → List ℕ → ℕ
  findVarIdx nothing  _  = 0
  findVarIdx (just v) xs = suc (findℕ v xs)
    where
      findℕ : ℕ → List ℕ → ℕ
      findℕ _ []       = 0
      findℕ k (x ∷ ys) with does (k ≟ x)
      ... | true  = 0
      ... | false = suc (findℕ k ys)

  -- Convert an `Expr` (encoded as `F64` with 0 = false, nonzero = true)
  -- into a boolean `I1` predicate for branchless masking.
  exprToI1 : Expr → (EventObj ⇒ I1)
  exprToI1 e =
    gen notI1 ∘ (gen cmpGeF64 ∘ ⟨ gen (constF64 0) ∘ ! , lowerExpr e ⟩)

------------------------------------------------------------------------
-- Pure kernel lowering context & `AnalysisAlg`
------------------------------------------------------------------------

record KernelCtx (nv nh nb : ℕ) : Set where
  constructor mkKCtx
  field
    kChanPath : String
    kVarId    : Maybe ℕ
    kReport   : StaticReport
    kMask     : EventObj ⇒ I1
    kWeight   : EventObj ⇒ F64

open KernelCtx

-- A lowered analysis fragment is a pure transformer on the histogram tensor
-- given the current event `(EventObj × HistTensor)`.
KernelFn : ℕ → ℕ → ℕ → Set
KernelFn nv nh nb = (EventObj ×ₒ HistTensor nv nh nb) ⇒ HistTensor nv nh nb

KernelM : ℕ → ℕ → ℕ → Set
KernelM nv nh nb = KernelCtx nv nh nb → KernelFn nv nh nb

lowerAnalysisAlg : ∀ {nv nh nb} → AnalysisAlg (KernelM nv nh nb)
lowerAnalysisAlg {nv} {nh} {nb} = record
  { onEmpty  = λ _ → π₂
  ; onPar    = λ a b ctx →
                 let h₁ = a ctx
                 in b ctx ∘ ⟨ π₁ , h₁ ⟩
  ; onChan   = λ label body ctx →
                 body (record ctx { kChanPath = joinPath (kChanPath ctx) label })
  ; onWhen   = λ cond body ctx →
                 let m' = gen andI1 ∘ ⟨ kMask ctx , exprToI1 cond ⟩
                 in body (record ctx { kMask = m' })
  ; onBranch = λ cond t f ctx →
                 let c  = exprToI1 cond
                     mt = gen andI1 ∘ ⟨ kMask ctx , c ⟩
                     mf = gen andI1 ∘ ⟨ kMask ctx , gen notI1 ∘ c ⟩
                     ht = t (record ctx { kMask = mt })
                 in f (record ctx { kMask = mf }) ∘ ⟨ π₁ , ht ⟩
  ; onSF     = λ _ wExpr body ctx →
                 let w' = gen mulF64 ∘ ⟨ kWeight ctx , lowerExpr wExpr ⟩
                 in body (record ctx { kWeight = w' })
  ; onVar    = λ v body ctx →
                 body (record ctx { kVarId = just v })
  ; onHist1D = λ name nBins obsExpr ctx →
                 let rep    = kReport ctx
                     path   = joinPath (kChanPath ctx) name
                     vIdx   = findVarIdx (kVarId ctx) (varIds rep)
                     hIdx   = findHistIdx path (hists rep)
                     ev     = π₁
                     hist   = π₂
                     obs    = lowerExpr obsExpr ∘ ev
                     bin    = gen (binIndex nBins) ∘ obs
                     mask   = kMask ctx ∘ ev
                     weight = kWeight ctx ∘ ev
                     vConst = gen (constIdx vIdx) ∘ !
                     hConst = gen (constIdx hIdx) ∘ !
                 in gen (histAccum nv nh nb)
                      ∘ ⟨ hist , ⟨ vConst , ⟨ hConst , ⟨ bin , ⟨ mask , ⟨ weight , obs ⟩ ⟩ ⟩ ⟩ ⟩ ⟩
  }

------------------------------------------------------------------------
-- Complete fused `Prog 0 𝟙 I32` event loop & real MLIR emission
------------------------------------------------------------------------

-- Compile any `Analysis` over `nEvents` into an `agda-mlir` `Prog` with:
--   * statically sized `HistTensor nVars nHists maxBins`,
--   * single fused `scf.for` loop over `0 .. nEvents`,
--   * CSE via `eqHEP` when emitted by `Codegen.Prog`.
compileAnalysisProg : (nEvents : ℕ) → Analysis → Prog 0 𝟙 I32
compileAnalysisProg nEvents a =
  let rep   = analyze a
      nv    = suc (length (varIds rep))
      nh    = 1 ⊔ length (hists rep)
      nb    = maxBinsOf (hists rep)
      initH = gen (zeroHist nv nh nb) ∘ !
      initCtx : KernelCtx nv nh nb
      initCtx = mkKCtx "" nothing rep (gen (constI1 true) ∘ !) (gen (constF64 1) ∘ !)
      updH  = foldAnalysis lowerAnalysisAlg a initCtx
      -- Loop context: ((𝟙 × Index) × HistTensor)
      --   index : π₂ ∘ π₁
      --   hist  : π₂
      loopBody : Prog 0 ((𝟙 ×ₒ IDX) ×ₒ HistTensor nv nh nb) (HistTensor nv nh nb)
      loopBody =
        share (gen loadEvent ∘ (π₂ ∘ π₁))
          (ret (updH ∘ ⟨ π₂ , π₂ ∘ π₁ ⟩))
  in for nEvents initH loopBody (ret (gen (constI32 0) ∘ !))

-- Emit real SSA-named MLIR for a complete analysis event loop.
emitAnalysisKernelMLIR : (nEvents : ℕ) → Analysis → String
emitAnalysisKernelMLIR nEvents a = program (compileAnalysisProg nEvents a)

{-# OPTIONS --without-K --safe #-}

-- Vectorized SoA batch lowering for `HEP.DSL.Analysis.Analysis` via
-- `agda-mlir`'s `Syntax.Prog ΣHEP` and `Codegen.Prog`.
--
-- Processes `nChunks` batches of width `B` (`tensor<Bxf64>` / `tensor<Bxi1>`),
-- keeping kinematics, cuts, masks, and scale-factor updates fully vectorized
-- and branchless, with static `(lo, hi)` binning specs supplied via `BinTable`.
--
-- See `docs/TensorPlan.md` (Step 3).
module HEP.MLIR.LowerBatch where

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
  using (ΣHEP; printHEP; eqHEP; I32; IDX; BatchF64; BatchI1; HistTensor;
         constI32; constIdx;
         splatF64; splatI1; addVecF64; mulVecF64; selectVecF64;
         cmpGeVecF64; andVecI1; notVecI1;
         loadBatch; zeroHist; histAccumBatch)
open import Syntax.Free ΣHEP using (_⇒_; id; _∘_; gen; !; π₁; π₂; ⟨_,_⟩)
open import Syntax.Prog ΣHEP using (Prog; ret; for; share)
import Codegen.Prog as CP

open import HEP.DSL.Analysis using (Expr; Analysis)
open import HEP.DSL.Algebra using (ExprAlg; foldExpr; AnalysisAlg; foldAnalysis)
open import HEP.Backend.Static using (StaticReport; analyze; hists; varIds)

open CP printHEP eqHEP using (program)

------------------------------------------------------------------------
-- Binning specification side-table (uniform linear `[lo, hi]`)
------------------------------------------------------------------------

record BinSpec : Set where
  constructor mkBinSpec
  field
    binLo : ℕ
    binHi : ℕ

open BinSpec public

BinTable : Set
BinTable = List (String × BinSpec)

defaultBinSpec : BinSpec
defaultBinSpec = mkBinSpec 0 100

lookupBinSpec : String → BinTable → BinSpec
lookupBinSpec _ []                 = defaultBinSpec
lookupBinSpec k ((nm , spec) ∷ xs) with does (k StrP.≟ nm)
... | true  = spec
... | false = lookupBinSpec k xs

------------------------------------------------------------------------
-- Vectorized SoA event batch object & expression lowering
------------------------------------------------------------------------

-- SoA columnar chunk of width `B`:
--   (pt, njets, passTrig, isBarrel)
BatchEventObj : ℕ → Obj
BatchEventObj B = BatchF64 B ×ₒ BatchF64 B ×ₒ BatchI1 B ×ₒ BatchI1 B

lowerBatchExprAlg : (B : ℕ) → ExprAlg (BatchEventObj B ⇒ BatchF64 B)
lowerBatchExprAlg B = record
  { onLitN   = λ n → gen (splatF64 B n) ∘ !
  ; onPt     = π₁
  ; onNJets  = π₁ ∘ π₂
  ; onAdd    = λ a b → gen (addVecF64 B) ∘ ⟨ a , b ⟩
  ; onMul    = λ a b → gen (mulVecF64 B) ∘ ⟨ a , b ⟩
  ; onLitB   = λ { true  → gen (splatF64 B 1) ∘ !
                 ; false → gen (splatF64 B 0) ∘ ! }
  ; onTrig   = gen (selectVecF64 B)
                 ∘ ⟨ π₁ ∘ π₂ ∘ π₂ , ⟨ gen (splatF64 B 1) ∘ ! , gen (splatF64 B 0) ∘ ! ⟩ ⟩
  ; onBarrel = gen (selectVecF64 B)
                 ∘ ⟨ π₂ ∘ π₂ ∘ π₂ , ⟨ gen (splatF64 B 1) ∘ ! , gen (splatF64 B 0) ∘ ! ⟩ ⟩
  ; onGe     = λ a b →
                 let cmp = gen (cmpGeVecF64 B) ∘ ⟨ a , b ⟩
                 in gen (selectVecF64 B)
                      ∘ ⟨ cmp , ⟨ gen (splatF64 B 1) ∘ ! , gen (splatF64 B 0) ∘ ! ⟩ ⟩
  ; onEqN    = λ a b →
                 let ge1 = gen (cmpGeVecF64 B) ∘ ⟨ a , b ⟩
                     ge2 = gen (cmpGeVecF64 B) ∘ ⟨ b , a ⟩
                     eq  = gen (andVecI1 B) ∘ ⟨ ge1 , ge2 ⟩
                 in gen (selectVecF64 B)
                      ∘ ⟨ eq , ⟨ gen (splatF64 B 1) ∘ ! , gen (splatF64 B 0) ∘ ! ⟩ ⟩
  ; onAnd    = λ a b → gen (mulVecF64 B) ∘ ⟨ a , b ⟩
  ; onNot    = λ a →
                 let isZ = gen (cmpGeVecF64 B) ∘ ⟨ gen (splatF64 B 0) ∘ ! , a ⟩
                 in gen (selectVecF64 B)
                      ∘ ⟨ isZ , ⟨ gen (splatF64 B 1) ∘ ! , gen (splatF64 B 0) ∘ ! ⟩ ⟩
  ; onIte    = λ c t f →
                 let cNZ = gen (notVecI1 B) ∘ (gen (cmpGeVecF64 B) ∘ ⟨ gen (splatF64 B 0) ∘ ! , c ⟩)
                 in gen (selectVecF64 B) ∘ ⟨ cNZ , ⟨ t , f ⟩ ⟩
  }

lowerBatchExpr : (B : ℕ) → Expr → (BatchEventObj B ⇒ BatchF64 B)
lowerBatchExpr B = foldExpr (lowerBatchExprAlg B)

private
  joinPath : String → String → String
  joinPath "" name = name
  joinPath p  name = p ++ "/" ++ name

  maxBinsOf : List (String × ℕ) → ℕ
  maxBinsOf []            = 1
  maxBinsOf ((_ , b) ∷ xs) = b ⊔ maxBinsOf xs

  findHistIdx : String → List (String × ℕ) → ℕ
  findHistIdx _ []               = 0
  findHistIdx k ((nm , _) ∷ xs)  with does (k StrP.≟ nm)
  ... | true  = 0
  ... | false = suc (findHistIdx k xs)

  findVarIdx : Maybe ℕ → List ℕ → ℕ
  findVarIdx nothing  _  = 0
  findVarIdx (just v) xs = suc (findℕ v xs)
    where
      findℕ : ℕ → List ℕ → ℕ
      findℕ _ []       = 0
      findℕ k (x ∷ ys) with does (k ≟ x)
      ... | true  = 0
      ... | false = suc (findℕ k ys)

  batchExprToI1 : (B : ℕ) → Expr → (BatchEventObj B ⇒ BatchI1 B)
  batchExprToI1 B e =
    gen (notVecI1 B) ∘ (gen (cmpGeVecF64 B) ∘ ⟨ gen (splatF64 B 0) ∘ ! , lowerBatchExpr B e ⟩)

------------------------------------------------------------------------
-- Vectorized analysis lowering context & `AnalysisAlg`
------------------------------------------------------------------------

record BatchCtx (B nv nh nb : ℕ) : Set where
  constructor mkBCtx
  field
    bChanPath : String
    bVarId    : Maybe ℕ
    bReport   : StaticReport
    bBinTable : BinTable
    bMask     : BatchEventObj B ⇒ BatchI1 B
    bWeight   : BatchEventObj B ⇒ BatchF64 B

open BatchCtx

BatchFn : ℕ → ℕ → ℕ → ℕ → Set
BatchFn B nv nh nb = (BatchEventObj B ×ₒ HistTensor nv nh nb) ⇒ HistTensor nv nh nb

BatchM : ℕ → ℕ → ℕ → ℕ → Set
BatchM B nv nh nb = BatchCtx B nv nh nb → BatchFn B nv nh nb

lowerBatchAlg : ∀ {B nv nh nb} → AnalysisAlg (BatchM B nv nh nb)
lowerBatchAlg {B} {nv} {nh} {nb} = record
  { onEmpty  = λ _ → π₂
  ; onPar    = λ a b ctx →
                 let h₁ = a ctx
                 in b ctx ∘ ⟨ π₁ , h₁ ⟩
  ; onChan   = λ label body ctx →
                 body (record ctx { bChanPath = joinPath (bChanPath ctx) label })
  ; onWhen   = λ cond body ctx →
                 let m' = gen (andVecI1 B) ∘ ⟨ bMask ctx , batchExprToI1 B cond ⟩
                 in body (record ctx { bMask = m' })
  ; onBranch = λ cond t f ctx →
                 let c  = batchExprToI1 B cond
                     mt = gen (andVecI1 B) ∘ ⟨ bMask ctx , c ⟩
                     mf = gen (andVecI1 B) ∘ ⟨ bMask ctx , gen (notVecI1 B) ∘ c ⟩
                     ht = t (record ctx { bMask = mt })
                 in f (record ctx { bMask = mf }) ∘ ⟨ π₁ , ht ⟩
  ; onSF     = λ _ wExpr body ctx →
                 let w' = gen (mulVecF64 B) ∘ ⟨ bWeight ctx , lowerBatchExpr B wExpr ⟩
                 in body (record ctx { bWeight = w' })
  ; onVar    = λ v body ctx →
                 body (record ctx { bVarId = just v })
  ; onHist1D = λ name nBins obsExpr ctx →
                 let rep    = bReport ctx
                     path   = joinPath (bChanPath ctx) name
                     spec   = lookupBinSpec path (bBinTable ctx)
                     vIdx   = findVarIdx (bVarId ctx) (varIds rep)
                     hIdx   = findHistIdx path (hists rep)
                     ev     = π₁
                     hist   = π₂
                     obs    = lowerBatchExpr B obsExpr ∘ ev
                     mask   = bMask ctx ∘ ev
                     weight = bWeight ctx ∘ ev
                     vConst = gen (constIdx vIdx) ∘ !
                     hConst = gen (constIdx hIdx) ∘ !
                 in gen (histAccumBatch B nv nh nb (binLo spec) (binHi spec))
                      ∘ ⟨ hist , ⟨ vConst , ⟨ hConst , ⟨ mask , ⟨ weight , obs ⟩ ⟩ ⟩ ⟩ ⟩
  }

------------------------------------------------------------------------
-- Complete vectorized chunk loop `Prog 0 𝟙 I32` & real MLIR emission
------------------------------------------------------------------------

compileBatchProg : (B nChunks : ℕ) → BinTable → Analysis → Prog 0 𝟙 I32
compileBatchProg B nChunks bins a =
  let rep   = analyze a
      nv    = suc (length (varIds rep))
      nh    = 1 ⊔ length (hists rep)
      nb    = maxBinsOf (hists rep)
      initH = gen (zeroHist nv nh nb) ∘ !
      initCtx : BatchCtx B nv nh nb
      initCtx = mkBCtx "" nothing rep bins
                  (gen (splatI1 B true) ∘ !)
                  (gen (splatF64 B 1) ∘ !)
      updH  = foldAnalysis lowerBatchAlg a initCtx
      loopBody : Prog 0 ((𝟙 ×ₒ IDX) ×ₒ HistTensor nv nh nb) (HistTensor nv nh nb)
      loopBody =
        share (gen (loadBatch B) ∘ (π₂ ∘ π₁))
          (ret (updH ∘ ⟨ π₂ , π₂ ∘ π₁ ⟩))
  in for nChunks initH loopBody (ret (gen (constI32 0) ∘ !))

emitBatchKernelMLIR : (B nChunks : ℕ) → BinTable → Analysis → String
emitBatchKernelMLIR B nChunks bins a = program (compileBatchProg B nChunks bins a)

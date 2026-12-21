{-# OPTIONS --without-K --safe #-}

-- Lowering backend algebra to a typed, vectorized MLIR-like IR.
--
-- Shows how the exact same `AnalysisAlg` interface lowers a declarative HEP
-- analysis into a single fused loop body (`scf.for`) with:
--   * `ifStmt`    — `scf.if` (for Selective `when` / `branch`),
--   * `mulSF`     — scalar `f64` weight register update (zero hash maps!),
--   * `histAccum` — dense tensor accumulation `memref<nBins x 3 x f64>`,
--   * `seq`       — fused sequential execution inside one event pass.
module HEP.Backend.VectorIR where

open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ)
open import Data.Nat.Show using (show)
open import Data.String.Base using (String) renaming (_++_ to _++ₛ_)

open import HEP.DSL.Analysis using (Expr; Analysis)
open import HEP.DSL.Algebra using (ExprAlg; foldExpr; AnalysisAlg; foldAnalysis)

-- Pretty-print an expression in MLIR-like SSA/infix form.
showExprAlg : ExprAlg String
showExprAlg = record
  { onLitN   = λ n → show n
  ; onPt     = "%pt"
  ; onNJets  = "%njets"
  ; onAdd    = λ a b → "(arith.addi " ++ₛ a ++ₛ ", " ++ₛ b ++ₛ ")"
  ; onMul    = λ a b → "(arith.muli " ++ₛ a ++ₛ ", " ++ₛ b ++ₛ ")"
  ; onLitB   = λ { true → "true" ; false → "false" }
  ; onTrig   = "%pass_trig"
  ; onBarrel = "%is_barrel"
  ; onGe     = λ a b → "(arith.cmpi sge, " ++ₛ a ++ₛ ", " ++ₛ b ++ₛ ")"
  ; onEqN    = λ a b → "(arith.cmpi eq, " ++ₛ a ++ₛ ", " ++ₛ b ++ₛ ")"
  ; onAnd    = λ a b → "(arith.andi " ++ₛ a ++ₛ ", " ++ₛ b ++ₛ ")"
  ; onNot    = λ a → "(arith.xori " ++ₛ a ++ₛ ", true)"
  ; onIte    = λ c t f → "(arith.select " ++ₛ c ++ₛ ", " ++ₛ t ++ₛ ", " ++ₛ f ++ₛ ")"
  }

showExpr : Expr → String
showExpr = foldExpr showExprAlg

-- Minimal vectorized/MLIR-like statement IR for a single fused event kernel.
data VecStmt : Set where
  nop       : VecStmt
  seq       : VecStmt → VecStmt → VecStmt
  ifStmt    : String → VecStmt → VecStmt → VecStmt
  mulSF     : ℕ → String → VecStmt → VecStmt
  histAccum : String → Maybe ℕ → ℕ → String → VecStmt

-- Lowering context tracked statically during compilation (zero runtime cost).
record LowerCtx : Set where
  constructor mkLowerCtx
  field
    lowerChan : String
    lowerVar  : Maybe ℕ

open LowerCtx public

LowerM : Set
LowerM = LowerCtx → VecStmt

private
  joinPath : String → String → String
  joinPath "" name = name
  joinPath p  name = p ++ₛ "/" ++ₛ name

vectorIRAlg : AnalysisAlg LowerM
vectorIRAlg = record
  { onEmpty  = λ _ → nop
  ; onPar    = λ a b ctx → seq (a ctx) (b ctx)
  ; onChan   = λ label body ctx →
                 body (record ctx { lowerChan = joinPath (lowerChan ctx) label })
  ; onWhen   = λ cond body ctx →
                 ifStmt (showExpr cond) (body ctx) nop
  ; onBranch = λ cond t f ctx →
                 ifStmt (showExpr cond) (t ctx) (f ctx)
  ; onSF     = λ slotId wExpr body ctx →
                 mulSF slotId (showExpr wExpr) (body ctx)
  ; onVar    = λ v body ctx →
                 body (record ctx { lowerVar = just v })
  ; onHist1D = λ name nBins obsExpr ctx →
                 histAccum (joinPath (lowerChan ctx) name)
                           (lowerVar ctx)
                           nBins
                           (showExpr obsExpr)
  }

lowerAnalysis : Analysis → VecStmt
lowerAnalysis a = foldAnalysis vectorIRAlg a (mkLowerCtx "" nothing)

-- Render the lowered IR as readable MLIR-inspired pseudocode.
renderStmt : String → VecStmt → String
renderStmt _ nop = ""
renderStmt ind (seq a b) = renderStmt ind a ++ₛ renderStmt ind b
renderStmt ind (ifStmt cond t nop) =
  ind ++ₛ "scf.if " ++ₛ cond ++ₛ " {\n"
  ++ₛ renderStmt (ind ++ₛ "  ") t
  ++ₛ ind ++ₛ "}\n"
renderStmt ind (ifStmt cond t f) =
  ind ++ₛ "scf.if " ++ₛ cond ++ₛ " {\n"
  ++ₛ renderStmt (ind ++ₛ "  ") t
  ++ₛ ind ++ₛ "} else {\n"
  ++ₛ renderStmt (ind ++ₛ "  ") f
  ++ₛ ind ++ₛ "}\n"
renderStmt ind (mulSF slotId wStr body) =
  ind ++ₛ "%w_sf" ++ₛ show slotId ++ₛ " = arith.mul %w, " ++ₛ wStr ++ₛ "\n"
  ++ₛ renderStmt ind body
renderStmt ind (histAccum name mv nBins obs) =
  ind ++ₛ "hep.hist_accum @" ++ₛ name
  ++ₛ varTag mv
  ++ₛ " [bins=" ++ₛ show nBins ++ₛ "] obs=" ++ₛ obs ++ₛ "\n"
  where
    varTag : Maybe ℕ → String
    varTag nothing  = " [nominal]"
    varTag (just v) = " [var=" ++ₛ show v ++ₛ "]"

emitKernel : Analysis → String
emitKernel a =
  "func.func @hep_kernel(%events: memref<?x!hep.event>) {\n"
  ++ₛ "  scf.for %i = 0 to %N step 1 {\n"
  ++ₛ renderStmt "    " (lowerAnalysis a)
  ++ₛ "  }\n"
  ++ₛ "  return\n"
  ++ₛ "}\n"

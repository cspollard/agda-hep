{-# OPTIONS --without-K --safe #-}

-- Lowers `HEP.DSL` expressions and analyses into `agda-mlir`'s
-- `Syntax.Free ΣHEP` / `Syntax.Prog ΣHEP` and emits SSA-named MLIR.
--
-- One lowering serves both kernels: it is parameterized by the lane `Width`
-- (`one` event per iteration, or a `batch B` of them). The output tensor shape
-- and all histogram/variation indices come from `HEP.Backend.Plan`. The update
-- is printed with `agda-mlir`'s CSE and block printer inside our own function
-- header and loop.
module HEP.MLIR.LowerAnalysis where

open import Data.Bool.Base using (Bool; true; if_then_else_)
open import Data.List.Base using (List; []; _∷_; concat; length; upTo) renaming (map to mapˡ; _++_ to _++ˡ_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Nat.Show using (show)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (_≤ᵇ_)
open import Data.String.Base using (String; _++_; unlines)
open import Function.Base using (case_of_)

open import Syntax.Ty using (Obj; ‵_; _,_) renaming (_×_ to _×ₒ_)
open import Codegen.Emit using (Names; module Emit)

open import HEP.DSL.Types
open import HEP.DSL.Analysis using (Expr; Analysis)
open import HEP.DSL.Algebra using (ExprAlg; foldExpr; AnalysisAlg; foldAnalysis)
open import HEP.DSL.Variations using (Universe; universes)
open import HEP.DSL.Dependence using (reaches)
open import HEP.Backend.Eval using (active)
open import HEP.Backend.Plan
open import HEP.MLIR.Sig
open import Syntax.Free ΣHEP using (_⇒_; _∘_; gen; !; π₁; π₂; ⟨_,_⟩)
open import Codegen.Block ΣHEP using (ext; ε)
open import Codegen.Functor ΣHEP using (emit)
open import Codegen.CSE ΣHEP eqHEP using (cseC)

open Emit printHEP using (func; render; printBlockWith)

------------------------------------------------------------------------
-- Expressions: functions of the event (or chunk) index
------------------------------------------------------------------------

ValObj : Width → BTy → Obj
ValObj w num  = NumObj w
ValObj w bool = MaskObj w

private
  loadCol : (w : Width) (τ : BTy) → String → IDX ⇒ ValObj w τ
  loadCol w num  name = gen (loadNum w name)
  loadCol w bool name = gen (loadMask w name)

  select : (w : Width) (τ : BTy)
         → IDX ⇒ MaskObj w → IDX ⇒ ValObj w τ → IDX ⇒ ValObj w τ → IDX ⇒ ValObj w τ
  select w num  c t f = gen (selectF w) ∘ ⟨ c , ⟨ t , f ⟩ ⟩
  select w bool c t f = gen (selectI w) ∘ ⟨ c , ⟨ t , f ⟩ ⟩

-- The universe is known at lowering time, so `varied` picks a side here and
-- costs nothing at run time.
lowerExpr : ∀ {Γ τ} (w : Width) → Universe → Expr Γ τ → IDX ⇒ ValObj w τ
lowerExpr {Γ} w u = go
  where
    open Expr
    go : ∀ {τ} → Expr Γ τ → IDX ⇒ ValObj w τ
    go (col {τ} r)     = loadCol w τ (refName r)
    go (lit d)         = gen (constF w d) ∘ !
    go (litB b)        = gen (constB w b) ∘ !
    go (add a b)       = gen (addF w) ∘ ⟨ go a , go b ⟩
    go (mul a b)       = gen (mulF w) ∘ ⟨ go a , go b ⟩
    go (ge a b)        = gen (cmpGeF w) ∘ ⟨ go a , go b ⟩
    go (eqN a b)       = gen (cmpEqF w) ∘ ⟨ go a , go b ⟩
    go (andB a b)      = gen (andI w) ∘ ⟨ go a , go b ⟩
    go (orB a b)       = gen (orI w) ∘ ⟨ go a , go b ⟩
    go (notB a)        = gen (notI w) ∘ go a
    go (ite {τ} c t f) = select w τ (go c) (go t) (go f)
    go (varied v a b)  = if active u v then go b else go a

-- A scalar expression as a function of the event index.
emitExprMLIR : ∀ {Γ} → String → Expr Γ num → String
emitExprMLIR name e = render (func name IDX F64 (lowerExpr one nothing e) ∷ [])

------------------------------------------------------------------------
-- Analyses: masked, branchless updates of the histogram tensor
------------------------------------------------------------------------

record KernelCtx (w : Width) : Set where
  constructor mkKCtx
  field
    kChanPath : String
    kUniverse : Universe
    kMask     : IDX ⇒ MaskObj w
    kWeight   : IDX ⇒ NumObj w

open KernelCtx

-- The histogram tensor of a plan.
HistObj : Plan → Obj
HistObj p = HistTensor (nVarSlots p) (nHistSlots p) (nBinSlots p)

-- A lowered fragment transforms the histogram tensor given the current index.
KernelFn : Plan → Set
KernelFn p = (IDX ×ₒ HistObj p) ⇒ HistObj p

KernelM : Width → Plan → Set
KernelM w p = KernelCtx w → KernelFn p

private
  idxC : ∀ {A} → ℕ → A ⇒ IDX
  idxC n = gen (constIdx n) ∘ !

  f64C : ∀ {A} → Decimal → A ⇒ F64
  f64C d = gen (constF one d) ∘ !

  -- Accumulate one fill (or one batch of fills) into slot `(v, h)`.
  -- A degenerate axis fills nothing (no bins) or only bin 0 (`hi ≤ lo`),
  -- matching `HEP.Backend.Eval.binOf`.
  accum : (w : Width) (p : Plan) (v h : ℕ) → Axis
        → IDX ⇒ MaskObj w → IDX ⇒ NumObj w → IDX ⇒ NumObj w → KernelFn p
  accum w p v h (mkAxis zero    _  _)  _    _   _   = π₂
  accum w p v h (mkAxis (suc n) lo hi) mask wgt obs = go w mask wgt obs
    where
      -- With a single bin the range is irrelevant.
      degenerate : Bool
      degenerate = toℚ hi ≤ᵇ toℚ lo
      bins : ℕ
      bins = if degenerate then 1 else suc n
      hi′ : Decimal
      hi′ = if degenerate then natD 1 else hi
      lo′ : Decimal
      lo′ = if degenerate then natD 0 else lo

      go : (w : Width)
         → IDX ⇒ MaskObj w → IDX ⇒ NumObj w → IDX ⇒ NumObj w → KernelFn p
      go one mask wgt obs =
        let o   = obs ∘ π₁
            bin = gen binIndex ∘ ⟨ o , ⟨ f64C (natD bins) , ⟨ f64C lo′ , f64C hi′ ⟩ ⟩ ⟩
        in gen (histAccum (nVarSlots p) (nHistSlots p) (nBinSlots p))
             ∘ ⟨ π₂ , ⟨ idxC v , ⟨ idxC h , ⟨ bin , ⟨ mask ∘ π₁ , ⟨ wgt ∘ π₁ , o ⟩ ⟩ ⟩ ⟩ ⟩ ⟩
      go (batch B) mask wgt obs =
        gen (histAccumBatch B (nVarSlots p) (nHistSlots p) (nBinSlots p))
          ∘ ⟨ π₂ , ⟨ idxC v , ⟨ idxC h , ⟨ mask ∘ π₁ , ⟨ wgt ∘ π₁ , ⟨ obs ∘ π₁
              , ⟨ f64C (natD bins) , ⟨ f64C lo′ , f64C hi′ ⟩ ⟩ ⟩ ⟩ ⟩ ⟩ ⟩ ⟩

-- `needed u h`: must histogram `h` be filled in universe `u`?
lowerAnalysisAlg : ∀ {Γ} (w : Width) (p : Plan) → (Universe → String → Bool)
                 → AnalysisAlg Γ (KernelM w p)
lowerAnalysisAlg w p needed = record
  { onEmpty  = λ _ → π₂
  ; onPar    = λ a b ctx → b ctx ∘ ⟨ π₁ , a ctx ⟩
  ; onChan   = λ label body ctx →
                 body (record ctx { kChanPath = joinPath (kChanPath ctx) label })
  ; onWhen   = λ cond body ctx →
                 body (record ctx { kMask = and (kMask ctx) (lowerExpr w (kUniverse ctx) cond) })
  ; onBranch = λ cond t f ctx →
                 let c  = lowerExpr w (kUniverse ctx) cond
                     ht = t (record ctx { kMask = and (kMask ctx) c })
                     mf = and (kMask ctx) (gen (notI w) ∘ c)
                 in f (record ctx { kMask = mf }) ∘ ⟨ π₁ , ht ⟩
  ; onSF     = λ _ wExpr body ctx →
                 body (record ctx
                   { kWeight = gen (mulF w) ∘ ⟨ kWeight ctx , lowerExpr w (kUniverse ctx) wExpr ⟩ })
  ; onHist1D = λ name x obs ctx →
                 let path = joinPath (kChanPath ctx) name
                 in if needed (kUniverse ctx) path
                    then accum w p
                           (findVarIdx (kUniverse ctx) (planVars p))
                           (findHistIdx path (planHists p))
                           x (kMask ctx) (kWeight ctx)
                           (lowerExpr w (kUniverse ctx) obs)
                    else π₂
  }
  where
    and : IDX ⇒ MaskObj w → IDX ⇒ MaskObj w → IDX ⇒ MaskObj w
    and a b = gen (andI w) ∘ ⟨ a , b ⟩

------------------------------------------------------------------------
-- The kernel function
------------------------------------------------------------------------

private
  -- The per-event (or per-chunk) histogram update for analysis `a`.
  updateOf : ∀ {Γ} (w : Width) (a : Analysis Γ) → KernelFn (planOf a)
  updateOf w a = go (universes (planVars p))
    where
      p = planOf a

      -- Slots a variation does not reach are copied from nominal afterwards
      -- (`emitFinalize`).
      needed : Universe → String → Bool
      needed nothing  _ = true
      needed (just v) h = reaches a v h

      inUniverse : Universe → KernelFn p
      inUniverse u =
        foldAnalysis (lowerAnalysisAlg w p needed) a
          (mkKCtx "" u (gen (constB w true) ∘ !) (gen (loadWeight w)))

      -- One update per universe, threading the histogram through them. CSE
      -- shares the column loads, cuts and weights that do not vary.
      go : List Universe → KernelFn p
      go []       = π₂
      go (u ∷ us) = go us ∘ ⟨ π₁ , inUniverse u ⟩

  memrefTy : BTy → String
  memrefTy num  = "memref<?xf64>"
  memrefTy bool = "memref<?xi8>"

  columnArgs : Schema → String
  columnArgs []            = ""
  columnArgs ((n ∶ τ) ∷ Γ) = "%col_" ++ n ++ ": " ++ memrefTy τ ++ ", " ++ columnArgs Γ

-- `@name(columns…, %weight, %begin, %end, %hist)`: a single fused `scf.for`
-- over indices `[begin, end)` that ADDS its fills into `%hist` (so results from
-- different calls merge, and the caller zeroes it first). An index is an event
-- for `w = one` and a chunk of `B` events for `w = batch B`.
-- Column names must be valid MLIR identifiers.
emitKernel : ∀ {Γ} → Width → String → Analysis Γ → String
emitKernel {Γ} w name a =
  let p  = planOf a
      ty = histShapeStr (nVarSlots p) (nHistSlots p) (nBinSlots p)
      mr = "memref<" ++ show (nVarSlots p) ++ "x" ++ show (nHistSlots p) ++ "x"
             ++ show (nBinSlots p) ++ "x3xf64>"
      input : Names (IDX ×ₒ HistObj p)
      input = ‵ "%i" , ‵ "%h"
  in case printBlockWith "%v" (cseC (emit (updateOf w a))) (ext ε input) 0 of λ where
       (body , ‵ result) → unlines
         ( ("func.func @" ++ name ++ "(" ++ columnArgs Γ
              ++ "%weight: memref<?xf64>, %begin: index, %end: index, %hist: " ++ mr
              ++ ") attributes {llvm.emit_c_interface} {")
         ∷ "  %step = arith.constant 1 : index"
         ∷ ("  %init = bufferization.to_tensor %hist restrict writable : " ++ mr ++ " to " ++ ty)
         ∷ ("  %out = scf.for %i = %begin to %end step %step iter_args(%h = %init) -> (" ++ ty ++ ") {")
         ∷ mapˡ (λ l → "    " ++ l) body
           ++ˡ ("    scf.yield " ++ result ++ " : " ++ ty)
             ∷ "  }"
             ∷ ("  bufferization.materialize_in_destination %out in restrict writable %hist : ("
                  ++ ty ++ ", " ++ mr ++ ") -> ()")
             ∷ "  return"
             ∷ "}"
             ∷ [] )

-- `@name(%hist)`: copies the nominal slot into every `(variation, histogram)`
-- slot the kernels leave empty (`Plan.nominalCopies`). Call it after filling
-- and merging, before reading `%hist`. It overwrites, so calling it twice, or
-- merging finalised histograms and calling it again, is harmless.
emitFinalize : ∀ {Γ} → String → Analysis Γ → String
emitFinalize name a =
  let p  = planOf a
      mr = "memref<" ++ show (nVarSlots p) ++ "x" ++ show (nHistSlots p) ++ "x"
             ++ show (nBinSlots p) ++ "x3xf64>"
      copies = nominalCopies a
  in unlines
       ( ("func.func @" ++ name ++ "(%hist: " ++ mr
            ++ ") attributes {llvm.emit_c_interface} {")
       ∷ "  %zero = arith.constant 0 : index"
       ∷ "  %one = arith.constant 1 : index"
       ∷ "  %three = arith.constant 3 : index"
       ∷ ("  %bins = arith.constant " ++ show (nBinSlots p) ++ " : index")
       ∷ concat (mapˡ constants (upTo (length copies)) )
       ++ˡ "  scf.for %b = %zero to %bins step %one {"
         ∷ "    scf.for %m = %zero to %three step %one {"
         ∷ concat (mapˡ copy (upTo (length copies)))
       ++ˡ "    }"
         ∷ "  }"
         ∷ "  return"
         ∷ "}"
         ∷ [] )
  where
    at : ℕ → List (ℕ × ℕ) → ℕ × ℕ
    at _       []       = 0 , 0
    at zero    (c ∷ _)  = c
    at (suc n) (_ ∷ cs) = at n cs

    constants : ℕ → List String
    constants k =
      let (v , h) = at k (nominalCopies a)
      in ("  %v" ++ show k ++ " = arith.constant " ++ show v ++ " : index")
       ∷ ("  %h" ++ show k ++ " = arith.constant " ++ show h ++ " : index")
       ∷ []

    copy : ℕ → List String
    copy k =
      let p  = planOf a
          mr = "memref<" ++ show (nVarSlots p) ++ "x" ++ show (nHistSlots p) ++ "x"
                 ++ show (nBinSlots p) ++ "x3xf64>"
          x  = "%x" ++ show k
          h  = "%h" ++ show k
      in ("      " ++ x ++ " = memref.load %hist[%zero, " ++ h ++ ", %b, %m] : " ++ mr)
       ∷ ("      memref.store " ++ x ++ ", %hist[%v" ++ show k ++ ", " ++ h ++ ", %b, %m] : " ++ mr)
       ∷ []

emitAnalysisKernelMLIR : ∀ {Γ} → String → Analysis Γ → String
emitAnalysisKernelMLIR = emitKernel one

emitBatchKernelMLIR : ∀ {Γ} → (B : ℕ) → String → Analysis Γ → String
emitBatchKernelMLIR B = emitKernel (batch B)

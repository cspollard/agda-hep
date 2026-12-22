{-# OPTIONS --without-K --safe #-}

-- Lowers `HEP.DSL` expressions and core programs (`HEP.Core.Program`) into
-- `agda-mlir`'s `Syntax.Free ΣHEP` / `Syntax.Prog ΣHEP` and emits SSA-named
-- MLIR. An analysis is elaborated (`HEP.Core.Elaborate`) and then lowered by
-- one fold, which fills histograms and cutflow together.
--
-- One lowering serves both kernels: it is parameterized by the lane `Width`
-- (`one` event per iteration, or a `batch B` of them). The output tensor shape
-- and all histogram/variation indices come from `HEP.Backend.Plan`. The update
-- is printed with `agda-mlir`'s CSE and block printer inside our own function
-- header and loop.
module HEP.MLIR.LowerAnalysis where

open import Data.Bool.Base using (Bool; true; if_then_else_)
open import Data.Char.Base using (Char)
open import Data.List.Base using (List; []; _∷_; concat; concatMap; foldr; length; upTo) renaming (map to mapˡ; _++_ to _++ˡ_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Nat.Show using (show)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.String.Base using (String; _++_; unlines; fromList; toList)
open import Function.Base using (case_of_)

open import Syntax.Ty using (Obj; ‵_; _,_) renaming (_×_ to _×ₒ_)
open import Codegen.Emit using (Names; module Emit)

open import HEP.DSL.Types
open import HEP.DSL.Analysis using (Expr; Analysis)
open import HEP.DSL.Variations using (Universe; universes)
open import HEP.DSL.Dependence using (reaches; selects)
open import HEP.Backend.Cutflow using (cutSites)
open import HEP.Backend.Eval using (active)
open import HEP.Backend.Plan
open import HEP.Core.Program using (Summary; moments; counts; Site; Program; skip; _&_; guard; scale; put)
open import HEP.Core.Elaborate using (elaborate)
open import HEP.Core.Resolve using (resolve; resolves)
open import HEP.MLIR.Sig
open import HEP.MLIR.Body using (loadCol; select; printHEP)
open import Syntax.Free ΣHEP using (_⇒_; _∘_; gen; !; π₁; π₂; ⟨_,_⟩)
open import Codegen.Block ΣHEP using (ext; ε)
open import Codegen.Functor ΣHEP using (emit)
open import Codegen.CSE ΣHEP eqHEP using (cseC)

open Emit printHEP using (func; render; printBlockWith)

------------------------------------------------------------------------
-- Expressions: functions of the event (or chunk) index
------------------------------------------------------------------------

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
    go (fold {fs} c items start step result) =
      gen (foldOver w (refName c) fs Γ (resolves u items) (resolves u start) (resolves u step)
             (resolve u result))

-- A scalar expression as a function of the event index.
emitExprMLIR : ∀ {Γ} → String → Expr Γ num → String
emitExprMLIR name e = render (func name IDX F64 (lowerExpr one nothing e) ∷ [])

------------------------------------------------------------------------
-- Programs: masked, branchless updates of the output tensors
------------------------------------------------------------------------

record KernelCtx (w : Width) : Set where
  constructor mkKCtx
  field
    kUniverse : Universe
    kMask     : IDX ⇒ MaskObj w
    kWeight   : IDX ⇒ NumObj w

open KernelCtx

-- The histogram tensor of a plan, and the cutflow tensor with `n` rows.
HistObj : Plan → Obj
HistObj p = HistTensor (nVarSlots p) (nHistSlots p) (nBinSlots p)

CutObj : Plan → ℕ → Obj
CutObj p n = CutTensor (nVarSlots p) n

-- Everything a kernel accumulates: the product of its outputs.
OutObj : Plan → ℕ → Obj
OutObj p n = HistObj p ×ₒ CutObj p n

-- A lowered fragment transforms the outputs given the current index.
KernelFn : Plan → ℕ → Set
KernelFn p n = (IDX ×ₒ OutObj p n) ⇒ OutObj p n

HistFn : Plan → Set
HistFn p = (IDX ×ₒ HistObj p) ⇒ HistObj p

private
  idxC : ∀ {A} → ℕ → A ⇒ IDX
  idxC n = gen (constIdx n) ∘ !

-- Accumulate one fill (or one batch of fills) into slot `(v, h)`.
-- An axis with no bins has no cells.
accum : (w : Width) (p : Plan) (v h : ℕ) → Axis
      → IDX ⇒ MaskObj w → IDX ⇒ NumObj w → IDX ⇒ NumObj w → HistFn p
accum w p v h (mkAxis zero    _  _)  _    _   _   = π₂
accum w p v h x@(mkAxis (suc _) _ _) mask wgt obs = go w mask wgt obs
  where
    go : (w : Width)
       → IDX ⇒ MaskObj w → IDX ⇒ NumObj w → IDX ⇒ NumObj w → HistFn p
    go one mask wgt obs =
      gen (histAccum (nVarSlots p) (nHistSlots p) (nBinSlots p))
        ∘ ⟨ π₂ , ⟨ idxC v , ⟨ idxC h , ⟨ gen (binIndex x) ∘ (obs ∘ π₁)
            , ⟨ mask ∘ π₁ , ⟨ wgt ∘ π₁ , obs ∘ π₁ ⟩ ⟩ ⟩ ⟩ ⟩ ⟩
    go (batch B) mask wgt obs =
      gen (histAccumBatch B (nVarSlots p) (nHistSlots p) (nBinSlots p) x)
        ∘ ⟨ π₂ , ⟨ idxC v , ⟨ idxC h , ⟨ mask ∘ π₁ , ⟨ wgt ∘ π₁ , obs ∘ π₁ ⟩ ⟩ ⟩ ⟩ ⟩

-- Accumulate into one of the two outputs, leaving the other alone.
putHist : ∀ {Γ} (w : Width) (p : Plan) (n : ℕ) → String → Axis → Expr Γ num
        → KernelCtx w → KernelFn p n
putHist w p n path x e ctx =
  ⟨ accum w p (findVarIdx (kUniverse ctx) (planVars p)) (findHistIdx path (planHists p))
          x (kMask ctx) (kWeight ctx) (lowerExpr w (kUniverse ctx) e)
      ∘ ⟨ π₁ , π₁ ∘ π₂ ⟩
  , π₂ ∘ π₂ ⟩

putCut : ∀ {Γ} (w : Width) (p : Plan) (n row : ℕ) → Expr Γ bool
       → KernelCtx w → KernelFn p n
putCut w p n k c ctx =
  ⟨ π₁ ∘ π₂
  , gen (cutAccum w (nVarSlots p) n)
      ∘ ⟨ π₂ ∘ π₂ , ⟨ idxC (findVarIdx (kUniverse ctx) (planVars p)) , ⟨ idxC k
          , ⟨ kMask ctx ∘ π₁ , ⟨ lowerExpr w (kUniverse ctx) c ∘ π₁ , kWeight ctx ∘ π₁ ⟩ ⟩ ⟩ ⟩ ⟩ ⟩

-- `needed s site`: must this output be filled in the current universe?
-- Each summary has its own accumulation primitive; everything else about a
-- program is masks and weights.
lowerProgram : ∀ {Γ} (w : Width) (p : Plan) (n : ℕ)
             → ((s : Summary) → Site s → Universe → Bool)
             → Program Γ → KernelCtx w → KernelFn p n
lowerProgram {Γ} w p n needed = go
  where
    lower : ∀ {τ} → KernelCtx w → Expr Γ τ → IDX ⇒ ValObj w τ
    lower ctx = lowerExpr w (kUniverse ctx)

    go : Program Γ → KernelCtx w → KernelFn p n
    go skip        ctx = π₂
    go (a & b)     ctx = go b ctx ∘ ⟨ π₁ , go a ctx ⟩
    go (guard c a) ctx =
      go a (record ctx { kMask = gen (andI w) ∘ ⟨ kMask ctx , lower ctx c ⟩ })
    go (scale v a) ctx =
      go a (record ctx { kWeight = gen (mulF w) ∘ ⟨ kWeight ctx , lower ctx v ⟩ })
    go (put moments (path , x) e) ctx =
      if needed moments (path , x) (kUniverse ctx)
      then putHist w p n path x e ctx else π₂
    go (put counts k c) ctx =
      if needed counts k (kUniverse ctx)
      then putCut w p n k c ctx else π₂

------------------------------------------------------------------------
-- The kernel function
------------------------------------------------------------------------

-- Rows of the cutflow tensor.
nCuts : ∀ {Γ} → Analysis Γ → ℕ
nCuts a = length (cutSites "" a)

-- Which outputs have to be filled in a universe. Slots a variation does not
-- reach are copied from nominal afterwards (`emitFinalize`), as is the whole
-- cutflow of a variation no cut or weight depends on.
neededBy : ∀ {Γ} → Analysis Γ → (s : Summary) → Site s → Universe → Bool
neededBy a _       _          nothing  = true
neededBy a moments (path , _) (just v) = reaches a v path
neededBy a counts  _          (just v) = selects v a

rootCtx : (w : Width) → Universe → KernelCtx w
rootCtx w u = mkKCtx u (gen (constB w true) ∘ !) (gen (loadWeight w))

-- One update per universe, threading the outputs through them. CSE shares the
-- column loads, cuts and weights that do not vary.
lowerUniverses : ∀ {Γ} (w : Width) (p : Plan) (n : ℕ)
               → ((s : Summary) → Site s → Universe → Bool)
               → Program Γ → List Universe → KernelFn p n
lowerUniverses w p n needed prog []       = π₂
lowerUniverses w p n needed prog (u ∷ us) =
  lowerUniverses w p n needed prog us
    ∘ ⟨ π₁ , lowerProgram w p n needed prog (rootCtx w u) ⟩

-- The per-event (or per-chunk) update of both outputs for analysis `a`.
updateOf : ∀ {Γ} (w : Width) (a : Analysis Γ) → KernelFn (planOf a) (nCuts a)
updateOf w a =
  lowerUniverses w (planOf a) (nCuts a) (neededBy a) (elaborate a)
                 (universes (planVars (planOf a)))

private
  histMemref : Plan → String
  histMemref p =
    "memref<" ++ show (nVarSlots p) ++ "x" ++ show (nHistSlots p) ++ "x"
      ++ show (nBinSlots p) ++ "x3xf64>"

  cutMemref : Plan → ℕ → String
  cutMemref p n = "memref<" ++ show (nVarSlots p) ++ "x" ++ show n ++ "x4xf64>"

  memrefTy : BTy → String
  memrefTy num  = "memref<?xf64>"
  memrefTy bool = "memref<?xi8>"

  fieldArgs : String → Fields → String
  fieldArgs c []             = ""
  fieldArgs c ((n , τ) ∷ fs) =
    "%obj_" ++ c ++ "." ++ n ++ ": " ++ memrefTy τ ++ ", " ++ fieldArgs c fs

  columnArgs : Schema → String
  columnArgs []             = ""
  columnArgs ((n ∶ τ) ∷ Γ)  = "%col_" ++ n ++ ": " ++ memrefTy τ ++ ", " ++ columnArgs Γ
  columnArgs ((c ∶* fs) ∷ Γ) =
    "%off_" ++ c ++ ": memref<?xi64>, " ++ fieldArgs c fs ++ columnArgs Γ

-- `@name(columns…, %weight, %begin, %end, %hist, %cutflow)`: a single fused
-- `scf.for` over indices `[begin, end)` that ADDS its fills into `%hist` and its
-- counts into `%cutflow` (so results from different calls merge, and the caller
-- zeroes both first; the two must not overlap). An index is an event for
-- `w = one` and a chunk of `B` events for `w = batch B`.
-- Column names must be valid MLIR identifiers.
emitKernel : ∀ {Γ} → Width → String → Analysis Γ → String
emitKernel {Γ} w name a =
  let p   = planOf a
      ty  = histShapeStr (nVarSlots p) (nHistSlots p) (nBinSlots p)
      mr  = histMemref p
      cty = cutShapeStr (nVarSlots p) (nCuts a)
      cmr = cutMemref p (nCuts a)
      input : Names (IDX ×ₒ (HistObj p ×ₒ CutObj p (nCuts a)))
      input = ‵ "%i" , (‵ "%h" , ‵ "%cf")
  in case printBlockWith "%v" (cseC (emit (updateOf w a))) (ext ε input) 0 of λ where
       (body , (‵ hres , ‵ cres)) → unlines
         ( ("func.func @" ++ name ++ "(" ++ columnArgs Γ
              ++ "%weight: memref<?xf64>, %begin: index, %end: index, %hist: " ++ mr
              ++ ", %cutflow: " ++ cmr ++ ") attributes {llvm.emit_c_interface} {")
         ∷ "  %step = arith.constant 1 : index"
         ∷ ("  %init = bufferization.to_tensor %hist restrict writable : " ++ mr ++ " to " ++ ty)
         ∷ ("  %cinit = bufferization.to_tensor %cutflow restrict writable : " ++ cmr ++ " to " ++ cty)
         ∷ ("  %out:2 = scf.for %i = %begin to %end step %step iter_args(%h = %init, %cf = %cinit) -> ("
              ++ ty ++ ", " ++ cty ++ ") {")
         ∷ mapˡ (λ l → "    " ++ l) body
           ++ˡ ("    scf.yield " ++ hres ++ ", " ++ cres ++ " : " ++ ty ++ ", " ++ cty)
             ∷ "  }"
             ∷ ("  bufferization.materialize_in_destination %out#0 in restrict writable %hist : ("
                  ++ ty ++ ", " ++ mr ++ ") -> ()")
             ∷ ("  bufferization.materialize_in_destination %out#1 in restrict writable %cutflow : ("
                  ++ cty ++ ", " ++ cmr ++ ") -> ()")
             ∷ "  return"
             ∷ "}"
             ∷ [] )

-- `@name(%hist, %cutflow)`: copies nominal into every slot the kernels leave
-- empty (`Plan.nominalCopies` and `Plan.cutCopies`). Call it after filling and
-- merging, before reading either. It overwrites, so calling it twice, or
-- merging finalised results and calling it again, is harmless.
emitFinalize : ∀ {Γ} → String → Analysis Γ → String
emitFinalize name a =
  let p = planOf a
  in unlines
       ( ("func.func @" ++ name ++ "(%hist: " ++ histMemref p
            ++ ", %cutflow: " ++ cutMemref p (nCuts a)
            ++ ") attributes {llvm.emit_c_interface} {")
       ∷ "  %zero = arith.constant 0 : index"
       ∷ "  %one = arith.constant 1 : index"
       ∷ "  %three = arith.constant 3 : index"
       ∷ "  %four = arith.constant 4 : index"
       ∷ ("  %bins = arith.constant " ++ show (nBinSlots p) ++ " : index")
       ∷ ("  %cuts = arith.constant " ++ show (nCuts a) ++ " : index")
       ∷ concat (mapˡ constants (upTo (length (nominalCopies a))))
       ++ˡ concat (mapˡ cutConstant (upTo (length (cutCopies a))))
       ++ˡ "  scf.for %b = %zero to %bins step %one {"
         ∷ "    scf.for %m = %zero to %three step %one {"
         ∷ concat (mapˡ (copy p) (upTo (length (nominalCopies a))))
       ++ˡ "    }"
         ∷ "  }"
         ∷ "  scf.for %k = %zero to %cuts step %one {"
         ∷ "    scf.for %n = %zero to %four step %one {"
         ∷ concat (mapˡ (cutCopy p) (upTo (length (cutCopies a))))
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

    slot : ℕ → List ℕ → ℕ
    slot _       []       = 0
    slot zero    (v ∷ _)  = v
    slot (suc n) (_ ∷ vs) = slot n vs

    constants : ℕ → List String
    constants k =
      let (v , h) = at k (nominalCopies a)
      in ("  %v" ++ show k ++ " = arith.constant " ++ show v ++ " : index")
       ∷ ("  %h" ++ show k ++ " = arith.constant " ++ show h ++ " : index")
       ∷ []

    cutConstant : ℕ → List String
    cutConstant k =
      ("  %cv" ++ show k ++ " = arith.constant " ++ show (slot k (cutCopies a)) ++ " : index")
        ∷ []

    copy : Plan → ℕ → List String
    copy p k =
      let x = "%x" ++ show k
          h = "%h" ++ show k
      in ("      " ++ x ++ " = memref.load %hist[%zero, " ++ h ++ ", %b, %m] : " ++ histMemref p)
       ∷ ("      memref.store " ++ x ++ ", %hist[%v" ++ show k ++ ", " ++ h ++ ", %b, %m] : " ++ histMemref p)
       ∷ []

    cutCopy : Plan → ℕ → List String
    cutCopy p k =
      let x = "%y" ++ show k
          m = cutMemref p (nCuts a)
      in ("      " ++ x ++ " = memref.load %cutflow[%zero, %k, %n] : " ++ m)
       ∷ ("      memref.store " ++ x ++ ", %cutflow[%cv" ++ show k ++ ", %k, %n] : " ++ m)
       ∷ []

-- C arrays `<name>_cut_paths` and `<name>_cut_conds` naming the cutflow rows,
-- in order, each ended by a null pointer.
emitCutNames : ∀ {Γ} → String → Analysis Γ → String
emitCutNames name a =
     array "paths" (mapˡ proj₁ (cutSites "" a))
  ++ array "conds" (mapˡ proj₂ (cutSites "" a))
  where
    escape : Char → List Char
    escape '"'  = '\\' ∷ '"' ∷ []
    escape '\\' = '\\' ∷ '\\' ∷ []
    escape c    = c ∷ []

    quoted : String → String
    quoted s = "\"" ++ fromList (concatMap escape (toList s)) ++ "\", "

    array : String → List String → String
    array what xs =
      "static const char *const " ++ name ++ "_cut_" ++ what ++ "[] = {"
        ++ foldr (λ x rest → quoted x ++ rest) "0};\n" xs

emitAnalysisKernelMLIR : ∀ {Γ} → String → Analysis Γ → String
emitAnalysisKernelMLIR = emitKernel one

emitBatchKernelMLIR : ∀ {Γ} → (B : ℕ) → String → Analysis Γ → String
emitBatchKernelMLIR B = emitKernel (batch B)

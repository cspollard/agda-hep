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
open import Data.Char.Base using (Char)
open import Data.List.Base using (List; []; _∷_; concat; concatMap; foldr; length; upTo) renaming (map to mapˡ; _++_ to _++ˡ_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Nat.Show using (show)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (_≤ᵇ_)
open import Data.String.Base using (String; _++_; unlines; fromList; toList)
open import Function.Base using (case_of_)

open import Syntax.Ty using (Obj; ‵_; _,_) renaming (_×_ to _×ₒ_)
open import Codegen.Emit using (Names; module Emit)

open import HEP.DSL.Types
open import HEP.DSL.Analysis using (Expr; Analysis)
open import HEP.DSL.Algebra using (ExprAlg; foldExpr; AnalysisAlg; foldAnalysis)
open import HEP.DSL.Variations using (Universe; universes)
open import HEP.DSL.Dependence using (reaches; selects)
open import HEP.Backend.Cutflow using (cutSites)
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
-- Cutflow: a second fold, listing the cuts in `cutSites` order
------------------------------------------------------------------------

record CutSite (w : Width) : Set where
  constructor mkSite
  field
    siteReached : IDX ⇒ MaskObj w
    siteCond    : IDX ⇒ MaskObj w
    siteWeight  : IDX ⇒ NumObj w

open CutSite

CutObj : Plan → ℕ → Obj
CutObj p n = CutTensor (nVarSlots p) n

CutFn : Plan → ℕ → Set
CutFn p n = (IDX ×ₒ CutObj p n) ⇒ CutObj p n

sitesAlg : ∀ {Γ} (w : Width) → AnalysisAlg Γ (KernelCtx w → List (CutSite w))
sitesAlg w = record
  { onEmpty  = λ _ → []
  ; onPar    = λ a b ctx → a ctx ++ˡ b ctx
  ; onChan   = λ _ body ctx → body ctx
  ; onWhen   = λ cond body ctx →
                 let c = lower ctx cond
                 in mkSite (kMask ctx) c (kWeight ctx)
                      ∷ body (record ctx { kMask = and (kMask ctx) c })
  ; onBranch = λ cond t f ctx →
                 let c = lower ctx cond
                 in mkSite (kMask ctx) c (kWeight ctx)
                      ∷ (t (record ctx { kMask = and (kMask ctx) c })
                         ++ˡ f (record ctx
                                  { kMask = and (kMask ctx) (gen (notI w) ∘ c) }))
  ; onSF     = λ _ wExpr body ctx →
                 body (record ctx
                   { kWeight = gen (mulF w) ∘ ⟨ kWeight ctx , lowerExpr w (kUniverse ctx) wExpr ⟩ })
  ; onHist1D = λ _ _ _ _ → []
  }
  where
    lower : KernelCtx w → Expr _ bool → IDX ⇒ MaskObj w
    lower ctx = lowerExpr w (kUniverse ctx)

    and : IDX ⇒ MaskObj w → IDX ⇒ MaskObj w → IDX ⇒ MaskObj w
    and a b = gen (andI w) ∘ ⟨ a , b ⟩

private
  -- Accumulate the sites of one universe into rows `k`, `k + 1`, … of slot `v`.
  cutRows : (w : Width) (p : Plan) (n v k : ℕ) → List (CutSite w) → CutFn p n
  cutRows w p n v k []       = π₂
  cutRows w p n v k (s ∷ ss) =
    cutRows w p n v (suc k) ss
      ∘ ⟨ π₁ , gen (cutAccum w (nVarSlots p) n)
                 ∘ ⟨ π₂ , ⟨ idxC v , ⟨ idxC k , ⟨ siteReached s ∘ π₁
                     , ⟨ siteCond s ∘ π₁ , siteWeight s ∘ π₁ ⟩ ⟩ ⟩ ⟩ ⟩ ⟩

------------------------------------------------------------------------
-- The kernel function
------------------------------------------------------------------------

-- Rows of the cutflow tensor.
nCuts : ∀ {Γ} → Analysis Γ → ℕ
nCuts a = length (cutSites "" a)

private
  histMemref : Plan → String
  histMemref p =
    "memref<" ++ show (nVarSlots p) ++ "x" ++ show (nHistSlots p) ++ "x"
      ++ show (nBinSlots p) ++ "x3xf64>"

  cutMemref : Plan → ℕ → String
  cutMemref p n = "memref<" ++ show (nVarSlots p) ++ "x" ++ show n ++ "x4xf64>"

  -- The per-event (or per-chunk) histogram update for analysis `a`.
  updateOf : ∀ {Γ} (w : Width) (a : Analysis Γ)
           → (IDX ×ₒ (HistObj (planOf a) ×ₒ CutObj (planOf a) (nCuts a)))
             ⇒ (HistObj (planOf a) ×ₒ CutObj (planOf a) (nCuts a))
  updateOf w a =
    ⟨ go (universes (planVars p)) ∘ ⟨ π₁ , π₁ ∘ π₂ ⟩
    , cuts (universes (planVars p)) ∘ ⟨ π₁ , π₂ ∘ π₂ ⟩ ⟩
    where
      p = planOf a

      -- Slots a variation does not reach are copied from nominal afterwards
      -- (`emitFinalize`).
      needed : Universe → String → Bool
      needed nothing  _ = true
      needed (just v) h = reaches a v h

      root : Universe → KernelCtx w
      root u = mkKCtx "" u (gen (constB w true) ∘ !) (gen (loadWeight w))

      inUniverse : Universe → KernelFn p
      inUniverse u = foldAnalysis (lowerAnalysisAlg w p needed) a (root u)

      -- A variation no cut or weight depends on has the nominal cutflow.
      cutsNeeded : Universe → Bool
      cutsNeeded nothing  = true
      cutsNeeded (just v) = selects v a

      cutsIn : Universe → CutFn p (nCuts a)
      cutsIn u =
        if cutsNeeded u
        then cutRows w p (nCuts a) (findVarIdx u (planVars p)) 0
               (foldAnalysis (sitesAlg w) a (root u))
        else π₂

      cuts : List Universe → CutFn p (nCuts a)
      cuts []       = π₂
      cuts (u ∷ us) = cuts us ∘ ⟨ π₁ , cutsIn u ⟩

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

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

open import Data.Bool.Base using (Bool; true; not; if_then_else_)
open import Data.Char.Base using (Char)
open import Data.List.Base using (List; []; _∷_; concat; concatMap; foldr; length; upTo) renaming (map to mapˡ; _++_ to _++ˡ_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Nat.Show using (show)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.String.Base using (String; _++_; unlines; fromList; toList)
open import Function.Base using (case_of_)

open import Syntax.Ty using (Obj; ‵_; _,_; ⟨⟩) renaming (_×_ to _×ₒ_)
open import Codegen.Emit using (Names; module Emit)

open import HEP.DSL.Types
open import HEP.DSL.Analysis using (Expr; Exprs; Analysis)
open import HEP.DSL.Rename using (Ren; []; _∷_; idʳ; ren; rename; innerʳ)
open import HEP.DSL.Arrow using (wk)
open import HEP.Core.Rename using (renameᵖ)
open import HEP.DSL.Variations using (Universe; universes)
open import HEP.DSL.Dependence using (reaches; selects)
open import HEP.Backend.Cutflow using (cutSites)
open import HEP.Backend.Eval using (active)
open import HEP.Backend.FillsOnce using (fillsOnce; fillsOnceAt)
open import HEP.Backend.Plan
open import HEP.Core.Program using (Summary; moments; counts; Site; Program)
open import HEP.Core.Elaborate using (elaborate)
open import HEP.Core.Resolve using (resolve; resolves)
open import HEP.MLIR.Sig
open import HEP.MLIR.Body using (loadCol; select; printHEP)
open import HEP.MLIR.Update
open import Syntax.Free ΣHEP using (_⇒_; id; _∘_; gen; !; π₁; π₂; ⟨_,_⟩)
open import Codegen.Block ΣHEP using (ext; ε)
open import Codegen.Functor ΣHEP using (emit)
open import Codegen.CSE ΣHEP eqHEP using (cseC)

open Emit printHEP using (func; render; printBlockWith)

------------------------------------------------------------------------
-- Expressions: functions of the event (or chunk) index
------------------------------------------------------------------------

-- A column of a schema with bound values ahead of the input columns: one of the
-- values, or a column of the input.
splitRef : ∀ {X : Set} ws {Γ τ} → Ref (vars ws ++ˡ Γ) (val τ)
         → (bound : Ref (vars ws) (val τ) → X) (input : Ref Γ (val τ) → X) → X
splitRef []       r         bound input = input r
splitRef (_ ∷ ws) here      bound input = bound here
splitRef (_ ∷ ws) (there r) bound input = splitRef ws r (λ b → bound (there b)) input

-- One component of a tuple of values of width `w`.
projAt : ∀ {w ws τ} → Ref (vars ws) (val τ) → TupObjAt w ws ⇒ ValObj w τ
projAt {ws = []}    ()
projAt {ws = _ ∷ _} here      = π₁
projAt {ws = _ ∷ _} (there r) = projAt r ∘ π₂

-- An expression over the input columns of `Γ` and the values `ws`, both read
-- from `I`. The universe is known at lowering time, so `varied` picks a side
-- here and costs nothing at run time.
lowerScalar : ∀ {Γ I τ} (w : Width) (ws : Fields)
            → I ⇒ IDX → I ⇒ TupObjAt w ws
            → Universe → Expr (vars ws ++ˡ Γ) τ → I ⇒ ValObj w τ
lowerScalar {Γ} w ws index bound u = go
  where
    open Expr
    go : ∀ {τ} → Expr (vars ws ++ˡ Γ) τ → _ ⇒ ValObj w τ
    go (col {τ} r)     =
      splitRef ws r (λ b → projAt b ∘ bound) (λ x → loadCol w τ (refName x) ∘ index)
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
      gen (foldOver w (refName c) fs Γ ws (resolves u items) (resolves u start)
             (resolves u step) (resolve u result))
        ∘ ⟨ index , bound ⟩

-- An expression over the input columns alone.
lowerExpr : ∀ {Γ τ} (w : Width) → Universe → Expr Γ τ → IDX ⇒ ValObj w τ
lowerExpr w = lowerScalar w [] id !

-- A scalar expression as a function of the event index.
emitExprMLIR : ∀ {Γ} → String → Expr Γ num → String
emitExprMLIR name e = render (func name IDX F64 (lowerExpr one nothing e) ∷ [])

------------------------------------------------------------------------
-- Programs: masked, branchless updates of the output tensors
------------------------------------------------------------------------

-- How the columns of `Γ` are read in a kernel on the input schema `Γ₀`: each
-- is a column of the input or one of the values `ws` computed on the way here.
record RootSc (w : Width) (Γ₀ Γ : Schema) (I : Obj) : Set where
  field
    ws    : Fields
    ρ     : Ren (vars ws ++ˡ Γ₀) Γ
    index : I ⇒ IDX
    bound : I ⇒ TupObjAt w ws

open RootSc

-- Bound values go ahead of those already there.
joinʳ : ∀ vs {ws Γ₀ Γ} → Ren (vars ws ++ˡ Γ₀) Γ
      → Ren (vars (vs ++ˡ ws) ++ˡ Γ₀) (vars vs ++ˡ Γ)
joinʳ []       ρ = ρ
joinʳ (_ ∷ vs) ρ = here ∷ wk (joinʳ vs ρ)

appendT : ∀ {I} w vs {ws} → I ⇒ TupObjAt w vs → I ⇒ TupObjAt w ws
        → I ⇒ TupObjAt w (vs ++ˡ ws)
appendT w []       a b = b
appendT w (_ ∷ vs) a b = ⟨ π₁ ∘ a , appendT w vs (π₂ ∘ a) b ⟩

extendRoot : ∀ {w Γ₀ Γ I} vs → RootSc w Γ₀ Γ I
           → RootSc w Γ₀ (vars vs ++ˡ Γ) (I ×ₒ TupObjAt w vs)
extendRoot {w} vs σ = record
  { ws    = vs ++ˡ ws σ
  ; ρ     = joinʳ vs (ρ σ)
  ; index = index σ ∘ π₁
  ; bound = appendT w vs π₂ (bound σ ∘ π₁)
  }

-- The input columns themselves.
rootSc : ∀ {w Γ₀} → RootSc w Γ₀ Γ₀ IDX
rootSc = record { ws = [] ; ρ = idʳ ; index = id ; bound = ! }

lowerIn-root : ∀ {Γ₀ Γ I} w → RootSc w Γ₀ Γ I → Universe
             → ∀ {τ} → Expr Γ τ → I ⇒ ValObj w τ
lowerIn-root w σ u e = lowerScalar w (ws σ) (index σ) (bound σ) u (rename (ρ σ) e)

-- `each` becomes one `eachObj`, which carries its body, renamed to the input
-- columns and the values bound so far. The body reads those values too.
loopRoot : ∀ {Γ₀ Γ I fs vs} (w : Width) (p : Plan) (n : ℕ) (s : Scratch)
         → ((s : Summary) → Site s → Universe → Bool)
         → RootSc w Γ₀ Γ I → Ref Γ (objs fs) → Exprs Γ vs
         → Program (inner fs (vars vs ++ˡ Γ))
         → KernelCtx w I → KernelFn p n s I
loopRoot {Γ₀} {fs = fs} {vs} w p n s needed σ c es body ctx =
  gen (eachObj w p n s needed u (refName (ren (ρ σ) c)) fs Γ₀ (vs ++ˡ ws σ)
         (renameᵖ (innerʳ fs (joinʳ vs (ρ σ))) body))
    ∘ ⟨ π₂ , ⟨ ⟨ index σ ∘ π₁ ∘ π₁ , π₂ ∘ π₁ ⟩
              , ⟨ KernelCtx.kMask ctx ∘ π₁ ∘ π₁
                , ⟨ KernelCtx.kWeight ctx ∘ π₁ ∘ π₁
                  , appendT w vs (lowerAll (lowerIn-root w σ) u es) (bound σ) ∘ π₁ ∘ π₁ ⟩ ⟩ ⟩ ⟩
  where u = KernelCtx.kUniverse ctx

rootScope : (Γ₀ : Schema) (w : Width) (p : Plan) (n : ℕ) (s : Scratch)
          → ((s : Summary) → Site s → Universe → Bool) → Scope w p n s
rootScope Γ₀ w p n s needed = record
  { Cols   = RootSc w Γ₀
  ; lower  = lowerIn-root w
  ; loop   = loopRoot w p n s needed
  ; extend = extendRoot
  }

-- A program as a term on the event (or chunk) index.
lowerProgram : ∀ {Γ} (w : Width) (p : Plan) (n : ℕ) (s : Scratch)
             → ((s : Summary) → Site s → Universe → Bool)
             → Program Γ → KernelCtx w IDX → KernelFn p n s IDX
lowerProgram {Γ} w p n s needed = lowerIn needed (rootScope Γ w p n s needed) rootSc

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

-- The scratch of a kernel: totals per event for the histograms one event may
-- fill twice (`HEP.Backend.FillsOnce.refilled`), and nothing if there are none.
scratchOf : ∀ {Γ} → Width → Analysis Γ → Scratch
scratchOf w a =
  if fillsOnce a then none else perEvent (lanes w) (λ h → not (fillsOnceAt h a))

rootCtx : (w : Width) → Universe → KernelCtx w IDX
rootCtx w u = mkKCtx u (gen (constB w true) ∘ !) (gen (loadWeight w))

-- One update per universe, threading the outputs through them. CSE shares the
-- column loads, cuts and weights that do not vary.
lowerUniverses : ∀ {Γ} (w : Width) (p : Plan) (n : ℕ) (s : Scratch)
               → ((s : Summary) → Site s → Universe → Bool)
               → Program Γ → List Universe → KernelFn p n s IDX
lowerUniverses w p n s needed prog []       = π₂
lowerUniverses w p n s needed prog (u ∷ us) =
  lowerUniverses w p n s needed prog us
    ∘ ⟨ π₁ , lowerProgram w p n s needed prog (rootCtx w u) ⟩

-- The per-event (or per-chunk) update of both outputs for analysis `a`.
updateOf : ∀ {Γ} (w : Width) (a : Analysis Γ)
         → KernelFn (planOf a) (nCuts a) (scratchOf w a) IDX
updateOf w a =
  lowerUniverses w (planOf a) (nCuts a) (scratchOf w a) (neededBy a) (elaborate a)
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

  -- The same arguments, by name only.
  fieldNames : String → Fields → String
  fieldNames c []             = ""
  fieldNames c ((n , _) ∷ fs) = "%obj_" ++ c ++ "." ++ n ++ ", " ++ fieldNames c fs

  columnNames : Schema → String
  columnNames []              = ""
  columnNames ((n ∶ _) ∷ Γ)   = "%col_" ++ n ++ ", " ++ columnNames Γ
  columnNames ((c ∶* fs) ∷ Γ) = "%off_" ++ c ++ ", " ++ fieldNames c fs ++ columnNames Γ

  columnTypes : Schema → String
  columnTypes []              = ""
  columnTypes ((_ ∶ τ) ∷ Γ)   = memrefTy τ ++ ", " ++ columnTypes Γ
  columnTypes ((_ ∶* fs) ∷ Γ) = "memref<?xi64>, " ++ fieldTypes fs ++ columnTypes Γ
    where
      fieldTypes : Fields → String
      fieldTypes []             = ""
      fieldTypes ((_ , τ) ∷ gs) = memrefTy τ ++ ", " ++ fieldTypes gs

  -- The text of the scratch, empty if there is none: the extra parameters of
  -- the body, their names and types where it is called, and the lines around
  -- the body and the loop.
  module ScratchText (p : Plan) where
    totalRef stampRef : ℕ → String
    totalRef L =
      "memref<" ++ scratchShapeStr "f64" L (nVarSlots p) (nHistSlots p) (nBinSlots p) ++ ">"
    stampRef L =
      "memref<" ++ scratchShapeStr "index" L (nVarSlots p) (nHistSlots p) (nBinSlots p) ++ ">"

    totalTy stampTy : ℕ → String
    totalTy L = totalStr L (nVarSlots p) (nHistSlots p) (nBinSlots p)
    stampTy L = stampStr L (nVarSlots p) (nHistSlots p) (nBinSlots p)

    params args types : Scratch → String
    params none           = ""
    params (perEvent L _) =
      ", %total: " ++ totalRef L ++ ", %stamp: " ++ stampRef L ++ ", %tick: index"
    args none           = ""
    args (perEvent _ _) = ", %total, %stamp, %tick"
    types none           = ""
    types (perEvent L _) = ", " ++ totalRef L ++ ", " ++ stampRef L ++ ", index"

    inputs : ∀ s → Names (ScratchObj p s)
    inputs none           = ⟨⟩
    inputs (perEvent _ _) = ‵ "%tot" , ‵ "%st"

    enter : Scratch → List String
    enter none           = []
    enter (perEvent L _) =
        "  %lane = arith.constant 0 : index"
      ∷ ("  %tot = bufferization.to_tensor %total restrict writable : "
           ++ totalRef L ++ " to " ++ totalTy L)
      ∷ ("  %st = bufferization.to_tensor %stamp restrict writable : "
           ++ stampRef L ++ " to " ++ stampTy L)
      ∷ []

    leave : ∀ s → Names (ScratchObj p s) → List String
    leave none           _               = []
    leave (perEvent L _) (‵ tot , ‵ st) =
        ("  bufferization.materialize_in_destination " ++ tot
           ++ " in restrict writable %total : (" ++ totalTy L ++ ", " ++ totalRef L ++ ") -> ()")
      ∷ ("  bufferization.materialize_in_destination " ++ st
           ++ " in restrict writable %stamp : (" ++ stampTy L ++ ", " ++ stampRef L ++ ") -> ()")
      ∷ []

    allocate : Scratch → List String
    allocate none           = []
    allocate (perEvent L _) =
        ("  %total = memref.alloc() : " ++ totalRef L)
      ∷ ("  %stamp = memref.alloc() : " ++ stampRef L)
      ∷ "  %none = arith.constant 0.0 : f64"
      ∷ "  %zero = arith.constant 0 : index"
      ∷ ("  %lanes = arith.constant " ++ show L ++ " : index")
      ∷ ("  %vars = arith.constant " ++ show (nVarSlots p) ++ " : index")
      ∷ ("  %hists = arith.constant " ++ show (nHistSlots p) ++ " : index")
      ∷ ("  %bins = arith.constant " ++ show (nBinSlots p) ++ " : index")
      ∷ "  scf.for %l = %zero to %lanes step %step {"
      ∷ "    scf.for %v = %zero to %vars step %step {"
      ∷ "      scf.for %h = %zero to %hists step %step {"
      ∷ "        scf.for %b = %zero to %bins step %step {"
      ∷ ("          memref.store %none, %total[%l, %v, %h, %b] : " ++ totalRef L)
      ∷ ("          memref.store %zero, %stamp[%l, %v, %h, %b] : " ++ stampRef L)
      ∷ "        }"
      ∷ "      }"
      ∷ "    }"
      ∷ "  }"
      ∷ []

    -- The loop over events, counting its iterations from 1 if they are stamped.
    loopHead : Scratch → String
    loopHead none           = "  scf.for %i = %begin to %end step %step {"
    loopHead (perEvent _ _) =
      "  %ticks = scf.for %i = %begin to %end step %step iter_args(%tick = %step) -> (index) {"

    loopTail : Scratch → List String
    loopTail none           = []
    loopTail (perEvent _ _) =
        "    %next = arith.addi %tick, %step : index"
      ∷ "    scf.yield %next : index"
      ∷ []

    release : Scratch → List String
    release none           = []
    release (perEvent L _) =
        ("  memref.dealloc %total : " ++ totalRef L)
      ∷ ("  memref.dealloc %stamp : " ++ stampRef L)
      ∷ []

-- `@name(columns…, %weight, %begin, %end, %hist, %cutflow)`: a single fused
-- `scf.for` over indices `[begin, end)` that ADDS its fills into `%hist` and its
-- counts into `%cutflow` (so results from different calls merge, and the caller
-- zeroes both first; the two must not overlap). An index is an event for
-- `w = one` and a chunk of `B` events for `w = batch B`.
--
-- The update is a private function, `@name_body`, that the loop calls and that
-- writes the buffers in place. With the tensors carried by the loop instead,
-- the inner loops of `each` make MLIR's one-shot bufferization take time
-- exponential in their number.
--
-- If an event may fill some histogram twice (`scratchOf`), `@name` also
-- allocates a scratch and frees it at the end, so each call has its own and the
-- caller need not know. The scratch starts at zero and the iterations are
-- stamped from 1, so no total is taken for a current one by mistake.
-- Column names must be valid MLIR identifiers.
emitKernel : ∀ {Γ} → Width → String → Analysis Γ → String
emitKernel {Γ} w name a =
  let p   = planOf a
      s   = scratchOf w a
      ty  = histShapeStr (nVarSlots p) (nHistSlots p) (nBinSlots p)
      mr  = histMemref p
      cty = cutShapeStr (nVarSlots p) (nCuts a)
      cmr = cutMemref p (nCuts a)
      input : Names ((IDX ×ₒ Here) ×ₒ StateObj p (nCuts a) s)
      input = (‵ "%i" , (‵ "%tick" , ‵ "%lane")) , ((‵ "%h" , ‵ "%cf") , ScratchText.inputs p s)
  in case printBlockWith "%v" (cseC (emit (updateOf w a))) (ext ε input) 0 of λ where
       (body , ((‵ hres , ‵ cres) , scr)) → let open ScratchText p in unlines
         ( ("func.func private @" ++ name ++ "_body(" ++ columnArgs Γ
              ++ "%weight: memref<?xf64>, %i: index, %hist: " ++ mr
              ++ ", %cutflow: " ++ cmr ++ params s ++ ") {")
         ∷ ("  %h = bufferization.to_tensor %hist restrict writable : " ++ mr ++ " to " ++ ty)
         ∷ ("  %cf = bufferization.to_tensor %cutflow restrict writable : " ++ cmr ++ " to " ++ cty)
         ∷ enter s
           ++ˡ mapˡ (λ l → "  " ++ l) body
           ++ˡ ("  bufferization.materialize_in_destination " ++ hres
                  ++ " in restrict writable %hist : (" ++ ty ++ ", " ++ mr ++ ") -> ()")
             ∷ ("  bufferization.materialize_in_destination " ++ cres
                  ++ " in restrict writable %cutflow : (" ++ cty ++ ", " ++ cmr ++ ") -> ()")
             ∷ leave s scr
           ++ˡ "  return"
             ∷ "}"
             ∷ ("func.func @" ++ name ++ "(" ++ columnArgs Γ
                  ++ "%weight: memref<?xf64>, %begin: index, %end: index, %hist: " ++ mr
                  ++ ", %cutflow: " ++ cmr ++ ") attributes {llvm.emit_c_interface} {")
             ∷ "  %step = arith.constant 1 : index"
             ∷ allocate s
           ++ˡ loopHead s
             ∷ ("    func.call @" ++ name ++ "_body(" ++ columnNames Γ
                  ++ "%weight, %i, %hist, %cutflow" ++ args s ++ ") : (" ++ columnTypes Γ
                  ++ "memref<?xf64>, index, " ++ mr ++ ", " ++ cmr ++ types s ++ ") -> ()")
             ∷ loopTail s
           ++ˡ "  }"
             ∷ release s
           ++ˡ "  return"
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

{-# OPTIONS --without-K --safe #-}

-- MLIR for the update of `HEP.MLIR.Trial.Lower` (on trial: `docs/roadmap.md`),
-- as `HEP.MLIR.LowerAnalysis.emitKernel` prints today's.
module HEP.MLIR.Trial.Emit where

open import Data.Char.Base using (Char)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _⊔_)
open import Data.List.Base using (List; []; _∷_; map; concatMap; foldr; length; upTo) renaming (_++_ to _++ˡ_)
open import Data.Nat.Show using (show)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.String.Base using (String; _++_; intersperse; unlines; toList; fromList)

open import Syntax.Ty using (‵_; _,_)
open import Codegen.Emit using (module Emit)

open import HEP.DSL.Types using (BTy; num; bool; Fields; Schema; _∶_; _∶*_atMost_)
open import HEP.DSL.Analysis using (Analysis)
open import HEP.DSL.Sites using (cutSites)
open import HEP.Backend.Plan
  using (Plan; planOf; nVarSlots; nHistSlots; nBinSlots; nominalCopies; cutCopies)
open import HEP.Backend.Accumulation
open import HEP.MLIR.Trial.Sig using (Op; eqOp; printOp)
open import HEP.MLIR.Trial.Lower
open import Codegen.Block Op using (ext; ε)
open import Codegen.Functor Op using (emit)
open import Codegen.CSE Op eqOp using (cseC)

private
  -- Loops and conditionals nest this deep at most: a loop of `each` in another,
  -- a fold, and the conditionals of one site.
  depth : ℕ
  depth = 32

  open Emit (printOp depth) using (printBlockWith)

  commas : List String → String
  commas = intersperse ", "

  memrefTy : BTy → String
  memrefTy num  = "memref<?xf64>"
  memrefTy bool = "memref<?xi8>"

  fieldArgs : String → Fields → String
  fieldArgs _ []              = ""
  fieldArgs c ((n , τ) ∷ fs)  =
    "%obj_" ++ c ++ "." ++ n ++ ": " ++ memrefTy τ ++ ", " ++ fieldArgs c fs

  fieldNames : String → Fields → String
  fieldNames _ []             = ""
  fieldNames c ((n , _) ∷ fs) = "%obj_" ++ c ++ "." ++ n ++ ", " ++ fieldNames c fs

  fieldTypes : Fields → String
  fieldTypes []             = ""
  fieldTypes ((_ , τ) ∷ gs) = memrefTy τ ++ ", " ++ fieldTypes gs

columnArgs : Schema → String
columnArgs []              = ""
columnArgs ((n ∶ τ) ∷ Γ)   = "%col_" ++ n ++ ": " ++ memrefTy τ ++ ", " ++ columnArgs Γ
columnArgs ((c ∶* fs atMost _) ∷ Γ) =
  "%off_" ++ c ++ ": memref<?xi64>, " ++ fieldArgs c fs ++ columnArgs Γ

columnNames : Schema → String
columnNames []              = ""
columnNames ((n ∶ _) ∷ Γ)   = "%col_" ++ n ++ ", " ++ columnNames Γ
columnNames ((c ∶* fs atMost _) ∷ Γ) = "%off_" ++ c ++ ", " ++ fieldNames c fs ++ columnNames Γ

columnTypes : Schema → String
columnTypes []              = ""
columnTypes ((_ ∶ τ) ∷ Γ)   = memrefTy τ ++ ", " ++ columnTypes Γ
columnTypes ((_ ∶* fs atMost _) ∷ Γ) = "memref<?xi64>, " ++ fieldTypes fs ++ columnTypes Γ

nCuts : ∀ {Γ} → Analysis Γ → ℕ
nCuts a = 1 ⊔ length (cutSites "" a)

-- `@name(columns…, %weight, %begin, %end, %out, %inputs)` adds the events from
-- `%begin` up to `%end` into the cells `%out`, laid out as `Layout` says, with
-- the first objects of each collection of an event, up to its maximum.
-- `%inputs` are those of the written outputs, one after the other. The pair
-- buffers are allocated once in a call and need no clearing between events.
emitTrial : ∀ {Γ} → String → Analysis Γ → String
emitTrial {Γ} name a = text (printBlockWith "%v" (cseC (emit (update)))
    (ext ε (‵ "%i" , (‵ "%out_t" , (‵ "%pcells_t" , ‵ "%pweights_t")))) 0)
  where
    open Kernel a

    Buffer : Set
    Buffer = String × ℕ × String

    own all : List Buffer
    own = ("pcells" , Sizes.pairs sizes , "index")
        ∷ ("pweights" , Sizes.pairs sizes , "f64") ∷ []
    all = ("out" , Sizes.outs sizes , "f64") ∷ own

    memref tensorᵗ : Buffer → String
    memref (_ , n , t)  = "memref<" ++ show n ++ "x" ++ t ++ ">"
    tensorᵗ (_ , n , t) = "tensor<" ++ show n ++ "x" ++ t ++ ">"

    enter : Buffer → String
    enter m@(b , _) =
      "  %" ++ b ++ "_t = bufferization.to_tensor %" ++ b ++ " restrict writable : "
        ++ memref m ++ " to " ++ tensorᵗ m

    leave : Buffer × String → String
    leave (m@(b , _) , t) =
      "  bufferization.materialize_in_destination " ++ t ++ " in restrict writable %" ++ b
        ++ " : (" ++ tensorᵗ m ++ ", " ++ memref m ++ ") -> ()"

    allocate : Buffer → List String
    allocate m@(b , n , t) =
        ("  %" ++ b ++ " = memref.alloc() : " ++ memref m)
      ∷ ("  %" ++ b ++ "_n = arith.constant " ++ show n ++ " : index")
      ∷ ("  %" ++ b ++ "_z = arith.constant " ++ nought t ++ " : " ++ t)
      ∷ ("  scf.for %j = %zero to %" ++ b ++ "_n step %one {")
      ∷ ("    memref.store %" ++ b ++ "_z, %" ++ b ++ "[%j] : " ++ memref m)
      ∷ "  }" ∷ []
      where
        nought : String → String
        nought "f64" = "0.0"
        nought _     = "0"

    text : _ → String
    text (body , (‵ o , (‵ pc , ‵ pw))) = unlines
      ( ("func.func private @" ++ name ++ "_body(" ++ columnArgs Γ
          ++ "%weight: memref<?xf64>, %inputs: memref<?xf64>, %i: index, "
          ++ commas (map (λ m → "%" ++ proj₁ m ++ ": " ++ memref m) all) ++ ") {")
      ∷ map enter all
      ++ˡ map ("  " ++_) body
      ++ˡ map leave (zipped all (o ∷ pc ∷ pw ∷ []))
      ++ˡ "  return" ∷ "}"
      ∷ ("func.func @" ++ name ++ "(" ++ columnArgs Γ
          ++ "%weight: memref<?xf64>, %begin: index, %end: index, %out: "
          ++ memref ("out" , Sizes.outs sizes , "f64")
          ++ ", %inputs: memref<?xf64>) attributes {llvm.emit_c_interface} {")
      ∷ "  %zero = arith.constant 0 : index"
      ∷ "  %one = arith.constant 1 : index"
      ∷ concatMap allocate own
      ++ˡ "  scf.for %i = %begin to %end step %one {"
      ∷ ("    func.call @" ++ name ++ "_body(" ++ columnNames Γ ++ "%weight, %inputs, %i, "
          ++ commas (map (λ m → "%" ++ proj₁ m) all) ++ ") : (" ++ columnTypes Γ
          ++ "memref<?xf64>, memref<?xf64>, index, " ++ commas (map memref all) ++ ") -> ()")
      ∷ "  }"
      ∷ map (λ m → "  memref.dealloc %" ++ proj₁ m ++ " : " ++ memref m) own
      ++ˡ "  return" ∷ "}" ∷ [])
      where
        zipped : List Buffer → List String → List (Buffer × String)
        zipped (m ∷ ms) (x ∷ xs) = (m , x) ∷ zipped ms xs
        zipped _        _        = []

showWay : Way → String
showWay direct   = "direct"
showWay carried  = "carried"
showWay paired   = "paired"

-- Each output and how it is accumulated.
ways : ∀ {Γ} → Analysis Γ → List (String × Way)
ways a = map (λ o → path o , Slot.how o) (Kernel.allSlots a)

-- `@name(%out)` copies each nominal histogram and cutflow slice into the
-- variation points that cannot change it (`nominalCopies` and `cutCopies`),
-- operating directly on the flat output buffer of `emitTrial`.
emitFinalize : ∀ {Γ} → String → Analysis Γ → String
emitFinalize name a = unlines
  ( ("func.func @" ++ name ++ "(%out: " ++ outMem ++ ") attributes {llvm.emit_c_interface} {")
  ∷ "  %zero = arith.constant 0 : index"
  ∷ "  %one = arith.constant 1 : index"
  ∷ ("  %hsize = arith.constant " ++ show hSize ++ " : index")
  ∷ ("  %csize = arith.constant " ++ show cSize ++ " : index")
  ∷ concatMap histConst (upTo (length hCopies))
  ++ˡ concatMap cutConst (upTo (length cCopies))
  ++ˡ "  scf.for %k = %zero to %hsize step %one {"
  ∷ concatMap histCopy (upTo (length hCopies))
  ++ˡ "  }"
  ∷ "  scf.for %k = %zero to %csize step %one {"
  ∷ concatMap cutCopy (upTo (length cCopies))
  ++ˡ "  }"
  ∷ "  return"
  ∷ "}" ∷ [] )
  where
    open Kernel a using (sizes)
    p = planOf a
    V = nVarSlots p
    H = nHistSlots p
    B = nBinSlots p
    C = length (cutSites "" a)
    hSize = B * 3
    hSpan = H * hSize
    cSize = C * 4
    hBase = V * hSpan
    outMem = "memref<" ++ show (Sizes.outs sizes) ++ "xf64>"
    hCopies = nominalCopies a
    cCopies = cutCopies a

    atPair : ℕ → List (ℕ × ℕ) → ℕ × ℕ
    atPair _       []       = 0 , 0
    atPair zero    (c ∷ _)  = c
    atPair (suc n) (_ ∷ cs) = atPair n cs

    atNat : ℕ → List ℕ → ℕ
    atNat _       []       = 0
    atNat zero    (v ∷ _)  = v
    atNat (suc n) (_ ∷ vs) = atNat n vs

    histConst : ℕ → List String
    histConst i =
      let (v , h) = atPair i hCopies
          src = h * hSize
          dst = src + v * hSpan
      in ("  %hs" ++ show i ++ " = arith.constant " ++ show src ++ " : index")
       ∷ ("  %hd" ++ show i ++ " = arith.constant " ++ show dst ++ " : index")
       ∷ []

    cutConst : ℕ → List String
    cutConst i =
      let v = atNat i cCopies
          src = hBase
          dst = hBase + v * cSize
      in ("  %cs" ++ show i ++ " = arith.constant " ++ show src ++ " : index")
       ∷ ("  %cd" ++ show i ++ " = arith.constant " ++ show dst ++ " : index")
       ∷ []

    histCopy : ℕ → List String
    histCopy i =
      let k = show i
      in ("    %hsi" ++ k ++ " = arith.addi %hs" ++ k ++ ", %k : index")
       ∷ ("    %hdi" ++ k ++ " = arith.addi %hd" ++ k ++ ", %k : index")
       ∷ ("    %hx"  ++ k ++ " = memref.load %out[%hsi" ++ k ++ "] : " ++ outMem)
       ∷ ("    memref.store %hx" ++ k ++ ", %out[%hdi" ++ k ++ "] : " ++ outMem)
       ∷ []

    cutCopy : ℕ → List String
    cutCopy i =
      let k = show i
      in ("    %csi" ++ k ++ " = arith.addi %cs" ++ k ++ ", %k : index")
       ∷ ("    %cdi" ++ k ++ " = arith.addi %cd" ++ k ++ ", %k : index")
       ∷ ("    %cx"  ++ k ++ " = memref.load %out[%csi" ++ k ++ "] : " ++ outMem)
       ∷ ("    memref.store %cx" ++ k ++ ", %out[%cdi" ++ k ++ "] : " ++ outMem)
       ∷ []

-- C arrays `<name>_cut_paths` and `<name>_cut_conds` naming the cutflow rows,
-- in order, each ended by a null pointer.
emitCutNames : ∀ {Γ} → String → Analysis Γ → String
emitCutNames name a =
     array "paths" (map proj₁ (cutSites "" a))
  ++ array "conds" (map proj₂ (cutSites "" a))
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

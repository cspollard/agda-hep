{-# OPTIONS --without-K --safe #-}

-- MLIR for the update of `HEP.MLIR.Trial.Lower` (on trial: `docs/roadmap.md`),
-- as `HEP.MLIR.LowerAnalysis.emitKernel` prints today's.
module HEP.MLIR.Trial.Emit where

open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (List; []; _∷_; map; concatMap) renaming (_++_ to _++ˡ_)
open import Data.Nat.Show using (show)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.String.Base using (String; _++_; intersperse; unlines)

open import Syntax.Ty using (‵_; _,_)
open import Codegen.Emit using (module Emit)

open import HEP.DSL.Analysis using (Analysis)
open import HEP.Backend.Accumulation
open import HEP.MLIR.LowerAnalysis using (columnArgs; columnNames; columnTypes)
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

-- `@name(columns…, %weight, %begin, %end, %out, %inputs)` adds the events from
-- `%begin` up to `%end` into the cells `%out`, laid out as `Layout` says, with
-- the first objects of each collection of an event, up to its maximum.
-- `%inputs` are those of the written outputs, one after the other. The scratch
-- is zero before each event, and allocated once in a call.
emitTrial : ∀ {Γ} → String → Analysis Γ → String
emitTrial {Γ} name a = text (printBlockWith "%v" (cseC (emit (update)))
    (ext ε (‵ "%i" , (((‵ "%out_t" , ‵ "%scratch_t") , ‵ "%slots_t") , (‵ "%pcells_t" , ‵ "%pweights_t")))) 0)
  where
    open Kernel a

    Buffer : Set
    Buffer = String × ℕ × String

    own all : List Buffer
    own = ("scratch" , Sizes.scratches sizes , "f64")
        ∷ ("slots" , slotCount , "index")
        ∷ ("pcells" , Sizes.pairs sizes , "index")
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
    text (body , (((‵ o , ‵ s) , ‵ l) , (‵ pc , ‵ pw))) = unlines
      ( ("func.func private @" ++ name ++ "_body(" ++ columnArgs Γ
          ++ "%weight: memref<?xf64>, %inputs: memref<?xf64>, %i: index, "
          ++ commas (map (λ m → "%" ++ proj₁ m ++ ": " ++ memref m) all) ++ ") {")
      ∷ map enter all
      ++ˡ map ("  " ++_) body
      ++ˡ map leave (zipped all (o ∷ s ∷ l ∷ pc ∷ pw ∷ []))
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
showWay scanned  = "scanned"
showWay slotted  = "slotted"
showWay paired   = "paired"

-- Each output and how it is accumulated.
ways : ∀ {Γ} → Analysis Γ → List (String × Way)
ways a = map (λ o → path o , Slot.how o) (Kernel.allSlots a)

{-# OPTIONS --without-K --safe #-}

-- Concrete HEP generator signature for `agda-mlir` (`deps/agda-mlir`).
--
-- Plugs directly into `agda-mlir`'s:
--   * `Syntax.Free ΣHEP`      (free cartesian category over HEP ops)
--   * `Codegen.Functor ΣHEP`  (strictly cartesian functor `emit : Free ΣHEP → Code ΣHEP`)
--   * `Codegen.Emit`          (real SSA-named MLIR text printer)
--
-- Covers both analysis primitives AND statistical likelihood primitives
-- (`negLogPois`, `negLogGauss`).
--
-- Analysis ops print as self-contained MLIR: columns are `memref` arguments of
-- the kernel function (named `%col_<name>` and `%weight`), binning is inline
-- arithmetic and accumulation is `tensor.extract` / `tensor.insert`.
-- The likelihood ops still call undeclared `@hep_neg_log_*` symbols.
module HEP.MLIR.Sig where

open import Data.Bool.Base using (Bool; true; false)
import Data.Bool.Properties as BoolP
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _∸_)
import Data.Nat.Properties as ℕP
import Data.String.Properties as StrP
open import Data.Nat.Show using (show)
open import Data.Product.Base using () renaming (_×_ to _×ᵖ_; _,_ to _,ᵖ_)
open import Data.Rational.Base using (_≤ᵇ_)
open import Data.List.Base using (List; []; _∷_) renaming (_++_ to _++ˡ_)
open import Data.String.Base using (String; _++_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Relation.Nullary.Decidable.Core using (yes; no)

open import Linear.Prod using (Prod; ι; _⊗_)
open import Syntax.Ty using (Scalar; i1; f64; index; Ty; scalar; tensor; Obj; 𝟙; ‵_; _×_; _,_)
open import Syntax.Sig using (Sig)
open import Syntax.DecEq using (Dec₂; yes!; ⌊_⌋)
open import Codegen.Emit using (PrintGen; Names; names; commaSep)

open import HEP.DSL.Types
  using (Decimal; mkDec; natD; showDec; toℚ; Axis; mkAxis; Schema; Fields; inner; vars;
         BTy; num; bool; val; _≟ˢ_; _≟ᶠˢ_; _≟ᵇᵗ_)
open import HEP.DSL.Analysis using (Expr; Exprs)
open import HEP.DSL.Point using (Point)
open import HEP.Backend.Plan using (Plan; nVarSlots; nHistSlots; nBinSlots)
open import HEP.Core.Program using (Summary; Site; Program)
open import HEP.DSL.Equality using (_≟ᴱ_; _≟ᴱˢ_; _≟ᵗ_)


-- Shorthand MLIR scalar & tensor objects used across `HEP.MLIR.*`.
F64 : Obj
F64 = ‵ scalar f64

I1 : Obj
I1 = ‵ scalar i1

IDX : Obj
IDX = ‵ scalar index

-- The type of a value of type `τ`.
ValTy : BTy → Ty
ValTy num  = scalar f64
ValTy bool = scalar i1

ValObj : BTy → Obj
ValObj τ = ‵ ValTy τ

-- A tuple of values, such as the state of a fold.
TupObj : Fields → Obj
TupObj []              = 𝟙
TupObj ((_ ,ᵖ τ) ∷ fs) = ValObj τ × TupObj fs

-- Static-shape dense histogram tensor: `[nVars, nHists, nBins, 3]` of `f64`
-- holding `(sumw, sumw2, sumwx)` per bin.
HistProd : ℕ → ℕ → ℕ → Prod
HistProd nVars nHists nBins = (ι nVars ⊗ ι nHists) ⊗ (ι nBins ⊗ ι 3)

HistTensor : ℕ → ℕ → ℕ → Obj
HistTensor nVars nHists nBins = ‵ tensor (HistProd nVars nHists nBins) f64

histShapeStr : ℕ → ℕ → ℕ → String
histShapeStr nVars nHists nBins =
  "tensor<" ++ show nVars ++ "x" ++ show nHists ++ "x" ++ show nBins ++ "x3xf64>"

-- Cutflow tensor: `[nVars, nCuts, 4]` of `f64` holding
-- `(passN, failN, passW, failW)` per cut.
CutTensor : ℕ → ℕ → Obj
CutTensor nVars nCuts = ‵ tensor ((ι nVars ⊗ ι nCuts) ⊗ ι 4) f64

cutShapeStr : ℕ → ℕ → String
cutShapeStr nVars nCuts =
  "tensor<" ++ show nVars ++ "x" ++ show nCuts ++ "x4xf64>"

-- The histogram tensor of a plan, and the cutflow tensor with `n` rows.
HistObj : Plan → Obj
HistObj p = HistTensor (nVarSlots p) (nHistSlots p) (nBinSlots p)

CutObj : Plan → ℕ → Obj
CutObj p n = CutTensor (nVarSlots p) n

-- Everything a kernel accumulates: the product of its outputs.
OutObj : Plan → ℕ → Obj
OutObj p n = HistObj p × CutObj p n

-- Where a kernel keeps one event's total in each bin, `y`, for the histograms
-- an event may fill more than once: a bin means `Σy²`, so the fills of one event
-- have to be added before they are squared. `none` if there are none of them.
data Scratch : Set where
  none     : Scratch
  perEvent : (marked : String → Bool) → Scratch

-- Is this histogram summed per event in the scratch?
marks : Scratch → String → Bool
marks none         _ = false
marks (perEvent f) h = f h

-- Per variation, histogram and bin: a total, and a stamp saying which
-- iteration wrote it. A total with an old stamp counts as zero, so nothing has
-- to be reset when an event ends.
ScratchProd : ℕ → ℕ → ℕ → Prod
ScratchProd nVars nHists nBins = (ι nVars ⊗ ι nHists) ⊗ ι nBins

TotalTensor StampTensor : ℕ → ℕ → ℕ → Obj
TotalTensor nVars nHists nBins = ‵ tensor (ScratchProd nVars nHists nBins) f64
StampTensor nVars nHists nBins = ‵ tensor (ScratchProd nVars nHists nBins) index

scratchShapeStr : String → ℕ → ℕ → ℕ → String
scratchShapeStr ty nVars nHists nBins =
  show nVars ++ "x" ++ show nHists ++ "x" ++ show nBins ++ "x" ++ ty

totalStr stampStr : ℕ → ℕ → ℕ → String
totalStr nv nh nb = "tensor<" ++ scratchShapeStr "f64" nv nh nb ++ ">"
stampStr nv nh nb = "tensor<" ++ scratchShapeStr "index" nv nh nb ++ ">"

ScratchObj : Plan → Scratch → Obj
ScratchObj p none         = 𝟙
ScratchObj p (perEvent _) =
  TotalTensor (nVarSlots p) (nHistSlots p) (nBinSlots p)
    × StampTensor (nVarSlots p) (nHistSlots p) (nBinSlots p)

-- What an update of a kernel threads.
StateObj : Plan → ℕ → Scratch → Obj
StateObj p n s = OutObj p n × ScratchObj p s

-- Which totals are the current event's: those with the stamp of this iteration.
Here : Obj
Here = IDX

-- Open signature of HEP primitive operations in `agda-mlir`.
data ΣHEP : Sig where
  -- Constants
  constF      : Decimal → ΣHEP 𝟙 F64
  constB      : Bool → ΣHEP 𝟙 I1
  constIdx    : ℕ → ΣHEP 𝟙 IDX
  -- Elementwise arithmetic and predicates
  addF subF mulF : ΣHEP (F64 × F64) F64
  cmpGeF cmpEqF  : ΣHEP (F64 × F64) I1
  andI orI       : ΣHEP (I1 × I1) I1
  notI           : ΣHEP I1 I1
  selectF        : ΣHEP (I1 × F64 × F64) F64
  selectI        : ΣHEP (I1 × I1 × I1) I1
  -- Columnar loads at the event index
  loadNum     : String → ΣHEP IDX F64
  loadMask    : String → ΣHEP IDX I1
  loadWeight  : ΣHEP IDX F64
  -- A field of object `j`: collection, field
  loadObjNum  : String → String → ΣHEP IDX F64
  loadObjMask : String → String → ΣHEP IDX I1
  -- The fold over the objects of an event, by a loop: collection, the most objects
  -- it has, items, start, step and the result read from the final state. It gets the event
  -- index and the values bound ahead of the columns, `ws`, which the
  -- items may read. `varied` has been decided already.
  foldOver    : String → (top : ℕ) → (fs : Fields) (Γ : Schema) (ws : Fields)
                {it st : Fields} {τ : BTy}
              → Exprs (inner fs (vars ws ++ˡ Γ)) it → Exprs [] st
              → Exprs (vars (st ++ˡ it)) st → Expr (vars st) τ
              → ΣHEP (IDX × TupObj ws) (ValObj τ)
  -- A program run once per object of a collection, by a loop, adding into
  -- both outputs. It gets the event index, the stamp of the scratch, whether
  -- the event reached this point, its weight there and the values computed
  -- for the body. The body is lowered when it is printed, for one point.
  eachObj     : (p : Plan) (n : ℕ) (s : Scratch)
                (needed : (s : Summary) → Site s → Point → Bool) (u : Point)
              → String → (top : ℕ) → (fs : Fields) (Γ : Schema) (vs : Fields)
              → Program (inner fs (vars vs ++ˡ Γ))
              → ΣHEP (StateObj p n s
                       × ((IDX × Here) × (I1 × (F64 × TupObj vs))))
                     (StateObj p n s)
  -- Binning and histogram accumulation
  binIndex    : Axis → ΣHEP F64 IDX                      -- observable
  histAccum   : (nVars nHists nBins : ℕ)
              → ΣHEP (HistTensor nVars nHists nBins × IDX × IDX × IDX × I1 × F64 × F64)
                     (HistTensor nVars nHists nBins)
  -- The same for a histogram that is summed per event, through the scratch:
  -- with `y` the event's total in the bin so far, a fill of weight
  -- `w` adds `w (w + 2y)` to `Σy²`, which is `(y + w)² - y²`.
  eventAccum  : (nVars nHists nBins : ℕ)
              → ΣHEP ((HistTensor nVars nHists nBins
                        × (TotalTensor nVars nHists nBins × StampTensor nVars nHists nBins))
                       × (Here × (IDX × IDX × IDX × I1 × F64 × F64)))
                     (HistTensor nVars nHists nBins
                       × (TotalTensor nVars nHists nBins × StampTensor nVars nHists nBins))
  -- Cutflow accumulation: variation, cut row, reached, condition, weight
  cutAccum    : (nVars nCuts : ℕ)
              → ΣHEP (CutTensor nVars nCuts × IDX × IDX
                       × I1 × I1 × F64)
                     (CutTensor nVars nCuts)
  -- Statistical likelihood primitives (used by `HEP.MLIR.LowerStats`)
  negLogPois  : ΣHEP (F64 × F64) F64
  negLogGauss : ΣHEP F64 F64

private
  binary : String → String → String → String → String → String
  binary r op a b ty = r ++ " = " ++ op ++ " " ++ a ++ ", " ++ b ++ " : " ++ ty

  boolStr : Bool → String
  boolStr true  = "true"
  boolStr false = "false"

  -- A scalar `i1` constant takes no type annotation.
  boolConst : Bool → String
  boolConst b = "arith.constant " ++ boolStr b

  const : String → String → String → String
  const r v ty = r ++ " = arith.constant " ++ v ++ " : " ++ ty

  -- Uniform binning on `[lo, hi]` with under/overflow clamped into the edge
  -- bins (and NaN into bin 0). Clamping happens in `f64`, so `fptosi` is
  -- always in range. Multiplying before dividing keeps exact edges exact.
  binLines : (r obs n lo hi : String) → List String
  binLines r obs n lo hi =
      binary (r ++ "_d") "arith.subf" obs lo "f64"
    ∷ binary (r ++ "_s") "arith.mulf" (r ++ "_d") n "f64"
    ∷ binary (r ++ "_w") "arith.subf" hi lo "f64"
    ∷ binary (r ++ "_q") "arith.divf" (r ++ "_s") (r ++ "_w") "f64"
    ∷ const (r ++ "_z") "0.0" "f64"
    ∷ const (r ++ "_one") "1.0" "f64"
    ∷ binary (r ++ "_top") "arith.subf" n (r ++ "_one") "f64"
    ∷ binary (r ++ "_a") "arith.maxnumf" (r ++ "_q") (r ++ "_z") "f64"
    ∷ binary (r ++ "_b") "arith.minnumf" (r ++ "_a") (r ++ "_top") "f64"
    ∷ (r ++ "_i = arith.fptosi " ++ r ++ "_b : f64 to i64")
    ∷ (r ++ " = arith.index_cast " ++ r ++ "_i : i64 to index")
    ∷ []

  -- The number of bins and edges the arithmetic of `binLines` is given. With a
  -- degenerate range everything goes to bin 0, as in `HEP.Semantics.Output.binOf`.
  binArgs : Axis → String ×ᵖ String ×ᵖ String
  binArgs (mkAxis n lo hi) with toℚ hi ≤ᵇ toℚ lo
  ... | true  = showDec (natD 1) ,ᵖ showDec (natD 0) ,ᵖ showDec (natD 1)
  ... | false = showDec (natD n) ,ᵖ showDec lo ,ᵖ showDec hi

  binConsts : (r : String) → Axis → List String
  binConsts r ax =
    let (n ,ᵖ lo ,ᵖ hi) = binArgs ax
    in const (r ++ "_n") n "f64"
     ∷ const (r ++ "_lo") lo "f64"
     ∷ const (r ++ "_hi") hi "f64"
     ∷ []

  -- Add `(w, r_ww, w·x)` to slot `[v, hi, b]`, or zeros when masked out, where
  -- `square` computes `r_ww`.
  accumWith : (square : List String) (r ty h v hi b mask w x : String) → List String
  accumWith square r ty h v hi b mask w x =
      const (r ++ "_z") "0.0" "f64"
    ∷ const (r ++ "_c0") "0" "index"
    ∷ const (r ++ "_c1") "1" "index"
    ∷ const (r ++ "_c2") "2" "index"
    ∷ square
      ++ˡ binary (r ++ "_wx") "arith.mulf" w x "f64"
    ∷ moment "0" w            h              (r ++ "_t0")
      ++ˡ moment "1" (r ++ "_ww") (r ++ "_t0") (r ++ "_t1")
      ++ˡ moment "2" (r ++ "_wx") (r ++ "_t1") r
    where
      moment : String → String → String → String → List String
      moment m value from to =
        let at = "[" ++ v ++ ", " ++ hi ++ ", " ++ b ++ ", " ++ r ++ "_c" ++ m ++ "]"
        in (r ++ "_d" ++ m ++ " = arith.select " ++ mask ++ ", " ++ value ++ ", " ++ r ++ "_z : f64")
         ∷ (r ++ "_o" ++ m ++ " = tensor.extract " ++ from ++ at ++ " : " ++ ty)
         ∷ binary (r ++ "_n" ++ m) "arith.addf" (r ++ "_o" ++ m) (r ++ "_d" ++ m) "f64"
         ∷ (to ++ " = tensor.insert " ++ r ++ "_n" ++ m ++ " into " ++ from ++ at ++ " : " ++ ty)
         ∷ []

  accumLines : (r ty h v hi b mask w x : String) → List String
  accumLines r ty h v hi b mask w x =
    accumWith (binary (r ++ "_ww") "arith.mulf" w w "f64" ∷ []) r ty h v hi b mask w x

  -- The same through the scratch at `[v, hi, b]`: `y0` is the total of the
  -- event stamped `t`, and zero if the stamp is older. Results `r`, `yr`, `sr`.
  eventLines : (r yr sr ty yty sty h y s t v hi b mask w x : String) → List String
  eventLines r yr sr ty yty sty h y s t v hi b mask w x =
    accumWith
      (  (r ++ "_so = tensor.extract " ++ s ++ at ++ " : " ++ sty)
       ∷ binary (r ++ "_same") "arith.cmpi eq," (r ++ "_so") t "index"
       ∷ (r ++ "_yo = tensor.extract " ++ y ++ at ++ " : " ++ yty)
       ∷ (r ++ "_y0 = arith.select " ++ r ++ "_same, " ++ r ++ "_yo, " ++ r ++ "_z : f64")
       ∷ binary (r ++ "_yy") "arith.addf" (r ++ "_y0") (r ++ "_y0") "f64"
       ∷ binary (r ++ "_yw") "arith.addf" w (r ++ "_yy") "f64"
       ∷ binary (r ++ "_ww") "arith.mulf" w (r ++ "_yw") "f64"
       ∷ [])
      r ty h v hi b mask w x
    ++ˡ binary (r ++ "_yn") "arith.addf" (r ++ "_y0") (r ++ "_d0") "f64"
      ∷ (yr ++ " = tensor.insert " ++ r ++ "_yn into " ++ y ++ at ++ " : " ++ yty)
      ∷ (sr ++ " = tensor.insert " ++ t ++ " into " ++ s ++ at ++ " : " ++ sty)
      ∷ []
    where
      at = "[" ++ v ++ ", " ++ hi ++ ", " ++ b ++ "]"

  -- Add `(1, 0, w, 0)` for a pass, `(0, 1, 0, w)` for a fail and zeros for an
  -- event that did not reach the cut.
  cutLines : (r ty h v k reached cond wgt : String) → List String
  cutLines r ty h v k reached cond wgt =
      (r ++ "_t = " ++ boolConst true)
    ∷ binary (r ++ "_nc") "arith.xori" cond (r ++ "_t") "i1"
    ∷ binary (r ++ "_p") "arith.andi" reached cond "i1"
    ∷ binary (r ++ "_f") "arith.andi" reached (r ++ "_nc") "i1"
    ∷ const (r ++ "_z") "0.0" "f64"
    ∷ const (r ++ "_u") "1.0" "f64"
    ∷ pick "0" "_p" (r ++ "_u")
    ∷ pick "1" "_f" (r ++ "_u")
    ∷ pick "2" "_p" wgt
    ∷ pick "3" "_f" wgt
    ∷ cell "0" h              (r ++ "_s0")
      ++ˡ cell "1" (r ++ "_s0") (r ++ "_s1")
      ++ˡ cell "2" (r ++ "_s1") (r ++ "_s2")
      ++ˡ cell "3" (r ++ "_s2") r
    where
      pick : String → String → String → String
      pick m mask value =
        r ++ "_d" ++ m ++ " = arith.select " ++ r ++ mask ++ ", " ++ value ++ ", "
          ++ r ++ "_z : f64"

      cell : String → String → String → List String
      cell m from to =
        let at = "[" ++ v ++ ", " ++ k ++ ", " ++ r ++ "_c" ++ m ++ "]"
        in const (r ++ "_c" ++ m) m "index"
         ∷ (r ++ "_o" ++ m ++ " = tensor.extract " ++ from ++ at ++ " : " ++ ty)
         ∷ binary (r ++ "_n" ++ m) "arith.addf" (r ++ "_o" ++ m) (r ++ "_d" ++ m) "f64"
         ∷ (to ++ " = tensor.insert " ++ r ++ "_n" ++ m ++ " into " ++ from ++ at ++ " : " ++ ty)
         ∷ []

  column : String → String
  column name = "%col_" ++ name

  objColumn : String → String → String
  objColumn c f = "%obj_" ++ c ++ "." ++ f

  loadF64 : (r src i : String) → List String
  loadF64 r src i = (r ++ " = memref.load " ++ src ++ "[" ++ i ++ "] : memref<?xf64>") ∷ []

  -- Booleans are stored as bytes.
  loadBool : (r src i : String) → List String
  loadBool r src i =
      (r ++ "_b = memref.load " ++ src ++ "[" ++ i ++ "] : memref<?xi8>")
    ∷ const (r ++ "_z") "0" "i8"
    ∷ binary r "arith.cmpi ne," (r ++ "_b") (r ++ "_z") "i8"
    ∷ []

-- Prints the loop of one `foldOver`, given its result and index names. It is a
-- parameter because the body is lowered and printed with this same printer
-- (`HEP.MLIR.Body`).
LoopPrinter : Set
LoopPrinter = String → (top : ℕ) → (fs : Fields) (Γ : Schema) (ws : Fields)
              {it st : Fields} {τ : BTy}
            → Exprs (inner fs (vars ws ++ˡ Γ)) it → Exprs [] st
            → Exprs (vars (st ++ˡ it)) st → Expr (vars st) τ
            → List String → (r i : String) → List String

-- Prints the loop of one `eachObj`, given the names of its inputs and results;
-- those of the scratch come as lists, which are empty if there is none.
EachPrinter : Set
EachPrinter = (p : Plan) (n : ℕ) (s : Scratch)
              (needed : (s : Summary) → Site s → Point → Bool) (u : Point)
            → String → (top : ℕ) → (fs : Fields) (Γ : Schema) (vs : Fields)
            → Program (inner fs (vars vs ++ˡ Γ))
            → (h cf : String) → List String → (i t mask wgt : String) → List String
            → (hr cr : String) → List String → List String

-- Real MLIR dialect printer plugged into `agda-mlir`'s `Codegen.Emit`.
printWith : LoopPrinter → EachPrinter → PrintGen ΣHEP
printWith loop each (constF d)    _ (‵ r) =
  (r ++ " = arith.constant " ++ showDec d ++ " : f64") ∷ []
printWith loop each (constB b)    _ (‵ r) = (r ++ " = " ++ boolConst b) ∷ []
printWith loop each (constIdx n)    _ (‵ r) =
  (r ++ " = arith.constant " ++ show n ++ " : index") ∷ []
printWith loop each addF   (‵ a , ‵ b) (‵ r) = binary r "arith.addf" a b "f64" ∷ []
printWith loop each subF   (‵ a , ‵ b) (‵ r) = binary r "arith.subf" a b "f64" ∷ []
printWith loop each mulF   (‵ a , ‵ b) (‵ r) = binary r "arith.mulf" a b "f64" ∷ []
printWith loop each cmpGeF (‵ a , ‵ b) (‵ r) = binary r "arith.cmpf oge," a b "f64" ∷ []
printWith loop each cmpEqF (‵ a , ‵ b) (‵ r) = binary r "arith.cmpf oeq," a b "f64" ∷ []
printWith loop each andI   (‵ a , ‵ b) (‵ r) = binary r "arith.andi" a b "i1" ∷ []
printWith loop each orI    (‵ a , ‵ b) (‵ r) = binary r "arith.ori" a b "i1" ∷ []
printWith loop each notI   (‵ a) (‵ r) =
  -- `xor` with an all-true constant, declared next to its only use.
  (r ++ "_t = " ++ boolConst true)
  ∷ binary r "arith.xori" a (r ++ "_t") "i1" ∷ []
printWith loop each selectF (‵ c , ‵ t , ‵ f) (‵ r) =
  (r ++ " = arith.select " ++ c ++ ", " ++ t ++ ", " ++ f ++ " : f64") ∷ []
printWith loop each selectI (‵ c , ‵ t , ‵ f) (‵ r) =
  (r ++ " = arith.select " ++ c ++ ", " ++ t ++ ", " ++ f ++ " : i1") ∷ []
printWith loop each (loadNum name)  (‵ i) (‵ r) = loadF64 r (column name) i
printWith loop each (loadMask name) (‵ i) (‵ r) = loadBool r (column name) i
printWith loop each loadWeight    (‵ i) (‵ r) = loadF64 r "%weight" i
printWith loop each (loadObjNum c f)  (‵ j) (‵ r) = loadF64 r (objColumn c f) j
printWith loop each (loadObjMask c f) (‵ j) (‵ r) = loadBool r (objColumn c f) j
printWith loop each (foldOver c top fs Γ ws items start step out) (‵ i , bound) (‵ r) =
  loop c top fs Γ ws items start step out (names bound) r i
printWith loop each (eachObj p n s needed u c top fs Γ vs body)
                    (((‵ h , ‵ cf) , scr) , (‵ i , ‵ t) , ‵ m , ‵ x , bound)
                    ((‵ hr , ‵ cr) , scr′) =
  each p n s needed u c top fs Γ vs body h cf (names scr) i t m x (names bound) hr cr (names scr′)
printWith loop each (binIndex ax) (‵ obs) (‵ r) =
  binConsts r ax ++ˡ binLines r obs (r ++ "_n") (r ++ "_lo") (r ++ "_hi")
printWith loop each (histAccum nv nh nb) (‵ h , ‵ v , ‵ hi , ‵ b , ‵ m , ‵ w , ‵ x) (‵ r) =
  accumLines r (histShapeStr nv nh nb) h v hi b m w x
printWith loop each (eventAccum nv nh nb)
          ((‵ h , (‵ y , ‵ s)) , ‵ t , ‵ v , ‵ hi , ‵ b , ‵ m , ‵ w , ‵ x)
          (‵ r , (‵ yr , ‵ sr)) =
  eventLines r yr sr (histShapeStr nv nh nb) (totalStr nv nh nb) (stampStr nv nh nb)
             h y s t v hi b m w x
printWith loop each (cutAccum nv nc) (‵ h , ‵ v , ‵ k , ‵ m , ‵ c , ‵ x) (‵ r) =
  cutLines r (cutShapeStr nv nc) h v k m c x
printWith loop each negLogPois      (‵ obs , ‵ exp)         (‵ r) =
  (r ++ " = func.call @hep_neg_log_pois(" ++ obs ++ ", " ++ exp ++ ") : (f64, f64) -> f64") ∷ []
printWith loop each negLogGauss     (‵ θ)                   (‵ r) =
  (r ++ " = func.call @hep_neg_log_gauss(" ++ θ ++ ") : (f64) -> f64") ∷ []

private
  _≟ᴰ_ : (x y : Decimal) → Maybe (x ≡ y)
  mkDec a m p ≟ᴰ mkDec b n q with a BoolP.≟ b | m ℕP.≟ n | p ℕP.≟ q
  ... | yes refl | yes refl | yes refl = just refl
  ... | _        | _        | _        = nothing

private
  _≟ˣ_ : (x y : Axis) → Maybe (x ≡ y)
  mkAxis m a b ≟ˣ mkAxis n c d with m ℕP.≟ n | a ≟ᴰ c | b ≟ᴰ d
  ... | yes refl | just refl | just refl = just refl
  ... | _        | _         | _         = nothing

-- Sound decidable equality on `ΣHEP` for `agda-mlir`'s `Codegen.CSE`.
eqHEP : Dec₂ ΣHEP
eqHEP (constF x) (constF y) with x ≟ᴰ y
... | just refl = yes!
... | nothing   = nothing
eqHEP (constB a) (constB b) with a BoolP.≟ b
... | yes refl = yes!
... | no _     = nothing
eqHEP (constIdx m) (constIdx n) with m ℕP.≟ n
... | yes refl = yes!
... | no _     = nothing
eqHEP addF addF = yes!
eqHEP subF subF = yes!
eqHEP mulF mulF = yes!
eqHEP cmpGeF cmpGeF = yes!
eqHEP cmpEqF cmpEqF = yes!
eqHEP andI andI = yes!
eqHEP orI orI = yes!
eqHEP notI notI = yes!
eqHEP selectF selectF = yes!
eqHEP selectI selectI = yes!
eqHEP loadWeight loadWeight = yes!
eqHEP (loadNum a) (loadNum b) with a StrP.≟ b
... | yes refl = yes!
... | no _     = nothing
eqHEP (loadMask a) (loadMask b) with a StrP.≟ b
... | yes refl = yes!
... | no _     = nothing
eqHEP (loadObjNum c f) (loadObjNum d g) with c StrP.≟ d | f StrP.≟ g
... | yes refl | yes refl = yes!
... | _        | _        = nothing
eqHEP (loadObjMask c f) (loadObjMask d g) with c StrP.≟ d | f StrP.≟ g
... | yes refl | yes refl = yes!
... | _        | _        = nothing
eqHEP (foldOver c m fs Γ us {τ = σ} i z k o) (foldOver d n gs Δ vs {τ = τ} j y l p)
  with c StrP.≟ d | m ℕP.≟ n | fs ≟ᶠˢ gs | Γ ≟ˢ Δ | us ≟ᶠˢ vs | σ ≟ᵇᵗ τ
... | yes refl | yes refl | yes refl | yes refl | yes refl | yes refl with i ≟ᴱˢ j
...   | nothing   = nothing
...   | just refl with z ≟ᴱˢ y
...     | nothing   = nothing
...     | just refl with k ≟ᵗ l | o ≟ᴱ p
...       | just refl | just refl = yes!
...       | _         | _         = nothing
eqHEP (foldOver c m fs Γ us i z k o) (foldOver d n gs Δ vs j y l p) | _ | _ | _ | _ | _ | _ = nothing
eqHEP (binIndex x) (binIndex y) with x ≟ˣ y
... | just refl = yes!
... | nothing   = nothing
eqHEP (histAccum v₁ h₁ b₁) (histAccum v₂ h₂ b₂)
  with v₁ ℕP.≟ v₂ | h₁ ℕP.≟ h₂ | b₁ ℕP.≟ b₂
... | yes refl | yes refl | yes refl = yes!
... | _        | _        | _        = nothing
eqHEP (eventAccum v₁ h₁ b₁) (eventAccum v₂ h₂ b₂)
  with v₁ ℕP.≟ v₂ | h₁ ℕP.≟ h₂ | b₁ ℕP.≟ b₂
... | yes refl | yes refl | yes refl = yes!
... | _        | _        | _        = nothing
eqHEP (cutAccum v₁ c₁) (cutAccum v₂ c₂) with v₁ ℕP.≟ v₂ | c₁ ℕP.≟ c₂
... | yes refl | yes refl = yes!
... | _        | _        = nothing
eqHEP negLogPois negLogPois     = yes!
eqHEP negLogGauss negLogGauss   = yes!
eqHEP _ _                       = nothing

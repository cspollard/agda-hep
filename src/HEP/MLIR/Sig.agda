{-# OPTIONS --without-K --safe #-}

-- Concrete HEP generator signature for `agda-mlir` (`deps/agda-mlir`).
--
-- Plugs directly into `agda-mlir`'s:
--   * `Syntax.Free ΣHEP`      (free cartesian category over HEP ops)
--   * `Codegen.Functor ΣHEP`  (strictly cartesian functor `emit : Free ΣHEP → Code ΣHEP`)
--   * `Codegen.Emit`          (real SSA-named MLIR text printer)
--
-- Covers both analysis primitives AND statistical likelihood primitives
-- (`negLogPois`, `negLogGauss`). Elementwise ops are indexed by a lane `Width`,
-- so the scalar and batched kernels share one signature and one lowering.
--
-- Analysis ops print as self-contained MLIR: columns are `memref` arguments of
-- the kernel function (named `%col_<name>` and `%weight`), binning is inline
-- arithmetic and accumulation is `tensor.extract` / `tensor.insert`. Batched
-- values are declared with `tensor` object types but PRINT as `vector<Bxt>`;
-- they never cross a region boundary, where the object type would be printed.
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
open import Syntax.DecEq using (Dec₂; Het₂; ⌊_⌋)
open import Codegen.Emit using (PrintGen; Names; names; commaSep)

open import HEP.DSL.Types
  using (Decimal; mkDec; natD; showDec; toℚ; Axis; mkAxis; Schema; Fields; inner; vars;
         BTy; num; bool; val; _≟ˢ_; _≟ᶠˢ_; _≟ᵇᵗ_)
open import HEP.DSL.Analysis using (Expr; Exprs)
open import HEP.DSL.Variations using (Universe)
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

-- Lane width: one event, or a batch of `B` events.
data Width : Set where
  one   : Width
  batch : ℕ → Width

-- How many events an iteration works on.
lanes : Width → ℕ
lanes one       = 1
lanes (batch B) = B

numTy maskTy : Width → Ty
numTy one        = scalar f64
numTy (batch B)  = tensor (ι B) f64
maskTy one       = scalar i1
maskTy (batch B) = tensor (ι B) i1

NumObj MaskObj : Width → Obj
NumObj w  = ‵ numTy w
MaskObj w = ‵ maskTy w

-- The type of a value of type `τ`.
ValTy : Width → BTy → Ty
ValTy w num  = numTy w
ValTy w bool = maskTy w

ValObj : Width → BTy → Obj
ValObj w τ = ‵ ValTy w τ

-- A tuple of values of width `w`.
TupObjAt : Width → Fields → Obj
TupObjAt w []               = 𝟙
TupObjAt w ((_ ,ᵖ τ) ∷ fs) = ValObj w τ × TupObjAt w fs

-- The state of a fold, for one lane.
TupObj : Fields → Obj
TupObj = TupObjAt one

numStr maskStr : Width → String
numStr one        = "f64"
numStr (batch B)  = "vector<" ++ show B ++ "xf64>"
maskStr one       = "i1"
maskStr (batch B) = "vector<" ++ show B ++ "xi1>"

private
  _≟ʷ_ : (v w : Width) → Maybe (v ≡ w)
  one     ≟ʷ one     = just refl
  batch m ≟ʷ batch n with m ℕP.≟ n
  ... | yes refl = just refl
  ... | no _     = nothing
  _       ≟ʷ _       = nothing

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
  perEvent : (lanes : ℕ) (marked : String → Bool) → Scratch

-- Is this histogram summed per event in the scratch?
marks : Scratch → String → Bool
marks none           _ = false
marks (perEvent _ f) h = f h

-- Per lane, variation, histogram and bin: a total, and a stamp saying which
-- iteration wrote it. A total with an old stamp counts as zero, so nothing has
-- to be reset when an event ends.
ScratchProd : ℕ → ℕ → ℕ → ℕ → Prod
ScratchProd L nVars nHists nBins = ι L ⊗ ((ι nVars ⊗ ι nHists) ⊗ ι nBins)

TotalTensor StampTensor : ℕ → ℕ → ℕ → ℕ → Obj
TotalTensor L nVars nHists nBins = ‵ tensor (ScratchProd L nVars nHists nBins) f64
StampTensor L nVars nHists nBins = ‵ tensor (ScratchProd L nVars nHists nBins) index

scratchShapeStr : String → ℕ → ℕ → ℕ → ℕ → String
scratchShapeStr ty L nVars nHists nBins =
  show L ++ "x" ++ show nVars ++ "x" ++ show nHists ++ "x" ++ show nBins ++ "x" ++ ty

totalStr stampStr : ℕ → ℕ → ℕ → ℕ → String
totalStr L nv nh nb = "tensor<" ++ scratchShapeStr "f64" L nv nh nb ++ ">"
stampStr L nv nh nb = "tensor<" ++ scratchShapeStr "index" L nv nh nb ++ ">"

ScratchObj : Plan → Scratch → Obj
ScratchObj p none           = 𝟙
ScratchObj p (perEvent L _) =
  TotalTensor L (nVarSlots p) (nHistSlots p) (nBinSlots p)
    × StampTensor L (nVarSlots p) (nHistSlots p) (nBinSlots p)

-- What an update of a kernel threads.
StateObj : Plan → ℕ → Scratch → Obj
StateObj p n s = OutObj p n × ScratchObj p s

-- Which totals are the current event's: the stamp of this iteration, and the
-- lane (which only operations on one lane read).
Here : Obj
Here = IDX × IDX

-- Open signature of HEP primitive operations in `agda-mlir`.
data ΣHEP : Sig where
  -- Constants (splatted across a batch)
  constF      : (w : Width) → Decimal → ΣHEP 𝟙 (NumObj w)
  constB      : (w : Width) → Bool → ΣHEP 𝟙 (MaskObj w)
  constIdx    : ℕ → ΣHEP 𝟙 IDX
  -- Elementwise arithmetic and predicates
  addF subF mulF : (w : Width) → ΣHEP (NumObj w × NumObj w) (NumObj w)
  cmpGeF cmpEqF  : (w : Width) → ΣHEP (NumObj w × NumObj w) (MaskObj w)
  andI orI       : (w : Width) → ΣHEP (MaskObj w × MaskObj w) (MaskObj w)
  notI           : (w : Width) → ΣHEP (MaskObj w) (MaskObj w)
  selectF        : (w : Width) → ΣHEP (MaskObj w × NumObj w × NumObj w) (NumObj w)
  selectI        : (w : Width) → ΣHEP (MaskObj w × MaskObj w × MaskObj w) (MaskObj w)
  -- Columnar loads at event (or chunk) index
  loadNum     : (w : Width) → String → ΣHEP IDX (NumObj w)
  loadMask    : (w : Width) → String → ΣHEP IDX (MaskObj w)
  loadWeight  : (w : Width) → ΣHEP IDX (NumObj w)
  -- A field of object `j`: collection, field
  loadObjNum  : String → String → ΣHEP IDX F64
  loadObjMask : String → String → ΣHEP IDX I1
  -- The fold over the objects each event owns, by a loop: collection, items,
  -- start, step and the result read from the final state. It gets the event (or
  -- chunk) index and the values bound ahead of the columns, `ws`, which the
  -- items may read. `varied` has been decided already.
  foldOver    : (w : Width) → String → (fs : Fields) (Γ : Schema) (ws : Fields)
                {it st : Fields} {τ : BTy}
              → Exprs (inner fs (vars ws ++ˡ Γ)) it → Exprs [] st
              → Exprs (vars (st ++ˡ it)) st → Expr (vars st) τ
              → ΣHEP (IDX × TupObjAt w ws) (ValObj w τ)
  -- A program run once per object of a collection, by a loop, adding into
  -- both outputs. It gets the event (or chunk) index, the stamp and lane of the
  -- scratch and, per lane, whether
  -- the event reached this point, its weight there and the values computed
  -- for the body. The body is lowered when it is printed, for one universe.
  eachObj     : (w : Width) (p : Plan) (n : ℕ) (s : Scratch)
                (needed : (s : Summary) → Site s → Universe → Bool) (u : Universe)
              → String → (fs : Fields) (Γ : Schema) (vs : Fields)
              → Program (inner fs (vars vs ++ˡ Γ))
              → ΣHEP (StateObj p n s
                       × ((IDX × Here) × (MaskObj w × (NumObj w × TupObjAt w vs))))
                     (StateObj p n s)
  -- Binning and histogram accumulation
  binIndex    : Axis → ΣHEP F64 IDX                      -- observable
  histAccum   : (nVars nHists nBins : ℕ)
              → ΣHEP (HistTensor nVars nHists nBins × IDX × IDX × IDX × I1 × F64 × F64)
                     (HistTensor nVars nHists nBins)
  histAccumBatch : (B nVars nHists nBins : ℕ) → Axis
                 → ΣHEP (HistTensor nVars nHists nBins × IDX × IDX
                          × MaskObj (batch B) × NumObj (batch B) × NumObj (batch B))
                        (HistTensor nVars nHists nBins)
  -- The same for a histogram that is summed per event, through the scratch of
  -- `L` lanes: with `y` the event's total in the bin so far, a fill of weight
  -- `w` adds `w (w + 2y)` to `Σy²`, which is `(y + w)² - y²`.
  eventAccum  : (L nVars nHists nBins : ℕ)
              → ΣHEP ((HistTensor nVars nHists nBins
                        × (TotalTensor L nVars nHists nBins × StampTensor L nVars nHists nBins))
                       × (Here × (IDX × IDX × IDX × I1 × F64 × F64)))
                     (HistTensor nVars nHists nBins
                       × (TotalTensor L nVars nHists nBins × StampTensor L nVars nHists nBins))
  eventAccumBatch : (B L nVars nHists nBins : ℕ) → Axis
              → ΣHEP ((HistTensor nVars nHists nBins
                        × (TotalTensor L nVars nHists nBins × StampTensor L nVars nHists nBins))
                       × (Here × (IDX × IDX
                           × MaskObj (batch B) × NumObj (batch B) × NumObj (batch B))))
                     (HistTensor nVars nHists nBins
                       × (TotalTensor L nVars nHists nBins × StampTensor L nVars nHists nBins))
  -- Cutflow accumulation: variation, cut row, reached, condition, weight
  cutAccum    : (w : Width) (nVars nCuts : ℕ)
              → ΣHEP (CutTensor nVars nCuts × IDX × IDX
                       × MaskObj w × MaskObj w × NumObj w)
                     (CutTensor nVars nCuts)
  -- Statistical likelihood primitives (used by `HEP.MLIR.LowerStats`)
  negLogPois  : ΣHEP (F64 × F64) F64
  negLogGauss : ΣHEP F64 F64

private
  binary : String → String → String → String → String → String
  binary r op a b ty = r ++ " = " ++ op ++ " " ++ a ++ ", " ++ b ++ " : " ++ ty

  splat : Width → String → String
  splat one       v = v
  splat (batch _) v = "dense<" ++ v ++ ">"

  boolStr : Bool → String
  boolStr true  = "true"
  boolStr false = "false"

  -- A scalar `i1` constant takes no type annotation.
  boolConst : Width → Bool → String
  boolConst one       b = "arith.constant " ++ boolStr b
  boolConst (batch B) b = "arith.constant dense<" ++ boolStr b ++ "> : " ++ maskStr (batch B)

  selectTy : Width → String → String
  selectTy one       ty = ty
  selectTy (batch B) ty = maskStr (batch B) ++ ", " ++ ty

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

  -- The same through the scratch at `[lane, v, hi, b]`: `y0` is the total of the
  -- event stamped `t`, and zero if the stamp is older. Results `r`, `yr`, `sr`.
  eventLines : (r yr sr ty yty sty h y s t lane v hi b mask w x : String) → List String
  eventLines r yr sr ty yty sty h y s t lane v hi b mask w x =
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
      at = "[" ++ lane ++ ", " ++ v ++ ", " ++ hi ++ ", " ++ b ++ "]"

  -- One lane after another, threading the histogram.
  laneLines : (r ty : String) (B todo : ℕ) (h v hi mask w x n lo hi′ : String) → List String
  laneLines r ty B zero       h v hi mask w x n lo hi′ = []
  laneLines r ty B (suc todo) h v hi mask w x n lo hi′ =
    let k    = B ∸ suc todo
        l    = r ++ "_l" ++ show k
        at   = "[" ++ show k ++ "]"
        out  = isLast todo
        lane : String → String → String → String → String
        lane res vec ety src = res ++ " = vector.extract " ++ vec ++ at ++ " : " ++ ety ++ " from " ++ src
    in lane (l ++ "_m") mask "i1"  (maskStr (batch B))
     ∷ lane (l ++ "_w") w    "f64" (numStr (batch B))
     ∷ lane (l ++ "_x") x    "f64" (numStr (batch B))
     ∷ binLines (l ++ "_bin") (l ++ "_x") n lo hi′
       ++ˡ accumLines out ty h v hi (l ++ "_bin") (l ++ "_m") (l ++ "_w") (l ++ "_x")
       ++ˡ laneLines r ty B todo out v hi mask w x n lo hi′
    where
      isLast : ℕ → String
      isLast zero    = r
      isLast (suc _) = r ++ "_h" ++ show (B ∸ suc todo)

  -- The same, threading the scratch too.
  eventLaneLines : (r yr sr ty yty sty : String) (B todo : ℕ)
                   (h y s t v hi mask w x n lo hi′ : String) → List String
  eventLaneLines r yr sr ty yty sty B zero       h y s t v hi mask w x n lo hi′ = []
  eventLaneLines r yr sr ty yty sty B (suc todo) h y s t v hi mask w x n lo hi′ =
    let k  = show (B ∸ suc todo)
        l  = r ++ "_l" ++ k
        lane : String → String → String → String → String
        lane res vec ety src =
          res ++ " = vector.extract " ++ vec ++ "[" ++ k ++ "] : " ++ ety ++ " from " ++ src
    in lane (l ++ "_m") mask "i1"  (maskStr (batch B))
     ∷ lane (l ++ "_w") w    "f64" (numStr (batch B))
     ∷ lane (l ++ "_x") x    "f64" (numStr (batch B))
     ∷ const (l ++ "_k") k "index"
     ∷ binLines (l ++ "_bin") (l ++ "_x") n lo hi′
       ++ˡ eventLines (next "_h" r todo) (next "_tot" yr todo) (next "_st" sr todo) ty yty sty
             h y s t (l ++ "_k") v hi (l ++ "_bin") (l ++ "_m") (l ++ "_w") (l ++ "_x")
       ++ˡ eventLaneLines r yr sr ty yty sty B todo
             (next "_h" r todo) (next "_tot" yr todo) (next "_st" sr todo) t v hi mask w x n lo hi′
    where
      next : String → String → ℕ → String
      next _ last zero    = last
      next p _    (suc _) = r ++ p ++ show (B ∸ suc todo)

  -- Add `(1, 0, w, 0)` for a pass, `(0, 1, 0, w)` for a fail and zeros for an
  -- event that did not reach the cut. A batch adds lane after lane: the ordered
  -- `vector.reduction` starts from the old cell, so it rounds as the scalar
  -- kernel does.
  cutLines : Width → (r ty h v k reached cond wgt : String) → List String
  cutLines w r ty h v k reached cond wgt =
      (r ++ "_t = " ++ boolConst w true)
    ∷ binary (r ++ "_nc") "arith.xori" cond (r ++ "_t") (maskStr w)
    ∷ binary (r ++ "_p") "arith.andi" reached cond (maskStr w)
    ∷ binary (r ++ "_f") "arith.andi" reached (r ++ "_nc") (maskStr w)
    ∷ const (r ++ "_z") (splat w "0.0") (numStr w)
    ∷ const (r ++ "_u") (splat w "1.0") (numStr w)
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
          ++ r ++ "_z : " ++ selectTy w (numStr w)

      add : Width → String → String
      add one       m =
        binary (r ++ "_n" ++ m) "arith.addf" (r ++ "_o" ++ m) (r ++ "_d" ++ m) "f64"
      add (batch B) m =
        r ++ "_n" ++ m ++ " = vector.reduction <add>, " ++ r ++ "_d" ++ m ++ ", "
          ++ r ++ "_o" ++ m ++ " : " ++ numStr (batch B) ++ " into f64"

      cell : String → String → String → List String
      cell m from to =
        let at = "[" ++ v ++ ", " ++ k ++ ", " ++ r ++ "_c" ++ m ++ "]"
        in const (r ++ "_c" ++ m) m "index"
         ∷ (r ++ "_o" ++ m ++ " = tensor.extract " ++ from ++ at ++ " : " ++ ty)
         ∷ add w m
         ∷ (to ++ " = tensor.insert " ++ r ++ "_n" ++ m ++ " into " ++ from ++ at ++ " : " ++ ty)
         ∷ []

  column : String → String
  column name = "%col_" ++ name

  objColumn : String → String → String
  objColumn c f = "%obj_" ++ c ++ "." ++ f

  -- `vector.load` of the chunk at index `i`.
  chunk : (r src i ety : String) (B : ℕ) → List String
  chunk r src i ety B =
      const (r ++ "_c") (show B) "index"
    ∷ binary (r ++ "_o") "arith.muli" i (r ++ "_c") "index"
    ∷ (r ++ " = vector.load " ++ src ++ "[" ++ r ++ "_o] : memref<?x" ++ ety
         ++ ">, vector<" ++ show B ++ "x" ++ ety ++ ">")
    ∷ []

  loadF64 : Width → (r src i : String) → List String
  loadF64 one       r src i = (r ++ " = memref.load " ++ src ++ "[" ++ i ++ "] : memref<?xf64>") ∷ []
  loadF64 (batch B) r src i = chunk r src i "f64" B

  -- Booleans are stored as bytes.
  loadBool : Width → (r src i : String) → List String
  loadBool one       r src i =
      (r ++ "_b = memref.load " ++ src ++ "[" ++ i ++ "] : memref<?xi8>")
    ∷ const (r ++ "_z") "0" "i8"
    ∷ binary r "arith.cmpi ne," (r ++ "_b") (r ++ "_z") "i8"
    ∷ []
  loadBool (batch B) r src i =
    chunk (r ++ "_b") src i "i8" B
      ++ˡ const (r ++ "_z") "dense<0>" ("vector<" ++ show B ++ "xi8>")
       ∷ binary r "arith.cmpi ne," (r ++ "_b") (r ++ "_z") ("vector<" ++ show B ++ "xi8>")
       ∷ []

-- Prints the loop of one `foldOver`, given its result and index names. It is a
-- parameter because the body is lowered and printed with this same printer
-- (`HEP.MLIR.Body`).
LoopPrinter : Set
LoopPrinter = (w : Width) → String → (fs : Fields) (Γ : Schema) (ws : Fields)
              {it st : Fields} {τ : BTy}
            → Exprs (inner fs (vars ws ++ˡ Γ)) it → Exprs [] st
            → Exprs (vars (st ++ˡ it)) st → Expr (vars st) τ
            → List String → (r i : String) → List String

-- Prints the loop of one `eachObj`, given the names of its inputs and results;
-- those of the scratch come as lists, which are empty if there is none.
EachPrinter : Set
EachPrinter = (w : Width) (p : Plan) (n : ℕ) (s : Scratch)
              (needed : (s : Summary) → Site s → Universe → Bool) (u : Universe)
            → String → (fs : Fields) (Γ : Schema) (vs : Fields)
            → Program (inner fs (vars vs ++ˡ Γ))
            → (h cf : String) → List String → (i t lane mask wgt : String) → List String
            → (hr cr : String) → List String → List String

-- Real MLIR dialect printer plugged into `agda-mlir`'s `Codegen.Emit`.
printWith : LoopPrinter → EachPrinter → PrintGen ΣHEP
printWith loop each (constF w d)    _ (‵ r) =
  (r ++ " = arith.constant " ++ splat w (showDec d) ++ " : " ++ numStr w) ∷ []
printWith loop each (constB w b)    _ (‵ r) = (r ++ " = " ++ boolConst w b) ∷ []
printWith loop each (constIdx n)    _ (‵ r) =
  (r ++ " = arith.constant " ++ show n ++ " : index") ∷ []
printWith loop each (addF w)   (‵ a , ‵ b) (‵ r) = binary r "arith.addf" a b (numStr w) ∷ []
printWith loop each (subF w)   (‵ a , ‵ b) (‵ r) = binary r "arith.subf" a b (numStr w) ∷ []
printWith loop each (mulF w)   (‵ a , ‵ b) (‵ r) = binary r "arith.mulf" a b (numStr w) ∷ []
printWith loop each (cmpGeF w) (‵ a , ‵ b) (‵ r) = binary r "arith.cmpf oge," a b (numStr w) ∷ []
printWith loop each (cmpEqF w) (‵ a , ‵ b) (‵ r) = binary r "arith.cmpf oeq," a b (numStr w) ∷ []
printWith loop each (andI w)   (‵ a , ‵ b) (‵ r) = binary r "arith.andi" a b (maskStr w) ∷ []
printWith loop each (orI w)    (‵ a , ‵ b) (‵ r) = binary r "arith.ori" a b (maskStr w) ∷ []
printWith loop each (notI w)   (‵ a) (‵ r) =
  -- `xor` with an all-true constant, declared next to its only use.
  (r ++ "_t = " ++ boolConst w true)
  ∷ binary r "arith.xori" a (r ++ "_t") (maskStr w) ∷ []
printWith loop each (selectF w) (‵ c , ‵ t , ‵ f) (‵ r) =
  (r ++ " = arith.select " ++ c ++ ", " ++ t ++ ", " ++ f ++ " : " ++ selectTy w (numStr w)) ∷ []
printWith loop each (selectI w) (‵ c , ‵ t , ‵ f) (‵ r) =
  (r ++ " = arith.select " ++ c ++ ", " ++ t ++ ", " ++ f ++ " : " ++ selectTy w (maskStr w)) ∷ []
printWith loop each (loadNum w name)  (‵ i) (‵ r) = loadF64 w r (column name) i
printWith loop each (loadMask w name) (‵ i) (‵ r) = loadBool w r (column name) i
printWith loop each (loadWeight w)    (‵ i) (‵ r) = loadF64 w r "%weight" i
printWith loop each (loadObjNum c f)  (‵ j) (‵ r) = loadF64 one r (objColumn c f) j
printWith loop each (loadObjMask c f) (‵ j) (‵ r) = loadBool one r (objColumn c f) j
printWith loop each (foldOver w c fs Γ ws items start step out) (‵ i , bound) (‵ r) =
  loop w c fs Γ ws items start step out (names bound) r i
printWith loop each (eachObj w p n s needed u c fs Γ vs body)
                    (((‵ h , ‵ cf) , scr) , (‵ i , (‵ t , ‵ l)) , ‵ m , ‵ x , bound)
                    ((‵ hr , ‵ cr) , scr′) =
  each w p n s needed u c fs Γ vs body h cf (names scr) i t l m x (names bound) hr cr (names scr′)
printWith loop each (binIndex ax) (‵ obs) (‵ r) =
  binConsts r ax ++ˡ binLines r obs (r ++ "_n") (r ++ "_lo") (r ++ "_hi")
printWith loop each (histAccum nv nh nb) (‵ h , ‵ v , ‵ hi , ‵ b , ‵ m , ‵ w , ‵ x) (‵ r) =
  accumLines r (histShapeStr nv nh nb) h v hi b m w x
printWith loop each (histAccumBatch B nv nh nb ax) (‵ h , ‵ v , ‵ hi′ , ‵ m , ‵ w , ‵ x) (‵ r) =
  binConsts r ax
    ++ˡ laneLines r (histShapeStr nv nh nb) B B h v hi′ m w x
                  (r ++ "_n") (r ++ "_lo") (r ++ "_hi")
printWith loop each (eventAccum L nv nh nb)
          ((‵ h , (‵ y , ‵ s)) , (‵ t , ‵ l) , ‵ v , ‵ hi , ‵ b , ‵ m , ‵ w , ‵ x)
          (‵ r , (‵ yr , ‵ sr)) =
  eventLines r yr sr (histShapeStr nv nh nb) (totalStr L nv nh nb) (stampStr L nv nh nb)
             h y s t l v hi b m w x
printWith loop each (eventAccumBatch B L nv nh nb ax)
          ((‵ h , (‵ y , ‵ s)) , (‵ t , _) , ‵ v , ‵ hi , ‵ m , ‵ w , ‵ x) (‵ r , (‵ yr , ‵ sr)) =
  binConsts r ax
    ++ˡ eventLaneLines r yr sr (histShapeStr nv nh nb) (totalStr L nv nh nb)
          (stampStr L nv nh nb) B B h y s t v hi m w x (r ++ "_n") (r ++ "_lo") (r ++ "_hi")
printWith loop each (cutAccum w nv nc) (‵ h , ‵ v , ‵ k , ‵ m , ‵ c , ‵ x) (‵ r) =
  cutLines w r (cutShapeStr nv nc) h v k m c x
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
eqHEP (constF v x) (constF w y) with v ≟ʷ w | x ≟ᴰ y
... | just refl | just refl = just refl
... | _         | _         = nothing
eqHEP (constB v a) (constB w b) with v ≟ʷ w | a BoolP.≟ b
... | just refl | yes refl = just refl
... | _         | _        = nothing
eqHEP (constIdx m) (constIdx n) with m ℕP.≟ n
... | yes refl = just refl
... | no _     = nothing
eqHEP (addF v) (addF w) with v ≟ʷ w
... | just refl = just refl
... | nothing   = nothing
eqHEP (subF v) (subF w) with v ≟ʷ w
... | just refl = just refl
... | nothing   = nothing
eqHEP (mulF v) (mulF w) with v ≟ʷ w
... | just refl = just refl
... | nothing   = nothing
eqHEP (cmpGeF v) (cmpGeF w) with v ≟ʷ w
... | just refl = just refl
... | nothing   = nothing
eqHEP (cmpEqF v) (cmpEqF w) with v ≟ʷ w
... | just refl = just refl
... | nothing   = nothing
eqHEP (andI v) (andI w) with v ≟ʷ w
... | just refl = just refl
... | nothing   = nothing
eqHEP (orI v) (orI w) with v ≟ʷ w
... | just refl = just refl
... | nothing   = nothing
eqHEP (notI v) (notI w) with v ≟ʷ w
... | just refl = just refl
... | nothing   = nothing
eqHEP (selectF v) (selectF w) with v ≟ʷ w
... | just refl = just refl
... | nothing   = nothing
eqHEP (selectI v) (selectI w) with v ≟ʷ w
... | just refl = just refl
... | nothing   = nothing
eqHEP (loadWeight v) (loadWeight w) with v ≟ʷ w
... | just refl = just refl
... | nothing   = nothing
eqHEP (loadNum v a) (loadNum w b) with v ≟ʷ w | a StrP.≟ b
... | just refl | yes refl = just refl
... | _         | _        = nothing
eqHEP (loadMask v a) (loadMask w b) with v ≟ʷ w | a StrP.≟ b
... | just refl | yes refl = just refl
... | _         | _        = nothing
eqHEP (loadObjNum c f) (loadObjNum d g) with c StrP.≟ d | f StrP.≟ g
... | yes refl | yes refl = just refl
... | _        | _        = nothing
eqHEP (loadObjMask c f) (loadObjMask d g) with c StrP.≟ d | f StrP.≟ g
... | yes refl | yes refl = just refl
... | _        | _        = nothing
eqHEP (foldOver v c fs Γ us {τ = σ} i z k o) (foldOver w d gs Δ vs {τ = τ} j y l p)
  with v ≟ʷ w | c StrP.≟ d | fs ≟ᶠˢ gs | Γ ≟ˢ Δ | us ≟ᶠˢ vs | σ ≟ᵇᵗ τ
... | just refl | yes refl | yes refl | yes refl | yes refl | yes refl with i ≟ᴱˢ j
...   | nothing   = nothing
...   | just refl with z ≟ᴱˢ y
...     | nothing   = nothing
...     | just refl with k ≟ᵗ l | o ≟ᴱ p
...       | just refl | just refl = just refl
...       | _         | _         = nothing
eqHEP (foldOver v c fs Γ us i z k o) (foldOver w d gs Δ vs j y l p) | _ | _ | _ | _ | _ | _ = nothing
eqHEP (binIndex x) (binIndex y) with x ≟ˣ y
... | just refl = just refl
... | nothing   = nothing
eqHEP (histAccum v₁ h₁ b₁) (histAccum v₂ h₂ b₂)
  with v₁ ℕP.≟ v₂ | h₁ ℕP.≟ h₂ | b₁ ℕP.≟ b₂
... | yes refl | yes refl | yes refl = just refl
... | _        | _        | _        = nothing
eqHEP (histAccumBatch B₁ v₁ h₁ b₁ x) (histAccumBatch B₂ v₂ h₂ b₂ y)
  with B₁ ℕP.≟ B₂ | v₁ ℕP.≟ v₂ | h₁ ℕP.≟ h₂ | b₁ ℕP.≟ b₂ | x ≟ˣ y
... | yes refl | yes refl | yes refl | yes refl | just refl = just refl
... | _        | _        | _        | _        | _         = nothing
eqHEP (eventAccum L₁ v₁ h₁ b₁) (eventAccum L₂ v₂ h₂ b₂)
  with L₁ ℕP.≟ L₂ | v₁ ℕP.≟ v₂ | h₁ ℕP.≟ h₂ | b₁ ℕP.≟ b₂
... | yes refl | yes refl | yes refl | yes refl = just refl
... | _        | _        | _        | _        = nothing
eqHEP (eventAccumBatch B₁ L₁ v₁ h₁ b₁ x) (eventAccumBatch B₂ L₂ v₂ h₂ b₂ y)
  with B₁ ℕP.≟ B₂ | L₁ ℕP.≟ L₂ | v₁ ℕP.≟ v₂ | h₁ ℕP.≟ h₂ | b₁ ℕP.≟ b₂ | x ≟ˣ y
... | yes refl | yes refl | yes refl | yes refl | yes refl | just refl = just refl
... | _        | _        | _        | _        | _        | _         = nothing
eqHEP (cutAccum w₁ v₁ c₁) (cutAccum w₂ v₂ c₂)
  with w₁ ≟ʷ w₂ | v₁ ℕP.≟ v₂ | c₁ ℕP.≟ c₂
... | just refl | yes refl | yes refl = just refl
... | _         | _        | _        = nothing
eqHEP negLogPois negLogPois     = just refl
eqHEP negLogGauss negLogGauss   = just refl
eqHEP _ _                       = nothing

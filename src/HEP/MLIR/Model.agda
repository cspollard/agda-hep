{-# OPTIONS --without-K --safe #-}

-- A reference model of the primitives in `HEP.MLIR.Sig`: what each operation
-- of a kernel body is taken to mean.
--
-- `agda-mlir` interprets a term of the free cartesian category in any such
-- model, and proves that code generation and CSE preserve that meaning. So a
-- statement about a lowered term is a statement about the SSA code that is
-- printed. What it cannot cover is the MLIR text each operation prints as, the
-- loop around the body, and the toolchain: those are tested (`make rt-test`).
--
-- Numbers are exact (`ℚ`), tensors are functions of their indices, and columns
-- are arrays looked up by name.
module HEP.MLIR.Model where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; not; if_then_else_)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.List.Base using (List; []; _∷_; foldl; allFin) renaming (_++_ to _++ˡ_)
open import Data.Nat.Base using (ℕ; zero; suc; _≡ᵇ_; _≤_) renaming (_+_ to _+ℕ_; _*_ to _*ℕ_)
open import Data.Maybe.Base using (nothing)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _-_; _≤ᵇ_)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Nullary.Decidable.Core using (does)

open import Syntax.Ty using (Scalar; i1; f64; index; Ty; scalar; tensor; Obj)
open import HEP.DSL.Types
  using (toℚ; num; bool; val; Schema; Row; inner; vars; ⟦_⟧ᵀ; asRow; stepRow; [];
         Axis; mkAxis; Fields; ORow; _∷_; innerRow; bindRow)
open import HEP.DSL.Analysis using (Expr; Exprs)
open import HEP.Core.Algebra using (algebra; cata)
open import HEP.Backend.Eval using (binOf; evalExpr; evalExprs)
open import HEP.Core.Ragged using (range; innerFrom; objectAt; eventRow)
open import Level using (lift)
open import HEP.Category.Fold using (BinMoments; mkMoments; sumw; sumw2; sumwx)
open import HEP.Core.Reducer
  using (Counts; nPass; nFail; wPass; wFail; module Reduce; sumℚ)
open import HEP.Core.Program using (Summary; moments; counts; Site; Program; Emission; emission; run)
open import HEP.DSL.Variations using (Universe)
open import HEP.Backend.Plan
open import HEP.MLIR.Sig

-- What the kernel's arguments hold.
record Env : Set where
  field
    numCol   : String → ℕ → ℚ
    boolCol  : String → ℕ → Bool
    wgtCol   : ℕ → ℚ
    -- Collections: where each event's objects start, and one array per field.
    offCol   : String → ℕ → ℕ
    objNum   : String → String → ℕ → ℚ
    objBool  : String → String → ℕ → Bool
    -- The likelihood primitives are not modelled; any functions will do.
    nllPois  : ℚ → ℚ → ℚ
    nllGauss : ℚ → ℚ

Sc : Scalar → Set
Sc f64   = ℚ
Sc i1    = Bool
Sc index = ℕ
Sc _     = ⊤

open import Linear.Prod using (P)

V : Ty → Set
V (scalar s)   = Sc s
V (tensor S s) = P S → Sc s

open import Codegen.Correct ΣHEP V using (SetsCC)
open import Syntax.Free.Universal ΣHEP SetsCC V using (Gens; ⟦_⟧ₒ)

------------------------------------------------------------------------
-- Lanes: a value of width `w` is `lanes w` scalars
------------------------------------------------------------------------

-- The event that lane `l` of iteration `i` works on.
eventAt : (w : Width) → ℕ → Fin (lanes w) → ℕ
eventAt one       i _ = i
eventAt (batch B) i l = i *ℕ B +ℕ toℕ l

numAt : ∀ w → V (numTy w) → Fin (lanes w) → ℚ
numAt one       x _ = x
numAt (batch B) f l = f l

maskAt : ∀ w → V (maskTy w) → Fin (lanes w) → Bool
maskAt one       x _ = x
maskAt (batch B) f l = f l

nums : ∀ w → (Fin (lanes w) → ℚ) → V (numTy w)
nums one       f = f zero
nums (batch B) f = f

masks : ∀ w → (Fin (lanes w) → Bool) → V (maskTy w)
masks one       f = f zero
masks (batch B) f = f

------------------------------------------------------------------------
-- The output tensors
------------------------------------------------------------------------

-- `[variation, histogram, bin, moment]` and `[variation, cut, field]`.
HistIx : ℕ → ℕ → ℕ → Set
HistIx nv nh nb = (Fin nv × Fin nh) × (Fin nb × Fin 3)

CutIx : ℕ → ℕ → Set
CutIx nv nc = (Fin nv × Fin nc) × Fin 4

-- The entry of the moments, or of the counts, stored at an index. Raw event
-- numbers are stored as numbers, like everything else in the tensor.
momentAt : Fin 3 → BinMoments ℚ → ℚ
momentAt zero             = sumw
momentAt (suc zero)       = sumw2
momentAt (suc (suc zero)) = sumwx

count : ℕ → ℚ
count zero    = 0ℚ
count (suc n) = 1ℚ + count n

fieldAt : Fin 4 → Counts → ℚ
fieldAt zero                   c = count (nPass c)
fieldAt (suc zero)             c = count (nFail c)
fieldAt (suc (suc zero))       c = wPass c
fieldAt (suc (suc (suc zero))) c = wFail c

-- What one lane adds at one index. These mirror the printed instructions:
-- select the value or zero, then add it to the cell.
fillDelta : ∀ {nv nh nb} → ℕ → ℕ → ℕ → Bool → ℚ → ℚ → HistIx nv nh nb → ℚ
fillDelta v h b m w x ((v′ , h′) , (b′ , k)) =
  if m ∧ ((toℕ v′ ≡ᵇ v) ∧ (toℕ h′ ≡ᵇ h) ∧ (toℕ b′ ≡ᵇ b))
  then momentAt k (mkMoments w (w * w) (w * x))
  else 0ℚ

-- The four values an event adds to its cut's row.
cutField : Bool → Bool → ℚ → Fin 4 → ℚ
cutField reached cond w zero                   = if reached ∧ cond then 1ℚ else 0ℚ
cutField reached cond w (suc zero)             = if reached ∧ not cond then 1ℚ else 0ℚ
cutField reached cond w (suc (suc zero))       = if reached ∧ cond then w else 0ℚ
cutField reached cond w (suc (suc (suc zero))) = if reached ∧ not cond then w else 0ℚ

cutDelta : ∀ {nv nc} → ℕ → ℕ → Bool → Bool → ℚ → CutIx nv nc → ℚ
cutDelta v row reached cond w ((v′ , r′) , f) =
  if (toℕ v′ ≡ᵇ v) ∧ (toℕ r′ ≡ᵇ row) then cutField reached cond w f else 0ℚ

------------------------------------------------------------------------
-- The scratch: one event's total in each bin
------------------------------------------------------------------------

module Sum = Reduce sumℚ

-- A bin, `((variation, histogram), bin)`, and a lane's copy of it.
BinIx : ℕ → ℕ → ℕ → Set
BinIx nv nh nb = (Fin nv × Fin nh) × Fin nb

ScratchIx : ℕ → ℕ → ℕ → ℕ → Set
ScratchIx L nv nh nb = Fin L × BinIx nv nh nb

isBin : ∀ {nv nh nb} → ℕ → ℕ → ℕ → BinIx nv nh nb → Bool
isBin v h b ((v′ , h′) , b′) = (toℕ v′ ≡ᵇ v) ∧ (toℕ h′ ≡ᵇ h) ∧ (toℕ b′ ≡ᵇ b)

-- The total of the event stamped `t`. One with another stamp is of an earlier
-- event and counts as zero.
running : ∀ {I : Set} → ℕ → (I → ℚ) → (I → ℕ) → I → ℚ
running t y s ix = if s ix ≡ᵇ t then y ix else 0ℚ

-- What a fill of weight `w` adds to `y²`.
growth : ℚ → ℚ → ℚ
growth w y = w * (w + (y + y))

-- One fill through the scratch, in lane `ln` of the iteration stamped `t`. As
-- printed, a fill that is masked out still writes the total back, with the
-- stamp. The sum over lanes reads the one that is `ln`.
eventFill : ∀ {L nv nh nb} → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → ℚ → ℚ
          → (HistIx nv nh nb → ℚ) × ((ScratchIx L nv nh nb → ℚ) × (ScratchIx L nv nh nb → ℕ))
          → (HistIx nv nh nb → ℚ) × ((ScratchIx L nv nh nb → ℚ) × (ScratchIx L nv nh nb → ℕ))
eventFill {L} t ln v h b m w x (hist , y , s) = hist′ , y′ , s′
  where
    hist′ = λ (vh , (b′ , k)) →
      hist (vh , (b′ , k)) +
      (if m ∧ isBin v h b (vh , b′)
       then momentAt k (mkMoments w
              (Sum.reduce (λ l → if toℕ l ≡ᵇ ln then growth w (running t y s (l , (vh , b′)))
                                 else 0ℚ) (allFin L))
              (w * x))
       else 0ℚ)
    y′ = λ (l , c) →
      if (toℕ l ≡ᵇ ln) ∧ isBin v h b c
      then running t y s (l , c) + (if m then w else 0ℚ) else y (l , c)
    s′ = λ (l , c) → if (toℕ l ≡ᵇ ln) ∧ isBin v h b c then t else s (l , c)

addTensor : ∀ {I : Set} → (I → ℚ) → (I → ℚ) → I → ℚ
addTensor t d c = t c + d c

------------------------------------------------------------------------
-- Folds over the objects of an event
------------------------------------------------------------------------

-- What the items of a fold read for object `j` of event `i`.
bodyRow : Env → String → ∀ fs Γ → ℕ → ℕ → Row (inner fs Γ)
bodyRow env c fs Γ i j =
  innerFrom (λ f → Env.objNum env c f j) (λ f → Env.objBool env c f j)
            (λ x → Env.numCol env x i) (λ x → Env.boolCol env x i) fs Γ

-- The objects of event `i`.
objectsOf : Env → String → ℕ → List ℕ
objectsOf env c i = range (Env.offCol env c i) (Env.offCol env c (suc i))

vals : ∀ w τ → (Fin (lanes w) → ⟦ τ ⟧ᵀ) → V (ValTy w τ)
vals w num  = nums w
vals w bool = masks w

-- `result` of the fold over the objects of event `i`.
foldAt : Env → String → ∀ fs Γ {it st τ}
       → Exprs (inner fs Γ) it → Exprs [] st → Exprs (vars (st ++ˡ it)) st
       → Expr (vars st) τ → ℕ → ⟦ τ ⟧ᵀ
foldAt env c fs Γ items start step result i =
  evalExpr nothing
    (asRow (cata (algebra (evalExprs nothing [] start)
                          (λ s j → evalExprs nothing
                                     (stepRow s (evalExprs nothing (bodyRow env c fs Γ i j) items))
                                     step))
                 (objectsOf env c i)))
    result

------------------------------------------------------------------------
-- Cells of the two output tensors, and what an emission contributes
------------------------------------------------------------------------

data Cell (p : Plan) (n : ℕ) : Set where
  histCell : HistIx (nVarSlots p) (nHistSlots p) (nBinSlots p) → Cell p n
  cutCell  : CutIx (nVarSlots p) n → Cell p n

read : ∀ {p n} → ⟦ OutObj p n ⟧ₒ → Cell p n → ℚ
read (h , c) (histCell i) = h i
read (h , c) (cutCell i)  = c i

nonEmpty : Axis → Bool
nonEmpty (mkAxis zero    _ _) = false
nonEmpty (mkAxis (suc _) _ _) = true

-- What the fills of a histogram add to its moments by themselves: not the
-- square, if the histogram is summed per event.
perFill : Bool → BinMoments ℚ → BinMoments ℚ
perFill true  x = mkMoments (sumw x) 0ℚ (sumwx x)
perFill false x = x

-- What a fill adds to its event's total.
toTotal : Bool → BinMoments ℚ → ℚ
toTotal true  x = sumw x
toTotal false x = 0ℚ

-- The things an update can be said to add to: the cells of the outputs, and the
-- totals of the scratch.
data Part (p : Plan) (n : ℕ) : Scratch → Set where
  out   : ∀ {s} → Cell p n → Part p n s
  total : ∀ {L f} → ScratchIx L (nVarSlots p) (nHistSlots p) (nBinSlots p) → Part p n (perEvent L f)

-- The entry a square goes to.
atSquare : Fin 3 → ℚ → ℚ
atSquare (suc zero) q = q
atSquare _          _ = 0ℚ

-- The squares of the totals of one bin, over the lanes.
squares : ∀ {L nv nh nb} → (ScratchIx L nv nh nb → ℚ) → BinIx nv nh nb → ℚ
squares {L} y c = Sum.reduce (λ l → y (l , c) * y (l , c)) (allFin L)

-- What a histogram cell held before the events of iteration `t`, as far as the
-- squares of their totals go. This is what makes a fill add something that does
-- not depend on the fills before it.
settled : ∀ {p} s → ℕ → ⟦ ScratchObj p s ⟧ₒ
        → HistIx (nVarSlots p) (nHistSlots p) (nBinSlots p) → ℚ → ℚ
settled none           t _        ix             x = x
settled (perEvent L f) t (y , st) (vh , (b , k)) x =
  x - atSquare k (squares (running t y st) (vh , b))

readAt : ∀ {p n} s → ℕ → ⟦ StateObj p n s ⟧ₒ → Part p n s → ℚ
readAt s t ((h , c) , scr)      (out (histCell ix)) = settled s t scr ix (h ix)
readAt s t ((h , c) , scr)      (out (cutCell ix))  = c ix
readAt s t (o , (y , st))       (total ix)          = running t y st ix

-- No stamp is later than `t`, so the next iteration takes no total for its own.
Past : ∀ {p n} s → ℕ → ⟦ StateObj p n s ⟧ₒ → Set
Past none           t _              = ⊤
Past (perEvent L f) t (o , (y , st)) = ∀ ix → st ix ≤ t

module _ {p : Plan} {n : ℕ} (s : Scratch) (needed : (s : Summary) → Site s → Universe → Bool)
         (u : Universe) where

  -- `g` of an emission's state, if the emission is of the bin.
  atBin : (Bool → BinMoments ℚ → ℚ)
        → BinIx (nVarSlots p) (nHistSlots p) (nBinSlots p) → Emission → ℚ
  atBin g ((v , h) , b) (emission moments (path , ax) i x) =
    if needed moments (path , ax) u ∧ nonEmpty ax
         ∧ (toℕ v ≡ᵇ findVarIdx u (planVars p))
         ∧ (toℕ h ≡ᵇ findHistIdx path (planHists p))
         ∧ (toℕ b ≡ᵇ i)
    then g (marks s path) x else 0ℚ
  atBin g _ (emission counts _ _ _) = 0ℚ

  -- To a cell of the outputs.
  contribOut : Cell p n → Emission → ℚ
  contribOut (histCell (vh , (b , k))) e = atBin (λ m x → momentAt k (perFill m x)) (vh , b) e
  contribOut (cutCell ((v , j) , f)) (emission counts r i x) =
    if needed counts r u
         ∧ (toℕ v ≡ᵇ findVarIdx u (planVars p))
         ∧ (toℕ j ≡ᵇ r)
    then fieldAt f x else 0ℚ
  contribOut (cutCell _) (emission moments _ _ _) = 0ℚ

  -- To the event's total in a bin.
  contribTotal : BinIx (nVarSlots p) (nHistSlots p) (nBinSlots p) → Emission → ℚ
  contribTotal = atBin toTotal

  -- For an event in lane `ln` of the scratch.
  contrib : ℕ → Part p n s → Emission → ℚ
  contrib ln (out c)         e = contribOut c e
  contrib ln (total (l , c)) e = if toℕ l ≡ᵇ ln then contribTotal c e else 0ℚ

  adds : ℕ → Part p n s → List Emission → ℚ
  adds ln c = Sum.reduce (contrib ln c)

------------------------------------------------------------------------
-- Per-object programs
------------------------------------------------------------------------

-- Lane `l` of a value, as the value of one lane, and lanes of a tuple.
extract : ∀ w τ → ⟦ ValObj w τ ⟧ₒ → Fin (lanes w) → ⟦ ValObj one τ ⟧ₒ
extract w num  x l = numAt w x l
extract w bool x l = maskAt w x l

extractTup : ∀ w vs → ⟦ TupObjAt w vs ⟧ₒ → Fin (lanes w) → ⟦ TupObj vs ⟧ₒ
extractTup w []             x        l = lift tt
extractTup w ((_ , τ) ∷ vs) (x , xs) l = extract w τ x l , extractTup w vs xs l

asVal : ∀ τ → ⟦ ValObj one τ ⟧ₒ → ⟦ τ ⟧ᵀ
asVal num  x = x
asVal bool x = x

tupVal : ∀ fs → ⟦ TupObj fs ⟧ₒ → ORow fs
tupVal []             _        = []
tupVal ((_ , τ) ∷ fs) (x , xs) = asVal τ x ∷ tupVal fs xs

-- What the body of an `each` reads for object `j` of event `i`, given the
-- values computed for the event.
eachRow : Env → String → ∀ fs Γ {vs} → ORow vs → ℕ → ℕ → Row (inner fs (vars vs ++ˡ Γ))
eachRow env c fs Γ b i j =
  innerRow (objectAt fs (Env.objNum env c) (Env.objBool env c) j)
    (bindRow b (eventRow (λ x → Env.numCol env x i) (λ x → Env.boolCol env x i) Γ))

-- The lane of the scratch that lane `l` of an iteration uses: its own, or, for
-- code on one lane, the one it is told.
laneOf : ∀ w → ℕ → Fin (lanes w) → ℕ
laneOf one       ln _ = ln
laneOf (batch B) ln l = toℕ l

-- What an `eachObj` adds: what its body emits for every object of every lane
-- whose event got this far.
eachAdds : Env → ∀ w (p : Plan) (n : ℕ) (s : Scratch)
         → ((s : Summary) → Site s → Universe → Bool)
         → Universe → String → ∀ fs Γ vs → Program (inner fs (vars vs ++ˡ Γ))
         → ℕ → ℕ → V (maskTy w) → V (numTy w) → ⟦ TupObjAt w vs ⟧ₒ → Part p n s → ℚ
eachAdds env w p n s needed u c fs Γ vs body i ln m x b part =
  Sum.reduce
    (λ l → if maskAt w m l
           then Sum.reduce
                  (λ j → adds s needed u (laneOf w ln l) part
                           (run u (eachRow env c fs Γ (tupVal vs (extractTup w vs b l))
                                       (eventAt w i l) j)
                                (numAt w x l) body))
                  (objectsOf env c (eventAt w i l))
           else 0ℚ)
    (allFin (lanes w))

-- The state after additions `d` during the iteration stamped `t`: every part,
-- read at `t`, has gained its `d` (`HEP.MLIR.Correct.gained-reads`). The loops
-- that are printed leave a state that reads the same (`each-loops-correct`);
-- they do not restamp what they do not fill.
gain : ∀ {p n} s → ℕ → (Part p n s → ℚ) → ⟦ StateObj p n s ⟧ₒ → ⟦ StateObj p n s ⟧ₒ
gain none t d ((h , c) , scr) =
    ( (λ ix → h ix + d (out (histCell ix)))
    , (λ ix → c ix + d (out (cutCell ix))))
  , scr
gain (perEvent L f) t d ((h , c) , (y , st)) =
    ( (λ (vh , (b , k)) →
         (h (vh , (b , k)) + d (out (histCell (vh , (b , k)))))
         + (atSquare k (squares y′ (vh , b)) - atSquare k (squares (running t y st) (vh , b))))
    , (λ ix → c ix + d (out (cutCell ix))))
  , (y′ , (λ _ → t))
  where
    y′ = λ ix → running t y st ix + d (total ix)

------------------------------------------------------------------------
-- The primitives
------------------------------------------------------------------------

gens : Env → Gens
gens env (constF w d)    _           = nums w (λ _ → toℚ d)
gens env (constB w b)    _           = masks w (λ _ → b)
gens env (constIdx n)    _           = n
gens env (addF w)        (a , b)     = nums w (λ l → numAt w a l + numAt w b l)
gens env (subF w)        (a , b)     = nums w (λ l → numAt w a l - numAt w b l)
gens env (mulF w)        (a , b)     = nums w (λ l → numAt w a l * numAt w b l)
gens env (cmpGeF w)      (a , b)     = masks w (λ l → numAt w b l ≤ᵇ numAt w a l)
gens env (cmpEqF w)      (a , b)     = masks w (λ l → does (numAt w a l ℚP.≟ numAt w b l))
gens env (andI w)        (a , b)     = masks w (λ l → maskAt w a l ∧ maskAt w b l)
gens env (orI w)         (a , b)     = masks w (λ l → maskAt w a l ∨ maskAt w b l)
gens env (notI w)        a           = masks w (λ l → not (maskAt w a l))
gens env (selectF w)     (c , t , f) =
  nums w (λ l → if maskAt w c l then numAt w t l else numAt w f l)
gens env (selectI w)     (c , t , f) =
  masks w (λ l → if maskAt w c l then maskAt w t l else maskAt w f l)
gens env (loadNum w x)   i           = nums w (λ l → Env.numCol env x (eventAt w i l))
gens env (loadMask w x)  i           = masks w (λ l → Env.boolCol env x (eventAt w i l))
gens env (loadWeight w)  i           = nums w (λ l → Env.wgtCol env (eventAt w i l))
gens env (loadObjNum c f)  j         = Env.objNum env c f j
gens env (loadObjMask c f) j         = Env.objBool env c f j
gens env (foldOver w c fs Γ {τ = τ} items start step result) i =
  vals w τ (λ l → foldAt env c fs Γ items start step result (eventAt w i l))
gens env (eachObj w p n s needed u c fs Γ vs body) (σ , ((i , (t , ln)) , m , x , b)) =
  gain s t (eachAdds env w p n s needed u c fs Γ vs body i ln m x b) σ
gens env (binIndex x)    v           = binOf x v
gens env (histAccum nv nh nb) (t , v , h , b , m , w , x) =
  addTensor t (fillDelta v h b m w x)
gens env (histAccumBatch B nv nh nb ax) (t , v , h , m , w , x) =
  foldl (λ t′ l → addTensor t′ (fillDelta v h (binOf ax (x l)) (m l) (w l) (x l)))
        t (allFin B)
gens env (eventAccum L nv nh nb) (σ , ((t , ln) , v , h , b , m , w , x)) =
  eventFill t ln v h b m w x σ
gens env (eventAccumBatch B L nv nh nb ax) (σ , ((t , _) , v , h , m , w , x)) =
  foldl (λ σ′ l → eventFill t (toℕ l) v h (binOf ax (x l)) (m l) (w l) (x l) σ′)
        σ (allFin B)
gens env (cutAccum w nv nc) (t , v , row , reached , cond , wgt) =
  foldl (λ t′ l → addTensor t′ (cutDelta v row (maskAt w reached l) (maskAt w cond l) (numAt w wgt l)))
        t (allFin (lanes w))
gens env negLogPois      (o , e)     = Env.nllPois env o e
gens env negLogGauss     θ           = Env.nllGauss env θ

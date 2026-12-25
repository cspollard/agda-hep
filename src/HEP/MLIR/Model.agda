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
open import Data.List.Base using (List; []; _∷_) renaming (_++_ to _++ˡ_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≡ᵇ_; _≤_; _⊓_) renaming (_+_ to _+ℕ_; _*_ to _*ℕ_)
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
open import HEP.Semantics.Expr using (evalExpr; evalExprs)
open import HEP.Semantics.Output using (binOf)
open import HEP.Core.Ragged using (range; objectAt; eventRow)
open import Level using (lift)
open import HEP.Category.Fold using (BinMoments; mkMoments; sumw; sumw2; sumwx)
open import HEP.Core.Reducer
  using (Counts; nPass; nFail; wPass; wFail; module Reduce; sumℚ)
open import HEP.Core.Program using (Summary; moments; counts; Site; Program; Emission; emission; run)
open import HEP.DSL.Point using (Point; nominal)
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

-- What one fill adds at one index. These mirror the printed instructions:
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

-- A bin, `((variation, histogram), bin)`.
BinIx : ℕ → ℕ → ℕ → Set
BinIx nv nh nb = (Fin nv × Fin nh) × Fin nb

isBin : ∀ {nv nh nb} → ℕ → ℕ → ℕ → BinIx nv nh nb → Bool
isBin v h b ((v′ , h′) , b′) = (toℕ v′ ≡ᵇ v) ∧ (toℕ h′ ≡ᵇ h) ∧ (toℕ b′ ≡ᵇ b)

-- The total of the event stamped `t`. One with another stamp is of an earlier
-- event and counts as zero.
running : ∀ {I : Set} → ℕ → (I → ℚ) → (I → ℕ) → I → ℚ
running t y s ix = if s ix ≡ᵇ t then y ix else 0ℚ

-- What a fill of weight `w` adds to `y²`.
growth : ℚ → ℚ → ℚ
growth w y = w * (w + (y + y))

-- One fill through the scratch, in the iteration stamped `t`. As printed, a fill
-- that is masked out still writes the total back, with the stamp.
eventFill : ∀ {nv nh nb} → ℕ → ℕ → ℕ → ℕ → Bool → ℚ → ℚ
          → (HistIx nv nh nb → ℚ) × ((BinIx nv nh nb → ℚ) × (BinIx nv nh nb → ℕ))
          → (HistIx nv nh nb → ℚ) × ((BinIx nv nh nb → ℚ) × (BinIx nv nh nb → ℕ))
eventFill t v h b m w x (hist , y , s) = hist′ , y′ , s′
  where
    hist′ = λ (vh , (b′ , k)) →
      hist (vh , (b′ , k)) +
      (if m ∧ isBin v h b (vh , b′)
       then momentAt k (mkMoments w (growth w (running t y s (vh , b′))) (w * x))
       else 0ℚ)
    y′ = λ c →
      if isBin v h b c then running t y s c + (if m then w else 0ℚ) else y c
    s′ = λ c → if isBin v h b c then t else s c

addTensor : ∀ {I : Set} → (I → ℚ) → (I → ℚ) → I → ℚ
addTensor t d c = t c + d c

------------------------------------------------------------------------
-- Folds over the objects of an event
------------------------------------------------------------------------

-- The objects of event `i` in a collection that has at most `top`: the first of
-- those it owns.
objectsOf : Env → String → (top : ℕ) → ℕ → List ℕ
objectsOf env c top i = range lo (Env.offCol env c (suc i) ⊓ (lo +ℕ top))
  where lo = Env.offCol env c i

-- A value of type `τ` in the model is one.
asVal : ∀ τ → ⟦ ValObj τ ⟧ₒ → ⟦ τ ⟧ᵀ
asVal num  x = x
asVal bool x = x

ofVal : ∀ τ → ⟦ τ ⟧ᵀ → ⟦ ValObj τ ⟧ₒ
ofVal num  x = x
ofVal bool x = x

tupVal : ∀ fs → ⟦ TupObj fs ⟧ₒ → ORow fs
tupVal []             _        = []
tupVal ((_ , τ) ∷ fs) (x , xs) = asVal τ x ∷ tupVal fs xs

-- What the body of an `each`, and the items of a fold, read for object `j` of
-- event `i`, given the values bound ahead of the columns.
eachRow : Env → String → ∀ fs Γ {vs} → ORow vs → ℕ → ℕ → Row (inner fs (vars vs ++ˡ Γ))
eachRow env c fs Γ b i j =
  innerRow (objectAt fs (Env.objNum env c) (Env.objBool env c) j)
    (bindRow b (eventRow (λ x → Env.numCol env x i) (λ x → Env.boolCol env x i) Γ))

-- `result` of the fold over the objects of event `i`, given the values `b` bound
-- ahead of the columns.
foldAt : Env → String → (top : ℕ) → ∀ fs Γ ws {it st τ}
       → Exprs (inner fs (vars ws ++ˡ Γ)) it → Exprs [] st → Exprs (vars (st ++ˡ it)) st
       → Expr (vars st) τ → ORow ws → ℕ → ⟦ τ ⟧ᵀ
foldAt env c top fs Γ ws items start step result b i =
  evalExpr nominal
    (asRow (cata (algebra (evalExprs nominal [] start)
                          (λ s j → evalExprs nominal
                                     (stepRow s (evalExprs nominal (eachRow env c fs Γ b i j) items))
                                     step))
                 (objectsOf env c top i)))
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
  total : ∀ {f} → BinIx (nVarSlots p) (nHistSlots p) (nBinSlots p) → Part p n (perEvent f)

-- The entry a square goes to.
atSquare : Fin 3 → ℚ → ℚ
atSquare (suc zero) q = q
atSquare _          _ = 0ℚ

-- The square of the total of one bin.
square : ∀ {nv nh nb} → (BinIx nv nh nb → ℚ) → BinIx nv nh nb → ℚ
square y c = y c * y c

-- What a histogram cell held before the events of iteration `t`, as far as the
-- square of their total goes. This is what makes a fill add something that does
-- not depend on the fills before it.
settled : ∀ {p} s → ℕ → ⟦ ScratchObj p s ⟧ₒ
        → HistIx (nVarSlots p) (nHistSlots p) (nBinSlots p) → ℚ → ℚ
settled none           t _        ix             x = x
settled (perEvent f) t (y , st) (vh , (b , k)) x =
  x - atSquare k (square (running t y st) (vh , b))

readAt : ∀ {p n} s → ℕ → ⟦ StateObj p n s ⟧ₒ → Part p n s → ℚ
readAt s t ((h , c) , scr)      (out (histCell ix)) = settled s t scr ix (h ix)
readAt s t ((h , c) , scr)      (out (cutCell ix))  = c ix
readAt s t (o , (y , st))       (total ix)          = running t y st ix

-- No stamp is later than `t`, so the next iteration takes no total for its own.
Past : ∀ {p n} s → ℕ → ⟦ StateObj p n s ⟧ₒ → Set
Past none           t _              = ⊤
Past (perEvent f) t (o , (y , st)) = ∀ ix → st ix ≤ t

module _ {p : Plan} {n : ℕ} (s : Scratch) (needed : (s : Summary) → Site s → Point → Bool)
         (u : Point) where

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

  contrib : Part p n s → Emission → ℚ
  contrib (out c)   e = contribOut c e
  contrib (total c) e = contribTotal c e

  adds : Part p n s → List Emission → ℚ
  adds c = Sum.reduce (contrib c)

------------------------------------------------------------------------
-- Per-object programs
------------------------------------------------------------------------

-- What an `eachObj` adds: what its body emits for every object of the event, if
-- the event got this far.
eachAdds : Env → (p : Plan) (n : ℕ) (s : Scratch)
         → ((s : Summary) → Site s → Point → Bool)
         → Point → String → (top : ℕ) → ∀ fs Γ vs → Program (inner fs (vars vs ++ˡ Γ))
         → ℕ → Bool → ℚ → ⟦ TupObj vs ⟧ₒ → Part p n s → ℚ
eachAdds env p n s needed u c top fs Γ vs body i m x b part =
  if m
  then Sum.reduce
         (λ j → adds s needed u part (run u (eachRow env c fs Γ (tupVal vs b) i j) x body))
         (objectsOf env c top i)
  else 0ℚ

-- The state after additions `d` during the iteration stamped `t`: every part,
-- read at `t`, has gained its `d` (`HEP.MLIR.Correct.gained-reads`). The loops
-- that are printed leave a state that reads the same (`each-loops-correct`);
-- they do not restamp what they do not fill.
gain : ∀ {p n} s → ℕ → (Part p n s → ℚ) → ⟦ StateObj p n s ⟧ₒ → ⟦ StateObj p n s ⟧ₒ
gain none t d ((h , c) , scr) =
    ( (λ ix → h ix + d (out (histCell ix)))
    , (λ ix → c ix + d (out (cutCell ix))))
  , scr
gain (perEvent f) t d ((h , c) , (y , st)) =
    ( (λ (vh , (b , k)) →
         (h (vh , (b , k)) + d (out (histCell (vh , (b , k)))))
         + (atSquare k (square y′ (vh , b)) - atSquare k (square (running t y st) (vh , b))))
    , (λ ix → c ix + d (out (cutCell ix))))
  , (y′ , (λ _ → t))
  where
    y′ = λ ix → running t y st ix + d (total ix)

------------------------------------------------------------------------
-- The primitives
------------------------------------------------------------------------

gens : Env → Gens
gens env (constF d)      _           = toℚ d
gens env (constB b)      _           = b
gens env (constIdx n)    _           = n
gens env addF            (a , b)     = a + b
gens env subF            (a , b)     = a - b
gens env mulF            (a , b)     = a * b
gens env cmpGeF          (a , b)     = b ≤ᵇ a
gens env cmpEqF          (a , b)     = does (a ℚP.≟ b)
gens env andI            (a , b)     = a ∧ b
gens env orI             (a , b)     = a ∨ b
gens env notI            a           = not a
gens env selectF         (c , t , f) = if c then t else f
gens env selectI         (c , t , f) = if c then t else f
gens env (loadNum x)     i           = Env.numCol env x i
gens env (loadMask x)    i           = Env.boolCol env x i
gens env loadWeight      i           = Env.wgtCol env i
gens env (loadObjNum c f)  j         = Env.objNum env c f j
gens env (loadObjMask c f) j         = Env.objBool env c f j
gens env (foldOver c top fs Γ ws {τ = τ} items start step result) (i , b) =
  ofVal τ (foldAt env c top fs Γ ws items start step result (tupVal ws b) i)
gens env (eachObj p n s needed u c top fs Γ vs body) (σ , ((i , t) , m , x , b)) =
  gain s t (eachAdds env p n s needed u c top fs Γ vs body i m x b) σ
gens env (binIndex x)    v           = binOf x v
gens env (histAccum nv nh nb) (t , v , h , b , m , w , x) =
  addTensor t (fillDelta v h b m w x)
gens env (eventAccum nv nh nb) (σ , (t , v , h , b , m , w , x)) =
  eventFill t v h b m w x σ
gens env (cutAccum nv nc) (t , v , row , reached , cond , wgt) =
  addTensor t (cutDelta v row reached cond wgt)
gens env negLogPois      (o , e)     = Env.nllPois env o e
gens env negLogGauss     θ           = Env.nllGauss env θ

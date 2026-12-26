{-# OPTIONS --without-K --safe #-}

-- Analyses with any outputs as terms on `HEP.MLIR.Trial.Sig`, by one traversal
-- of the event for each point (on trial: `docs/roadmap.md`).
--
-- Every output is a written one (`asWritten`), histograms and cutflow rows
-- too. An output is a flat range of cells of one buffer. The way its sums are
-- kept until the event ends is chosen from the syntax
-- (`HEP.Backend.Accumulation`):
--
--   * in the state that loops carry, for `carried`;
--   * in a scratch, for `scanned` and `slotted`. It is zero before and after
--     each point, so all points share it;
--   * in lists of cells and weights with a carried counter, for `paired`.
--
-- A collection has at most as many objects as the schema says: of an event with
-- more, the first ones in the order of the input are its objects, in folds and in
-- loops alike (`range`). So what is lowered is the meaning of the analysis on the
-- event truncated (`HEP.DSL.Types.truncate`), and each site keeps at most as many
-- values as it has slots.
--
-- A lowered analysis is a map `I × S → S`, with `I` what has been computed on
-- the way (the event's index, bound values, the object's index) and `S` that
-- state with the buffers.
module HEP.MLIR.Trial.Lower where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≡ᵇ_)
open import Data.Bool.Base using (Bool; true; false; _∧_; not; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; [_]; map; foldr; length; filterᵇ; deduplicateᵇ; upTo; zip) renaming (_++_ to _++ˡ_)
open import Data.Maybe.Base using (Maybe; just; nothing; is-just)
open import Data.Product.Base using (_,_; proj₁; proj₂) renaming (_×_ to _×ᵖ_)
open import Data.String.Base using (String)

open import Syntax.Ty using (Obj; 𝟙; Scalar; i1; f64; index; scalar; ‵_) renaming (_×_ to _×ₒ_)

open import HEP.DSL.Types hiding (objects)
open import HEP.DSL.Expr using (Expr; Exprs; col; lit; litB; add; mul; ge; eqN; andB; orB; notB; ite; varied; fold; done; _≔_⨾_)
open import HEP.DSL.Analysis using (Analysis; empty; _∥_; module FreeAnalyses)
open import HEP.DSL.Arrow using (valuesOf; columnsOf)
open import HEP.DSL.Dependence using (sameHist; reaches; selects)
open import HEP.DSL.Generators
open import HEP.DSL.Output using (Written; Outputˢ; foldᵒ; nums; Cells; inOne; inBins; _×ᶜ_; asWritten; histʷ; tallyʷ)
open import HEP.DSL.Point using (Point; active; nominal)
open import HEP.DSL.Rename using (Ren; ren; source)
open import HEP.DSL.Sites using (cutSites)
open import HEP.DSL.Variations using (universes)
open import HEP.Backend.Accumulation
open import HEP.Backend.Plan
open import HEP.Semantics.Written using (size)
open import HEP.MLIR.Sig
  using (ΣHEP; F64; I1; IDX; ValObj; TupObj; constF; constB; constIdx; addF; mulF; cmpGeF
        ; cmpEqF; andI; orI; notI; selectF; selectI; loadNum; loadMask; loadWeight
        ; loadObjNum; loadObjMask; binIndex)
open import HEP.MLIR.Trial.Sig hiding (add)
open import HEP.MLIR.Trial.Sig using () renaming (add to addᶜ)

open FreeAnalyses using (leaf; act)
open Written

private variable
  Γ Δ : Schema
  I J X S : Obj
  τ   : BTy
  s   : Scalar

------------------------------------------------------------------------
-- Expressions
------------------------------------------------------------------------

prim : ∀ {A B} → ΣHEP A B → A ⇒ B
prim g = gen (old g)

two : ∀ {A B C} → ΣHEP (A ×ₒ B) C → I ⇒ A → I ⇒ B → I ⇒ C
two g a b = prim g ∘ ⟨ a , b ⟩

idx : ℕ → I ⇒ IDX
idx n = prim (constIdx n) ∘ !

-- An index moved by a number that is known.
infixl 5 _+ᵢ_

_+ᵢ_ : I ⇒ IDX → ℕ → I ⇒ IDX
i +ᵢ zero  = i
i +ᵢ suc n = gen addI ∘ ⟨ i , idx (suc n) ⟩

pick : ∀ τ → I ⇒ I1 → I ⇒ ValObj τ → I ⇒ ValObj τ → I ⇒ ValObj τ
pick num  c a b = prim selectF ∘ ⟨ c , ⟨ a , b ⟩ ⟩
pick bool c a b = prim selectI ∘ ⟨ c , ⟨ a , b ⟩ ⟩

component : ∀ {fs} → Ref (vars fs) (val τ) → TupObj fs ⇒ ValObj τ
component {fs = _ ∷ _} here      = π₁
component {fs = _ ∷ _} (there r) = component r ∘ π₂

-- How the columns of `Γ` are read from `I`.
record Scope (Γ : Schema) (I : Obj) : Set where
  field
    read  : ∀ {τ} → Ref Γ (val τ) → I ⇒ ValObj τ
    -- The collection of the input that is meant, and the most objects it has.
    coll  : ∀ {m fs} → Ref Γ (objs m fs) → String ×ᵖ ℕ
    event : I ⇒ IDX

open Scope

_under_ : Scope Γ I → J ⇒ I → Scope Γ J
σ under k = record { read = λ r → read σ r ∘ k ; coll = coll σ ; event = event σ ∘ k }

moved : Ren Γ Δ → Scope Γ I → Scope Δ I
moved ρ σ = record { read = λ r → read σ (ren ρ r) ; coll = λ r → coll σ (source (ren ρ r)) ; event = event σ }

-- The columns of an event.
columns : Scope Γ IDX
columns = record
  { read  = λ { {num} r → prim (loadNum (refName r)) ; {bool} r → prim (loadMask (refName r)) }
  ; coll  = λ { {m} r → refName r , m }
  ; event = id }

-- The columns of a scope with more columns ahead. The readers are apart from
-- the scopes they make, so that they can be reasoned about
-- (`HEP.MLIR.Trial.Scopes`).
readBound : ∀ us → I ⇒ TupObj us → (∀ {τ} → Ref Γ (val τ) → I ⇒ ValObj τ)
          → ∀ {τ} → Ref (vars us ++ˡ Γ) (val τ) → I ⇒ ValObj τ
readBound []       v rest r         = rest r
readBound (_ ∷ us) v rest here      = π₁ ∘ v
readBound (_ ∷ us) v rest (there r) = readBound us (π₂ ∘ v) rest r

collBound : ∀ us → (∀ {m fs} → Ref Γ (objs m fs) → String ×ᵖ ℕ)
          → ∀ {m fs} → Ref (vars us ++ˡ Γ) (objs m fs) → String ×ᵖ ℕ
collBound []       rest r         = rest r
collBound (_ ∷ us) rest (there r) = collBound us rest r

-- Values computed already, ahead of the columns.
binding : ∀ vs → I ⇒ TupObj vs → Scope Γ I → Scope (vars vs ++ˡ Γ) I
binding vs v σ = record
  { read = readBound vs v (read σ) ; coll = collBound vs (coll σ) ; event = event σ }

readEvent : ∀ Γ → (∀ {τ} → Ref Γ (val τ) → I ⇒ ValObj τ)
          → ∀ {τ} → Ref (scalars Γ) (val τ) → I ⇒ ValObj τ
readEvent (column _ (val _) ∷ Γ)    f here      = f here
readEvent (column _ (val _) ∷ Γ)    f (there r) = readEvent Γ (λ x → f (there x)) r
readEvent (column _ (objs _ _) ∷ Γ) f r         = readEvent Γ (λ x → f (there x)) r

loadField : ∀ τ → String → String → I ⇒ IDX → I ⇒ ValObj τ
loadField num  c f j = prim (loadObjNum c f) ∘ j
loadField bool c f j = prim (loadObjMask c f) ∘ j

readObject : ∀ fs → String → I ⇒ IDX → (∀ {τ} → Ref Γ (val τ) → I ⇒ ValObj τ)
           → ∀ {τ} → Ref (inner fs Γ) (val τ) → I ⇒ ValObj τ
readObject []             c j rest r         = readEvent _ rest r
readObject ((n , τ) ∷ fs) c j rest here      = loadField τ c n j
readObject (_ ∷ fs)       c j rest (there r) = readObject fs c j rest r

-- The fields of the object at the index `j` of collection `c`.
object : ∀ fs → String → I ⇒ IDX → Scope Γ I → Scope (inner fs Γ) I
object fs c j σ = record
  { read = readObject fs c j (read σ) ; coll = λ r → ⊥-elim (noColls fs r) ; event = event σ }

-- Values alone.
values : ∀ vs → I ⇒ TupObj vs → Scope (vars vs) I
values vs v = record
  { read = λ r → component r ∘ v ; coll = λ r → ⊥-elim (noCollsV vs r) ; event = idx 0 }

joined : ∀ fs {gs} → I ⇒ TupObj fs → I ⇒ TupObj gs → I ⇒ TupObj (fs ++ˡ gs)
joined []       v w = w
joined (_ ∷ fs) v w = ⟨ π₁ ∘ v , joined fs (π₂ ∘ v) w ⟩

-- The objects of the event, as a range of indices: the first `m` it owns.
range : String ×ᵖ ℕ → I ⇒ IDX → I ⇒ (IDX ×ₒ IDX)
range (c , m) i =
  ⟨ first , gen minI ∘ ⟨ gen (offset c) ∘ (i +ᵢ 1) , gen addI ∘ ⟨ first , idx m ⟩ ⟩ ⟩
  where first = gen (offset c) ∘ i

module _ (u : Point) where
  mutual
    expr : Scope Γ I → Expr Γ τ → I ⇒ ValObj τ
    expr σ (col r)     = read σ r
    expr σ (lit d)     = prim (constF d) ∘ !
    expr σ (litB b)    = prim (constB b) ∘ !
    expr σ (add a b)   = two addF (expr σ a) (expr σ b)
    expr σ (mul a b)   = two mulF (expr σ a) (expr σ b)
    expr σ (ge a b)    = two cmpGeF (expr σ a) (expr σ b)
    expr σ (eqN a b)   = two cmpEqF (expr σ a) (expr σ b)
    expr σ (andB a b)  = two andI (expr σ a) (expr σ b)
    expr σ (orB a b)   = two orI (expr σ a) (expr σ b)
    expr σ (notB a)    = prim notI ∘ expr σ a
    expr σ (ite c a b) = pick _ (expr σ c) (expr σ a) (expr σ b)
    expr σ (varied p s a b) = if active u p s then expr σ b else expr σ a
    -- A fold is a loop whose state is that of the fold.
    expr {I = I} σ (fold {fs} {it} {st} c items start step result) =
      expr (values st id) result
        ∘ gen (loop turn)
        ∘ ⟨ range (coll σ c) (event σ) , ⟨ id , exprs (values [] !) start ⟩ ⟩
      where
        turn : ((I ×ₒ IDX) ×ₒ TupObj st) ⇒ TupObj st
        turn = exprs (values (st ++ˡ it) id) step ∘ joined st π₂ (exprs onObject items ∘ π₁)
          where
            onObject : Scope (inner fs _) (I ×ₒ IDX)
            onObject = object fs (proj₁ (coll σ c)) π₂ (σ under π₁)

    exprs : ∀ {fs} → Scope Γ I → Exprs Γ fs → I ⇒ TupObj fs
    exprs σ done         = !
    exprs σ (_ ≔ e ⨾ es) = ⟨ expr σ e , exprs σ es ⟩

------------------------------------------------------------------------
-- The parts of a written output
------------------------------------------------------------------------

-- The inputs `θ` of an output, from place `k` on.
readInput : ∀ fs → ℕ → Ref (vars fs) (val τ) → I ⇒ ValObj τ
readInput ((_ , num)  ∷ fs) k here      = gen (input k) ∘ !
readInput ((_ , bool) ∷ fs) k here      =
  prim notI ∘ two cmpEqF (gen (input k) ∘ !) (prim (constF (natD 0)) ∘ !)
readInput (_ ∷ fs)          k (there r) = readInput fs (suc k) r

given : ∀ fs → ℕ → Scope (vars fs) I
given fs k = record { read = readInput fs k ; coll = λ r → ⊥-elim (noCollsV fs r) ; event = idx 0 }

module _ {ys} (W : Written ys) (θ : ℕ) where

  -- What a value of weight `w` adds to the sums, and its cell.
  eachₖ : I ⇒ F64 → I ⇒ TupObj ys → I ⇒ TupObj (nums (sums W))
  eachₖ w y = exprs nominal (binding (("w" , num) ∷ ys) ⟨ w , y ⟩ (given (inputs W) θ)) (each W)

  endₖ : I ⇒ TupObj (nums (sums W)) → I ⇒ TupObj (nums (keeps W))
  endₖ t = exprs nominal (binding (nums (sums W)) id (given (inputs W) θ)) (end W) ∘ t

cellₖ : ∀ {ys} → Cells ys → I ⇒ TupObj ys → I ⇒ IDX
cellₖ inOne        y = idx 0
cellₖ (inBins x e) y = prim (binIndex x) ∘ expr nominal (values _ y) e
cellₖ (c ×ᶜ d)     y = gen addI ∘ ⟨ gen mulI ∘ ⟨ cellₖ c y , idx (size d) ⟩ , cellₖ d y ⟩

------------------------------------------------------------------------
-- Tuples of numbers, and runs of cells
------------------------------------------------------------------------

Tup : Scalar → ℕ → Obj
Tup s zero    = 𝟙
Tup s (suc n) = (‵ scalar s) ×ₒ Tup s n

-- Component `i`, or `d` past the end; and with it replaced.
nth : ∀ n → ℕ → I ⇒ ‵ scalar s → I ⇒ Tup s n → I ⇒ ‵ scalar s
nth zero    i       d t = d
nth (suc n) zero    d t = π₁ ∘ t
nth (suc n) (suc i) d t = nth n i d (π₂ ∘ t)

put : ∀ n → ℕ → I ⇒ ‵ scalar s → I ⇒ Tup s n → I ⇒ Tup s n
put zero    i       x t = t
put (suc n) zero    x t = ⟨ x , π₂ ∘ t ⟩
put (suc n) (suc i) x t = ⟨ π₁ ∘ t , put n i x (π₂ ∘ t) ⟩

constant : ∀ n → I ⇒ ‵ scalar s → I ⇒ Tup s n
constant zero    x = !
constant (suc n) x = ⟨ x , constant n x ⟩

numbers : ∀ ks → I ⇒ TupObj (nums ks) → List (I ⇒ F64)
numbers []       t = []
numbers (_ ∷ ks) t = π₁ ∘ t ∷ numbers ks (π₂ ∘ t)

tuple : ∀ ks → (ℕ → I ⇒ F64) → I ⇒ TupObj (nums ks)
tuple []       f = !
tuple (_ ∷ ks) f = ⟨ f 0 , tuple ks (λ i → f (suc i)) ⟩

zeroF : I ⇒ F64
zeroF = prim (constF (natD 0)) ∘ !

-- Add numbers to the cells from `i` on; set `k` of them to zero.
addAt : ∀ n → ℕ → I ⇒ IDX → List (I ⇒ F64) → I ⇒ Array n f64 → I ⇒ Array n f64
addAt n k i []       t = t
addAt n k i (x ∷ xs) t = addAt n (suc k) i xs (gen (addᶜ n) ∘ ⟨ t , ⟨ i +ᵢ k , x ⟩ ⟩)

clearAt : ∀ n → ℕ → I ⇒ IDX → I ⇒ Array n f64 → I ⇒ Array n f64
clearAt n zero    i t = t
clearAt n (suc k) i t = clearAt n k i (gen (set n f64) ∘ ⟨ t , ⟨ i +ᵢ k , zeroF ⟩ ⟩)

times : ℕ → I ⇒ IDX → I ⇒ IDX
times k i = gen mulI ∘ ⟨ i , idx k ⟩

-- The state changed if `c`, by a term that reads `x`.
provided : I ⇒ I1 → I ⇒ X → (X ×ₒ S) ⇒ S → I ⇒ S → I ⇒ S
provided c x b s = gen (when b) ∘ ⟨ c , ⟨ x , s ⟩ ⟩

------------------------------------------------------------------------
-- Where everything is
------------------------------------------------------------------------

record Slot : Set where
  field
    kind        : Kindᵒ
    place label : String
    {fields}    : Fields
    what        : Written fields
    how         : Way
    -- Its cells in the output at nominal, and the step to the next point.
    from span   : ℕ
    -- Its inputs, its cells in the scratch, the sums it carries, and its pairs and counter.
    θ₀ scratch₀ sums₀ pairs₀ counter₀ : ℕ

open Slot

path : Slot → String
path o = joinPath (place o) (label o)

-- How many there are of each, over all slots.
record Sizes : Set where
  field
    outs scratches carries pairs counters : ℕ

open Sizes

-- The outputs of an analysis: histograms, cutflow rows, written outputs, each
-- laid out point after point. The first two are laid out as by
-- `HEP.MLIR.LowerAnalysis`.
module Layout {Γ} (a : Analysis Γ) where
  private
    p = planOf a
    v = nVarSlots p
    h = nHistSlots p
    b = nBinSlots p
    c = length (cutSites "" a)

  record Found : Set where
    constructor found
    field
      {fieldsᶠ} : Fields
      at        : String
      out       : Written fieldsᶠ

  -- The written outputs, by path.
  folds : ∀ {Γ} → String → Analysis Γ → List Found
  folds q empty     = []
  folds q (a ∥ b)   = folds q a ++ˡ folds q b
  folds q (leaf (observeᵍ n (foldᵒ W) _)) = [ found (joinPath q n) W ]
  folds q (leaf _)  = []
  folds q (act g a) = folds (belowᵍ q g) a

  written′ : List Found
  written′ = deduplicateᵇ (λ x y → sameHist (Found.at x) (Found.at y)) (folds "" a)

  cellsOf : Found → ℕ
  cellsOf (found _ W) = size (cells W) * length (keeps W)

  Σcells : List Found → ℕ
  Σcells = foldr (λ x n → cellsOf x + n) 0

  outsᶠ : ℕ
  outsᶠ = v * (h * (b * 3)) + v * (c * 4) + v * Σcells written′

  -- One more slot, after those counted in the sizes.
  place′ : ∀ {ys} → Kindᵒ → String → String → Written ys → (from span θ : ℕ)
         → Sizes ×ᵖ List Slot → Sizes ×ᵖ List Slot
  place′ k q n W f s θ (z , os) =
    record z
      { scratches = scratches z + summed w
      ; carries   = carries z + (if isCarried w then length (sums W) else 0)
      ; pairs     = pairs z + (if isPaired w then valuesAtMost (joinPath q n) "" a else 0)
      ; counters  = counters z + (if isPaired w then 1 else 0) }
    , record
      { kind = k ; place = q ; label = n ; what = W
      ; how = w
      ; from = f ; span = s ; θ₀ = θ
      ; scratch₀ = scratches z ; sums₀ = carries z
      ; pairs₀ = pairs z ; counter₀ = counters z } ∷ os
    where
      w = way k (joinPath q n) (size (cells W)) a

      isCarried : Way → Bool
      isCarried carried = true
      isCarried _       = false

      isPaired : Way → Bool
      isPaired paired = true
      isPaired _      = false

      -- The cells it has in the scratch.
      summed : Way → ℕ
      summed scanned = size (cells W) * length (sums W)
      summed slotted = size (cells W) * length (sums W)
      summed _       = 0

  slots : Sizes ×ᵖ List Slot
  slots = hs 0 (planHists p) (rs 0 (cutSites "" a) (ws 0 0 written′
            (record { outs = outsᶠ ; scratches = 0 ; carries = 0 ; pairs = 0 ; counters = 0 } , [])))
    where
      hs : ℕ → List (String ×ᵖ Axis) → Sizes ×ᵖ List Slot → Sizes ×ᵖ List Slot
      hs i []             z = z
      hs i ((n , x) ∷ xs) z =
        place′ binsᵏ "" n (histʷ x) (i * (b * 3)) (h * (b * 3)) 0 (hs (suc i) xs z)

      rs : ℕ → List (String ×ᵖ String) → Sizes ×ᵖ List Slot → Sizes ×ᵖ List Slot
      rs i []             z = z
      rs i ((q , n) ∷ xs) z =
        place′ rowᵏ q n tallyʷ (v * (h * (b * 3)) + i * 4) (c * 4) 0 (rs (suc i) xs z)

      ws : ℕ → ℕ → List Found → Sizes ×ᵖ List Slot → Sizes ×ᵖ List Slot
      ws i θ []                  z = z
      ws i θ (x@(found q W) ∷ xs) z =
        place′ foldᵏ "" q W (v * (h * (b * 3)) + v * (c * 4) + i) (Σcells written′) θ
          (ws (i + cellsOf x) (θ + length (inputs W)) xs z)

------------------------------------------------------------------------
-- One point
------------------------------------------------------------------------

-- `n` counts the sites whose output is `slotted`, and `slots` their slots, over
-- all points; `live` are the outputs to compute.
module AtPoint (z : Sizes) (slots n : ℕ) (u : Point) (vᵘ : ℕ) (live : List Slot) where

  private
    N = carries z

  -- The buffers: output, scratch, slots, and pairs (cells and weights).
  Buffers Locals State : Obj
  Buffers = ((Array (outs z) f64 ×ₒ Array (scratches z) f64) ×ₒ Array slots index)
              ×ₒ (Array (pairs z) index ×ₒ Array (pairs z) f64)
  -- The sums carried, the counters of paired outputs, and for each site with
  -- slots, how many of them to visit and, for a site in no loop, whether its
  -- one slot is and the cell in it, which need no buffer.
  Locals  = Tup f64 N ×ₒ (Tup index (counters z) ×ₒ (Tup index n ×ₒ (Tup i1 n ×ₒ Tup index n)))
  State   = Locals ×ₒ Buffers

  private
    record Parts (I : Obj) : Set where
      constructor parts
      field
        carried′ : I ⇒ Tup f64 N
        counts   : I ⇒ Tup index (counters z)
        used     : I ⇒ Tup index n
        marks    : I ⇒ Tup i1 n
        marked   : I ⇒ Tup index n
        out      : I ⇒ Array (outs z) f64
        scratch  : I ⇒ Array (scratches z) f64
        cellsᵃ   : I ⇒ Array slots index
        pcells   : I ⇒ Array (pairs z) index
        pweights : I ⇒ Array (pairs z) f64

    open Parts

    split : I ⇒ State → Parts I
    split s = record
      { carried′ = π₁ ∘ π₁ ∘ s
      ; counts   = π₁ ∘ π₂ ∘ π₁ ∘ s
      ; used     = π₁ ∘ π₂ ∘ π₂ ∘ π₁ ∘ s
      ; marks    = π₁ ∘ π₂ ∘ π₂ ∘ π₂ ∘ π₁ ∘ s
      ; marked   = π₂ ∘ π₂ ∘ π₂ ∘ π₂ ∘ π₁ ∘ s
      ; out      = π₁ ∘ π₁ ∘ π₁ ∘ π₂ ∘ s
      ; scratch  = π₂ ∘ π₁ ∘ π₁ ∘ π₂ ∘ s
      ; cellsᵃ   = π₂ ∘ π₁ ∘ π₂ ∘ s
      ; pcells   = π₁ ∘ π₂ ∘ π₂ ∘ s
      ; pweights = π₂ ∘ π₂ ∘ π₂ ∘ s }

    join : Parts I → I ⇒ State
    join p =
      ⟨ ⟨ carried′ p , ⟨ counts p , ⟨ used p , ⟨ marks p , marked p ⟩ ⟩ ⟩ ⟩
      , ⟨ ⟨ ⟨ out p , scratch p ⟩ , cellsᵃ p ⟩ , ⟨ pcells p , pweights p ⟩ ⟩ ⟩

  find : Kindᵒ → String → String → Maybe Slot
  find k q l = go live
    where
      go : List Slot → Maybe Slot
      go []       = nothing
      go (o ∷ os) =
        if sameKind k (kind o) ∧ sameHist (place o) (if sameKind k rowᵏ then q else "")
             ∧ sameHist (label o) (if sameKind k rowᵏ then l else joinPath q l)
        then just o else go os

  slotˡ : ∀ {ys} → String → Outputˢ ys → String → Maybe Slot
  slotˡ q o l = find (kindᵒ o) q l

  alive : String → Analysis Γ → Bool
  alive q empty     = false
  alive q (a ∥ b)   = if alive q a then true else alive q b
  alive q (leaf (observeᵍ l o _)) = is-just (slotˡ q o l)
  alive q (act g a) = alive (belowᵍ q g) a

  isSlotted : Way → Bool
  isSlotted slotted = true
  isSlotted _       = false

  -- The sites with slots, in the order of the walk: the output of each, and how
  -- many slots it has, the product `b` of the bounds of the loops around it.
  sites : ℕ → String → Analysis Γ → List (Slot ×ᵖ ℕ)
  sites b q empty     = []
  sites b q (a₁ ∥ a₂) = sites b q a₁ ++ˡ sites b q a₂
  sites b q (leaf (observeᵍ l o _)) with slotˡ q o l
  ... | nothing = []
  ... | just o  = if isSlotted (how o) then [ o , b ] else []
  sites b q (act g a) = sites (b * boundᵍ g) (belowᵍ q g) a

  width : List (Slot ×ᵖ ℕ) → ℕ
  width = foldr (λ s n → proj₂ s + n) 0

  -- Where the cells of `o` start at this point.
  base : Slot → ℕ
  base o = from o + vᵘ * span o

  -- Where the walk is: the number of the next site with slots, its first slot,
  -- how many it has, the bound of the loops around it, and which turn of them
  -- this is.
  record Place (I : Obj) : Set where
    field
      site slot₀ rows : ℕ
      turn            : I ⇒ IDX

  open Place

  passed : List (Slot ×ᵖ ℕ) → Place I → Place I
  passed ss k = record k { site = site k + length ss ; slot₀ = slot₀ k + width ss }

  inside : J ⇒ I → Place I → Place J
  inside f k = record { site = site k ; slot₀ = slot₀ k ; rows = rows k ; turn = turn k ∘ f }

  -- Keep `y`, of weight `w`, if `c`, by the way of the output.
  keep : ∀ {ys} → Written ys → Slot → Place I
       → I ⇒ I1 → I ⇒ F64 → I ⇒ TupObj ys → I ⇒ State → I ⇒ State
  keep {I = I} W o k c w y s = go (how o)
    where
      p  = split s
      K  = length (sums W)
      i  = cellₖ (cells W) y
      xs = eachₖ W (θ₀ o) w y

      -- The sums, and the place of the cell in the scratch, for a conditional.
      Sums : Obj
      Sums = IDX ×ₒ TupObj (nums (sums W))

      inScratch : I ⇒ Array (scratches z) f64 → I ⇒ Array (scratches z) f64
      inScratch = provided c ⟨ times K i +ᵢ scratch₀ o , xs ⟩
        (addAt _ 0 (π₁ ∘ π₁) (numbers (sums W) (π₂ ∘ π₁)) π₂)

      go : Way → I ⇒ State
      go direct = join (record p { out =
        provided c ⟨ times (length (keeps W)) i +ᵢ base o , endₖ W (θ₀ o) xs ⟩
          (addAt _ 0 (π₁ ∘ π₁) (numbers (keeps W) (π₂ ∘ π₁)) π₂) (out p) })
      go carried = join (record p { carried′ =
        provided c xs (adds (sums₀ o) (numbers (sums W) π₁)) (carried′ p) })
        where
          -- One after the other: `put` reads the tuple many times.
          adds : ℕ → List ((X ×ₒ Tup f64 N) ⇒ F64) → (X ×ₒ Tup f64 N) ⇒ Tup f64 N
          adds j []       = π₂
          adds j (x ∷ xs) = adds (suc j) xs ∘ ⟨ π₁ , put N j (two addF (nth N j zeroF π₂) x) π₂ ⟩
      go scanned = join (record p { scratch = inScratch (scratch p) })
      go slotted = join (if rows k ≡ᵇ 1
        then record p
          { scratch = inScratch (scratch p)
          ; marks   = put n (site k) c (marks p)
          ; marked  = put n (site k) i (marked p) }
        -- The cell goes in the slot of this turn, also if nothing is kept there.
        -- The slots to visit are those up to the last turn that kept a value: one
        -- between them that kept none has a cell that is zero, or is due anyway.
        else record p
          { scratch = inScratch (scratch p)
          ; used    = put n (site k)
              (provided c (turn k) (π₁ +ᵢ 1) (nth n (site k) (idx 0) (used p))) (used p)
          ; cellsᵃ  = gen (set _ index) ∘ ⟨ cellsᵃ p , ⟨ turn k +ᵢ slot₀ k , i ⟩ ⟩ })
      go paired = provided c ⟨ i , ⟨ proj₁ (pairVals (sums W) xs) , proj₂ (pairVals (sums W) xs) ⟩ ⟩
                    body s
        where
          pairVals : ∀ ks → I ⇒ TupObj (nums ks) → (I ⇒ F64) ×ᵖ (I ⇒ F64)
          pairVals (_ ∷ _ ∷ []) t = (π₁ ∘ t) , (π₁ ∘ π₂ ∘ t)
          pairVals _ _ = zeroF , zeroF

          Arg : Obj
          Arg = IDX ×ₒ (F64 ×ₒ F64)

          -- Read `(i, (pcells, pweights))` in the loop over earlier values `q < count`.
          LoopRead : Obj
          LoopRead = IDX ×ₒ (Array (pairs z) index ×ₒ Array (pairs z) f64)

          pairSum : ((LoopRead ×ₒ IDX) ×ₒ F64) ⇒ F64
          pairSum = two addF π₂ (pick num same wQ zeroF)
            where
              idxQ = (π₂ ∘ π₁) +ᵢ pairs₀ o
              cQ   = gen (get _ index) ∘ ⟨ π₁ ∘ π₂ ∘ π₁ ∘ π₁ , idxQ ⟩
              wQ   = gen (get _ f64)   ∘ ⟨ π₂ ∘ π₂ ∘ π₁ ∘ π₁ , idxQ ⟩
              same = gen eqI ∘ ⟨ cQ , π₁ ∘ π₁ ∘ π₁ ⟩

          body : (Arg ×ₒ State) ⇒ State
          body = join (record q
            { out      = addAt _ 0 (times (length (keeps W)) i′ +ᵢ base o) (w′ ∷ ww ∷ wx′ ∷ []) (out q)
            ; pcells   = gen (set _ index) ∘ ⟨ pcells q , ⟨ pos , i′ ⟩ ⟩
            ; pweights = gen (set _ f64)   ∘ ⟨ pweights q , ⟨ pos , w′ ⟩ ⟩
            ; counts   = put (counters z) (counter₀ o) (cnt′ +ᵢ 1) (counts q) })
            where
              q    = split π₂
              i′   = π₁ ∘ π₁
              w′   = π₁ ∘ π₂ ∘ π₁
              wx′  = π₂ ∘ π₂ ∘ π₁
              cnt′ = nth (counters z) (counter₀ o) (idx 0) (counts q)
              pos  = cnt′ +ᵢ pairs₀ o
              sQ   = gen (loop pairSum)
                       ∘ ⟨ ⟨ idx 0 , cnt′ ⟩ , ⟨ ⟨ i′ , ⟨ pcells q , pweights q ⟩ ⟩ , zeroF ⟩ ⟩
              ww   = two mulF w′ (two addF w′ (two addF sQ sQ))

  -- The walk. `c` says whether the event got here, `w` with what weight.
  walk : String → Place I → Scope Γ I → I ⇒ I1 → I ⇒ F64 → Analysis Γ → (I ×ₒ State) ⇒ State
  walk {I = I} q k σ c w a = if alive q a then go a else π₂
    where
      go : Analysis _ → _
      go empty     = π₂
      go (a ∥ b)   =
        walk q (passed (sites (rows k) q a) k) σ c w b ∘ ⟨ π₁ , walk q k σ c w a ⟩
      go (leaf (observeᵍ l o es)) with slotˡ q o l
      ... | nothing = π₂
      ... | just o′ =
        keep (asWritten o) o′ (inside (π₁ ∘ π₁) k) (c ∘ π₁ ∘ π₁) (w ∘ π₁ ∘ π₁) (π₂ ∘ π₁) π₂
          ∘ ⟨ ⟨ π₁ , exprs u σ es ∘ π₁ ⟩ , π₂ ⟩
      go (act (withinᵍ s) a) = walk (joinPath q s) k σ c w a
      go (act (keepᵍ e) a)   =
        walk q (inside π₁ k) (σ under π₁) π₂ (w ∘ π₁) a
          ∘ ⟨ ⟨ π₁ , two andI c (expr u σ e) ∘ π₁ ⟩ , π₂ ⟩
      go (act (weighᵍ _ e) a) =
        walk q (inside π₁ k) (σ under π₁) (c ∘ π₁) π₂ a
          ∘ ⟨ ⟨ π₁ , two mulF w (expr u σ e) ∘ π₁ ⟩ , π₂ ⟩
      go (act (bindᵍ {vs} es) a) =
        walk q (inside π₁ k) (binding vs π₂ (σ under π₁)) (c ∘ π₁) (w ∘ π₁) a
          ∘ ⟨ ⟨ π₁ , exprs u σ es ∘ π₁ ⟩ , π₂ ⟩
      go (act (arrᵍ f) a) =
        walk q (inside π₁ k) (moved (columnsOf f) (binding _ π₂ (σ under π₁))) (c ∘ π₁) (w ∘ π₁) a
          ∘ ⟨ ⟨ π₁ , exprs u σ (valuesOf f) ∘ π₁ ⟩ , π₂ ⟩
      -- The objects of an event that did not get here are not looped over, so in
      -- the loop it did.
      go (act (eachᵍ {fs} {vs} {m} r es) a) =
        provided (c ∘ π₁)
          (⟨ range (coll σ r) (event σ) , ⟨ w , ⟨ id , exprs u σ es ⟩ ⟩ ⟩ ∘ π₁)
          (gen (loop body) ∘ ⟨ π₁ ∘ π₁ , ⟨ ⟨ π₁ ∘ π₁ ∘ π₁ , π₂ ∘ π₁ ⟩ , π₂ ⟩ ⟩) π₂
        where
          -- It reads the first object's index, the weight, what was computed
          -- before and the values of `es`.
          Read : Obj
          Read = IDX ×ₒ (F64 ×ₒ (I ×ₒ TupObj vs))

          before : (Read ×ₒ IDX) ⇒ I
          before = π₁ ∘ π₂ ∘ π₂ ∘ π₁

          body : ((Read ×ₒ IDX) ×ₒ State) ⇒ State
          body = walk q
            (record { site = site k ; slot₀ = slot₀ k ; rows = rows k * m
                    ; turn = gen addI ∘ ⟨ times m (turn k ∘ before)
                                       , gen subI ∘ ⟨ π₂ , π₁ ∘ π₁ ⟩ ⟩ })
            (object fs (proj₁ (coll σ r)) π₂ (binding vs (π₂ ∘ π₂ ∘ π₂ ∘ π₁) (σ under before)))
            (prim (constB true) ∘ !) (π₁ ∘ π₂ ∘ π₁) a

  -- The cell `i` of `o` is ended: `end` of its sums goes to the output, and the
  -- sums are zero again.
  close : Slot → I ⇒ IDX → I ⇒ (Array (outs z) f64 ×ₒ Array (scratches z) f64)
        → I ⇒ (Array (outs z) f64 ×ₒ Array (scratches z) f64)
  close o i s =
    ⟨ addAt _ 0 (times (length (keeps W)) (π₁ ∘ π₁) +ᵢ base o)
        (numbers (keeps W) (π₂ ∘ π₁)) (π₁ ∘ π₂)
    , π₂ ∘ π₂ ⟩
      ∘ ⟨ ⟨ i , endₖ W (θ₀ o) t ⟩ , ⟨ π₁ ∘ s , clearAt _ (length (sums W)) at (π₂ ∘ s) ⟩ ⟩
    where
      W  = what o
      at = times (length (sums W)) i +ᵢ scratch₀ o
      t  = tuple (sums W) (λ j → gen (get _ f64) ∘ ⟨ π₂ ∘ s , at +ᵢ j ⟩)

  Ending : Obj
  Ending = Array (outs z) f64 ×ₒ Array (scratches z) f64

  -- The event ends. For the outputs with slots, site by site: the cells in the
  -- slots to visit, from `f` on …
  endSites : ℕ → ℕ → List (Slot ×ᵖ ℕ) → State ⇒ State
  endSites k f []             = id
  endSites k f ((o , b) ∷ ss) =
    endSites (suc k) (f + b) ss ∘ join (record p { out = π₁ ∘ closed ; scratch = π₂ ∘ closed })
    where
      p = split id

      visit : ((Array slots index ×ₒ IDX) ×ₒ Ending) ⇒ Ending
      visit = close o π₁ π₂ ∘ ⟨ gen (get _ index) ∘ ⟨ π₁ ∘ π₁ , (π₂ ∘ π₁) +ᵢ f ⟩ , π₂ ⟩

      closed : State ⇒ Ending
      closed = if b ≡ᵇ 1
        then provided (nth n k (prim (constB false) ∘ !) (marks p)) (nth n k (idx 0) (marked p))
               (close o π₁ π₂) ⟨ out p , scratch p ⟩
        else gen (loop visit)
          ∘ ⟨ ⟨ idx 0 , nth n k (idx 0) (used p) ⟩ , ⟨ cellsᵃ p , ⟨ out p , scratch p ⟩ ⟩ ⟩

  -- … and the others.
  endSlot : Slot → State ⇒ State
  endSlot o = go (how o)
    where
      p = split id
      W = what o

      go : Way → State ⇒ State
      go direct  = id
      go slotted = id
      go paired  = id
      go carried = join (record p { out =
        addAt _ 0 (idx (base o)) (numbers (keeps W) π₁) π₂
          ∘ ⟨ endₖ W (θ₀ o) (tuple (sums W) (λ j → nth N (sums₀ o + j) zeroF (carried′ p)))
            , out p ⟩ })
      go scanned = join (record p { out = π₁ ∘ closed ; scratch = π₂ ∘ closed })
        where
          closed : State ⇒ Ending
          closed = gen (loop (close o (π₂ ∘ π₁) π₂))
            ∘ ⟨ ⟨ idx 0 , idx (size (cells W)) ⟩ , ⟨ id , ⟨ out p , scratch p ⟩ ⟩ ⟩

  endSlots : List Slot → State ⇒ State
  endSlots []       = id
  endSlots (o ∷ os) = endSlots os ∘ endSlot o

  -- The event at this point.
  pass : Analysis Γ → (IDX ×ₒ Buffers) ⇒ Buffers
  pass a =
    π₂ ∘ endSlots live ∘ endSites 0 0 (sites 1 "" a)
      ∘ walk "" (record { site = 0 ; slot₀ = 0 ; rows = 1 ; turn = idx 0 })
          columns (prim (constB true) ∘ !) (prim loadWeight) a
      ∘ ⟨ π₁ , ⟨ ⟨ constant N zeroF
                 , ⟨ constant (counters z) (idx 0)
                   , ⟨ constant n (idx 0)
                     , ⟨ constant n (prim (constB false) ∘ !)
                       , constant n (idx 0) ⟩ ⟩ ⟩ ⟩
               , π₂ ⟩ ⟩

------------------------------------------------------------------------
-- All points
------------------------------------------------------------------------

module Kernel {Γ} (a : Analysis Γ) where

  sizes : Sizes
  sizes = proj₁ (Layout.slots a)

  allSlots : List Slot
  allSlots = proj₂ (Layout.slots a)

  -- The outputs that a point computes: at one that cannot change a histogram or
  -- the cutflow, `finalize` copies nominal.
  computed : ℕ → Point → List Slot
  computed zero    u = allSlots
  computed (suc _) u = filterᵇ (λ o → needed (kind o) (path o)) allSlots
    where
      needed : Kindᵒ → String → Bool
      needed binsᵏ h = reaches a u h
      needed rowᵏ  _ = selects u a
      needed foldᵏ _ = true

  sitesAt : ℕ → Point → List (Slot ×ᵖ ℕ)
  sitesAt v u = AtPoint.sites sizes 0 0 u v (computed v u) 1 "" a

  -- Nominal computes every output, so no point needs more slots.
  slotCount : ℕ
  slotCount = AtPoint.width sizes 0 0 nominal 0 allSlots (sitesAt 0 nominal)

  Buffers : Obj
  Buffers = AtPoint.Buffers sizes slotCount 0 nominal 0 []

  passes : ℕ → List Point → (IDX ×ₒ Buffers) ⇒ Buffers
  passes v []       = π₂
  passes v (u ∷ us) = passes (suc v) us
    ∘ ⟨ π₁ , AtPoint.pass sizes slotCount (length (sitesAt v u)) u v (computed v u) a ⟩

  -- The update of the buffers for one event.
  update : (IDX ×ₒ Buffers) ⇒ Buffers
  update = passes 0 (universes (planVars (planOf a)))

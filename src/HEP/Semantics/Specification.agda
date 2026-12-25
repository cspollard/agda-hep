{-# OPTIONS --without-K --safe #-}

-- THE SPECIFICATION: what an analysis gives on events. `meaning`
-- (`HEP.Semantics.Meaning`) gives each event a bag of records, and what is kept
-- under one name is a bag `m e` of weighted values. An output is `(N , φ)`
-- (`HEP.Semantics.Run`), and its content on events is its run,
-- `Σ_e φ (m e)` in `N`. So bins and cutflow rows are runs (`binContent-run`,
-- `rowContent-run`; that they are those of the written histogram and tally is in
-- `HEP.Semantics.Meaning.Output`), and so is the content of a written output
-- (`observed`).
--
--   * fills (`eventFills`, `streamFills`): the records that are fills, once for
--     each variation the analysis mentions;
--   * the content of a histogram bin (`binContent`): each event's bag reduced to
--     the bin, its `Σw²` replaced by the square of the event's total, then added
--     over events;
--   * the cutflow (`streamCutflow`): the rows the analysis declares
--     (`cutSites`, in that order, for each variation), each with the ticks of
--     its key counted and added over events. A row that nothing reaches is there
--     with zeros, so the cutflow of no events is rows of zeros;
--   * the content of a written output (`observed`): the run over the values kept
--     under its name, whether or not kernels can compute it.
--
-- An event is one with at most as many objects in a collection as the schema
-- says: an input is truncated to such events before (`HEP.DSL.Types.truncate`).
-- How many events it changed is a run too (`HEP.Semantics.Truncation`).
--
-- The direct evaluators (`HEP.Backend.Eval`, `HEP.Backend.Cutflow`), the core
-- and the kernels are proved to give these
-- (`HEP.Semantics.Meaning.{Eval,Cutflow,Core}`, `HEP.MLIR.KernelSpec`). Nothing
-- imported here depends on an evaluator.
--
-- `meaning` is opaque, so to compute an output by `refl` say
-- `opaque unfolding meaning`.
module HEP.Semantics.Specification where

open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.List.Base
  using (List; []; _∷_; [_]; map; concatMap; foldl; length)
open import Data.Nat.Base using (ℕ; _≡ᵇ_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Vec.Base using (Vec)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ)
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary.Decidable.Core using (does; yes; no)

open import Categories.Category.Core using (Category)

open import HEP.Category.CMon
open import HEP.Category.Fold using (BinMoments; mkMoments)
open import HEP.Core.Reducer
open import HEP.DSL.Types
open import HEP.DSL.Analysis using (Analysis)
open import HEP.DSL.Dependence using (sameHist)
open import HEP.DSL.Sites using (cutSites; _≟ᵏ_)
open import HEP.DSL.Point using (Point)
open import HEP.DSL.Variations using (universes; defaultPoints)
open import HEP.Semantics.Output
open import HEP.Semantics.Output public using (at; fills)
open import HEP.Semantics.Meaning
open import HEP.Semantics.Run
open import HEP.Semantics.Written using (output)
open import HEP.DSL.Output using (Written; Condition; foldᵒ; inputs; keeps)

private
  variable
    Γ : Schema

  module Moments = Reduce momentsR
  module Cuts    = Reduce countsR

------------------------------------------------------------------------
-- The bag of one event
------------------------------------------------------------------------

meaningEvent : Point → Analysis Γ → Event Γ → List Record
meaningEvent u a e = meaning u a ([] , weight e) (row e)

------------------------------------------------------------------------
-- Fills
------------------------------------------------------------------------

-- One event, once for each point of `universes vs`.
eventFillsUnder : List Point → Analysis Γ → Event Γ → List FillRecord
eventFillsUnder vs a e =
  concatMap (λ u → concatMap (fills u) (meaningEvent u a e)) (universes vs)

eventFills : Analysis Γ → Event Γ → List FillRecord
eventFills a = eventFillsUnder (defaultPoints a) a

streamFillsUnder : List Point → Analysis Γ → List (Event Γ) → List FillRecord
streamFillsUnder vs a = concatMap (eventFillsUnder vs a)

streamFills : Analysis Γ → List (Event Γ) → List FillRecord
streamFills a = streamFillsUnder (defaultPoints a) a

------------------------------------------------------------------------
-- Histogram bins
------------------------------------------------------------------------

-- What one record adds to bin `b` of the histogram at path `h`, before the
-- event ends: `(w, w², w·x)`.
recordBin : String → ℕ → Record → BinMoments ℚ
recordBin h b (filled p n x v w) =
  if sameHist (joinPath (at p) n) h ∧ (binOf x v ≡ᵇ b)
  then Reducer.act momentsR w (mkMoments 1ℚ 1ℚ v)
  else Reducer.ε momentsR
recordBin h b (ticked _ _ _ _)   = Reducer.ε momentsR
recordBin h b (noted _ _ _ _ _)  = Reducer.ε momentsR

-- The bin of one bag. It does not depend on the order of the records.
binTotal : String → ℕ → Category._⇒_ CMon Bag Moments.commutativeMonoid
binTotal h b = reducing momentsR (recordBin h b)

-- From the bags of the events: end each event, then add.
binOfBags : String → ℕ → List (List Record) → BinMoments ℚ
binOfBags h b = Moments.reduce (λ m → endBin (⟦ binTotal h b ⟧ʰ m))

binContent : Point → Analysis Γ → String → ℕ → List (Event Γ) → BinMoments ℚ
binContent u a h b es = binOfBags h b (map (meaningEvent u a) es)

-- A program that computes many bins need not look at every record for each of
-- them. It may first find, once, the bin and moments of each fill of the
-- histogram (`binned`), and add those up (`binOfBinned-binned`).
binned : String → Record → List (ℕ × BinMoments ℚ)
binned h (filled p n x v w) =
  if sameHist (joinPath (at p) n) h
  then (binOf x v , Reducer.act momentsR w (mkMoments 1ℚ 1ℚ v)) ∷ []
  else []
binned h (ticked _ _ _ _)   = []
binned h (noted _ _ _ _ _)  = []

private
  pickBin : ℕ → ℕ × BinMoments ℚ → BinMoments ℚ
  pickBin b (i , x) = if i ≡ᵇ b then x else Reducer.ε momentsR

binOfBinned : ℕ → List (List (ℕ × BinMoments ℚ)) → BinMoments ℚ
binOfBinned b = Moments.reduce (λ m → endBin (Moments.reduce (pickBin b) m))

binOfBinned-binned
  : ∀ h b bags → binOfBinned b (map (concatMap (binned h)) bags) ≡ binOfBags h b bags
binOfBinned-binned h b bags =
  trans (Moments.reduce-map end (concatMap (binned h)) bags)
        (Moments.reduce-cong {f = λ m → end (concatMap (binned h) m)}
                             {g = λ m → endBin (⟦ binTotal h b ⟧ʰ m)} same bags)
  where
    end : List (ℕ × BinMoments ℚ) → BinMoments ℚ
    end m = endBin (Moments.reduce (pickBin b) m)

    one : ∀ x → Moments.reduce (pickBin b) (binned h x) ≡ recordBin h b x
    one (filled p n x v w) with sameHist (joinPath (at p) n) h
    ... | true  = Moments.identityʳ _
    ... | false = refl
    one (ticked _ _ _ _) = refl
    one (noted _ _ _ _ _) = refl

    same : ∀ m → end (concatMap (binned h) m) ≡ endBin (⟦ binTotal h b ⟧ʰ m)
    same m = cong endBin
      (trans (Moments.reduce-concatMap (pickBin b) (binned h) m)
             (Moments.reduce-cong one m))

------------------------------------------------------------------------
-- Cutflows
------------------------------------------------------------------------

-- A row: a joined channel path and a name.
Key : Set
Key = String × String

tick : Bool → ℚ → Counts
tick true  w = mkCounts 1 0 w 0ℚ
tick false w = mkCounts 0 1 0ℚ w

pick : Key → Record → Counts
pick K (filled _ _ _ _ _) = Reducer.ε countsR
pick K (noted _ _ _ _ _)  = Reducer.ε countsR
pick K (ticked p n b w)   = if does ((at p , n) ≟ᵏ K) then tick b w else Reducer.ε countsR

countAt : Key → Category._⇒_ CMon Bag Cuts.commutativeMonoid
countAt K = reducing countsR (pick K)

-- The ticks of a bag with the key `K`.
count : Key → List Record → Counts
count K = ⟦ countAt K ⟧ʰ

entryOf : Point → Key → Counts → CutEntry
entryOf u (path , name) (mkCounts pn fn pw fw) = mkCutEntry u path name pn fn pw fw

-- One row, from the bags of the events.
rowOfBags : Key → List (List Record) → Counts
rowOfBags K = Cuts.reduce (count K)

rowContent : Point → Analysis Γ → Key → List (Event Γ) → Counts
rowContent u a K es = rowOfBags K (map (meaningEvent u a) es)

-- The rows of one point, from the bags of the events.
cutTableOfBags : Point → List Key → List (List Record) → List CutEntry
cutTableOfBags u ks bags = map (λ K → entryOf u K (rowOfBags K bags)) ks

cutTable : Point → Analysis Γ → List (Event Γ) → List CutEntry
cutTable u a es = cutTableOfBags u (cutSites "" a) (map (meaningEvent u a) es)

streamCutflowUnder : List Point → Analysis Γ → List (Event Γ) → List CutEntry
streamCutflowUnder vs a es = concatMap (λ u → cutTable u a es) (universes vs)

streamCutflow : Analysis Γ → List (Event Γ) → List CutEntry
streamCutflow a = streamCutflowUnder (defaultPoints a) a

------------------------------------------------------------------------
-- Written outputs
------------------------------------------------------------------------

-- What a record adds to the values kept under the path `h` for written outputs
-- on values with fields `ys`. Leaves that keep under one name pool their values,
-- as fills of one histogram do.
keptAt : String → ∀ ys → Record → List (ℚ × ORow ys)
keptAt h ys (filled _ _ _ _ _) = []
keptAt h ys (ticked _ _ _ _)   = []
keptAt h ys (keptʳ p n {zs} (foldᵒ _) y w) with zs ≟ᶠˢ ys
... | yes refl = if sameHist (joinPath (at p) n) h then (w , y) ∷ [] else []
... | no _     = []

-- The content of the output `W`, with inputs `θ`, under the name `h`: its run,
-- cell by cell.
observed : Point → Analysis Γ → String → ∀ {ys} (W : Written ys) → ORow (inputs W)
         → List (Event Γ) → ℕ → Vec ℚ (length (keeps W))
observed u a h {ys} W θ =
  run (output W θ) (λ e → concatMap (keptAt h ys) (meaningEvent u a e))

------------------------------------------------------------------------
-- Bins and cutflow rows are runs
------------------------------------------------------------------------

-- The fills of the histogram at `h`, each value with its axis.
filledAt : String → Record → List (ℚ × Axis × ℚ)
filledAt h (filled p n x v w) =
  if sameHist (joinPath (at p) n) h then (w , x , v) ∷ [] else []
filledAt h (ticked _ _ _ _)  = []
filledAt h (noted _ _ _ _ _) = []

private
  inBin : ℕ → ℚ × Axis × ℚ → BinMoments ℚ
  inBin b (w , x , v) =
    if binOf x v ≡ᵇ b then Reducer.act momentsR w (mkMoments 1ℚ 1ℚ v) else Reducer.ε momentsR

-- Bin `b` as an output: `(y, y², Σwx)`, with `y` what one event puts in it.
binᵒ : ℕ → Output (Axis × ℚ)
binᵒ b = record
  { values = Moments.commutativeMonoid
  ; of     = λ bag → endBin (Moments.reduce (inBin b) bag)
  ; of-↭   = λ p → cong endBin (Moments.reduce-↭ (inBin b) p)
  }

-- The ticks of the row with key `K`.
tickedAt : Key → Record → List (ℚ × ORow Condition)
tickedAt K (filled _ _ _ _ _) = []
tickedAt K (noted _ _ _ _ _)  = []
tickedAt K (ticked p n b w)   = if does ((at p , n) ≟ᵏ K) then (w , b ∷ []) ∷ [] else []

-- What one tick adds to its row.
tickOf : ℚ × ORow Condition → Counts
tickOf (w , b ∷ []) = tick b w

-- A cutflow row as an output. It is a homomorphism within an event too.
rowᵒ : Output (ORow Condition)
rowᵒ = record
  { values = Cuts.commutativeMonoid
  ; of     = Cuts.reduce tickOf
  ; of-↭   = Cuts.reduce-↭ tickOf
  }

binContent-run
  : ∀ u (a : Analysis Γ) h b es
  → binContent u a h b es
    ≡ run (binᵒ b) (λ e → concatMap (filledAt h) (meaningEvent u a e)) es
binContent-run u a h b [] = refl
binContent-run u a h b (e ∷ es) =
  cong₂ (Reducer._∙_ momentsR) (cong endBin (bag (meaningEvent u a e)))
        (binContent-run u a h b es)
  where
    one : ∀ ρ → recordBin h b ρ ≡ Moments.reduce (inBin b) (filledAt h ρ)
    one (filled p n x v w) = fill (sameHist (joinPath (at p) n) h)
      where
        fill : ∀ s → (if s ∧ (binOf x v ≡ᵇ b)
                      then Reducer.act momentsR w (mkMoments 1ℚ 1ℚ v) else Reducer.ε momentsR)
                     ≡ Moments.reduce (inBin b) (if s then (w , x , v) ∷ [] else [])
        fill false = refl
        fill true  = sym (Moments.identityʳ _)
    one (ticked _ _ _ _)  = refl
    one (noted _ _ _ _ _) = refl

    bag : ∀ m → ⟦ binTotal h b ⟧ʰ m ≡ Moments.reduce (inBin b) (concatMap (filledAt h) m)
    bag m = trans (Moments.reduce-cong one m)
                  (sym (Moments.reduce-concatMap (inBin b) (filledAt h) m))

rowContent-run
  : ∀ u (a : Analysis Γ) K es
  → rowContent u a K es ≡ run rowᵒ (λ e → concatMap (tickedAt K) (meaningEvent u a e)) es
rowContent-run u a K [] = refl
rowContent-run u a K (e ∷ es) =
  cong₂ (Reducer._∙_ countsR) (bag (meaningEvent u a e)) (rowContent-run u a K es)
  where
    one : ∀ ρ → pick K ρ ≡ Cuts.reduce tickOf (tickedAt K ρ)
    one (filled _ _ _ _ _) = refl
    one (noted _ _ _ _ _)  = refl
    one (ticked p n b w)   = ticks (does ((at p , n) ≟ᵏ K))
      where
        ticks : ∀ s → (if s then tick b w else Reducer.ε countsR)
                      ≡ Cuts.reduce tickOf (if s then (w , b ∷ []) ∷ [] else [])
        ticks false = refl
        ticks true  = sym (Cuts.identityʳ _)

    bag : ∀ m → count K m ≡ Cuts.reduce tickOf (concatMap (tickedAt K) m)
    bag m = trans (Cuts.reduce-cong one m)
                  (sym (Cuts.reduce-concatMap tickOf (tickedAt K) m))

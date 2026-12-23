{-# OPTIONS --without-K --safe #-}

-- THE SPECIFICATION: what an analysis gives on events. Every output is an image
-- of `meaning` (`HEP.Semantics.Meaning`), the bag of records of each event:
--
--   * fills (`eventFills`, `streamFills`): the records that are fills, once for
--     each variation the analysis mentions;
--   * the content of a histogram bin (`binContent`): each event's bag reduced to
--     the bin, its `Σw²` replaced by the square of the event's total, then added
--     over events;
--   * the cutflow (`streamCutflow`): the rows the analysis declares
--     (`cutSites`, in that order, for each variation), each with the ticks of
--     its key counted and added over events. A row that nothing reaches is there
--     with zeros, so the cutflow of no events is rows of zeros.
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
  using (List; []; _∷_; [_]; map; concatMap; foldl)
open import Data.Nat.Base using (ℕ; _≡ᵇ_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ)
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Relation.Nullary.Decidable.Core using (does)

open import Categories.Category.Core using (Category)

open import HEP.Category.CMon
open import HEP.Category.Fold using (BinMoments; mkMoments)
open import HEP.Core.Reducer
open import HEP.DSL.Types
open import HEP.DSL.Analysis using (Analysis)
open import HEP.DSL.Dependence using (sameHist)
open import HEP.DSL.Sites using (cutSites; _≟ᵏ_)
open import HEP.DSL.Variations using (Universe; universes; variations)
open import HEP.Semantics.Output
open import HEP.Semantics.Meaning

private
  variable
    Γ : Schema

  module Moments = Reduce momentsR
  module Cuts    = Reduce countsR

------------------------------------------------------------------------
-- The bag of one event
------------------------------------------------------------------------

meaningEvent : Universe → Analysis Γ → Event Γ → List Record
meaningEvent u a e = meaning u a ([] , weight e) (row e)

-- A channel path, joined.
at : List String → String
at = foldl joinPath ""

------------------------------------------------------------------------
-- Fills
------------------------------------------------------------------------

-- The fill a record is, if it is one, in the universe it was computed in.
fills : Universe → Record → List FillRecord
fills u (filled p n x v w) = [ mkFill (joinPath (at p) n) u x v w ]
fills u (ticked _ _ _ _)   = []

-- One event, once for each universe in `universes vs`.
eventFillsUnder : List ℕ → Analysis Γ → Event Γ → List FillRecord
eventFillsUnder vs a e =
  concatMap (λ u → concatMap (fills u) (meaningEvent u a e)) (universes vs)

eventFills : Analysis Γ → Event Γ → List FillRecord
eventFills a = eventFillsUnder (variations a) a

streamFillsUnder : List ℕ → Analysis Γ → List (Event Γ) → List FillRecord
streamFillsUnder vs a = concatMap (eventFillsUnder vs a)

streamFills : Analysis Γ → List (Event Γ) → List FillRecord
streamFills a = streamFillsUnder (variations a) a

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

-- The bin of one bag. It does not depend on the order of the records.
binTotal : String → ℕ → Category._⇒_ CMon Bag Moments.commutativeMonoid
binTotal h b = reducing momentsR (recordBin h b)

-- From the bags of the events: end each event, then add.
binOfBags : String → ℕ → List (List Record) → BinMoments ℚ
binOfBags h b = Moments.reduce (λ m → endBin (⟦ binTotal h b ⟧ʰ m))

binContent : Universe → Analysis Γ → String → ℕ → List (Event Γ) → BinMoments ℚ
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
pick K (ticked p n b w)   = if does ((at p , n) ≟ᵏ K) then tick b w else Reducer.ε countsR

countAt : Key → Category._⇒_ CMon Bag Cuts.commutativeMonoid
countAt K = reducing countsR (pick K)

-- The ticks of a bag with the key `K`.
count : Key → List Record → Counts
count K = ⟦ countAt K ⟧ʰ

entryOf : Universe → Key → Counts → CutEntry
entryOf u (path , name) (mkCounts pn fn pw fw) = mkCutEntry u path name pn fn pw fw

-- One row, from the bags of the events.
rowOfBags : Key → List (List Record) → Counts
rowOfBags K = Cuts.reduce (count K)

rowContent : Universe → Analysis Γ → Key → List (Event Γ) → Counts
rowContent u a K es = rowOfBags K (map (meaningEvent u a) es)

-- The rows of one universe, from the bags of the events.
cutTableOfBags : Universe → List Key → List (List Record) → List CutEntry
cutTableOfBags u ks bags = map (λ K → entryOf u K (rowOfBags K bags)) ks

cutTable : Universe → Analysis Γ → List (Event Γ) → List CutEntry
cutTable u a es = cutTableOfBags u (cutSites "" a) (map (meaningEvent u a) es)

streamCutflowUnder : List ℕ → Analysis Γ → List (Event Γ) → List CutEntry
streamCutflowUnder vs a es = concatMap (λ u → cutTable u a es) (universes vs)

streamCutflow : Analysis Γ → List (Event Γ) → List CutEntry
streamCutflow a = streamCutflowUnder (variations a) a

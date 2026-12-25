{-# OPTIONS --without-K --safe #-}

-- Static analysis: what can be read off an analysis without running it.
--
-- Walks the entire `Analysis` AST WITHOUT executing any event and reports:
--   * all reachable histograms and their axes (static output tensor schema),
--   * all systematic variations any expression depends on (`HEP.DSL.Variations`),
--   * all scale-factor slots applied,
--   * whether any SF slot is applied twice along a single execution path.
--     INVARIANT: `a ∥ b` evaluates both sides on the same event with the same
--     weight context, so siblings may freely use the same slot (each histogram
--     sees the SF once). Double counting is NESTING: `withSF k (… withSF k …)`.
--     The arms of a `branch` are siblings in this sense, so they may too.
--     `HEP.Backend.CheckProofs` says what this gives for the evaluator.
--   * `hasHistConflict`: two histograms with the same path but different axes
--     (they would alias one tensor slot).
module HEP.Backend.Static where

open import Data.Bool.Base using (Bool; true; false; _∨_; not; if_then_else_)
open import Data.Bool.ListAction using (any)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Nat.Base using (_≤ᵇ_)
open import Data.Product using (_×_; _,_; proj₁)
open import Data.String.Base using (String)
import Data.String.Properties as StrP
open import Relation.Nullary.Decidable using (yes; no; does)

open import HEP.DSL.Types using (Axis; nBins; sameAxis)
open import HEP.DSL.Analysis
open import HEP.DSL.Generators using (slotsᵍ)
open import HEP.DSL.Param using (module Union)
open import HEP.DSL.Point using (Shift)
open import HEP.DSL.Variations using (variations)
open import HEP.Core.Program using (Program; skip; _&_; onlyIf; scale; put; forObjects; define; moments; counts; histSites)
open import HEP.Core.Elaborate using (elaborate)

open FreeAnalyses using (leaf; act)

private
  elemˢ : String → List String → Bool
  elemˢ k = any (λ x → does (k StrP.≟ x))

  open Union StrP._≟_ using () renaming (union to unionˢ)

-- On a clash (flagged separately) the axis with more bins is kept, so the
-- allocated tensor is large enough for both.
widerAxis : Axis → Axis → Axis
widerAxis x y = if nBins x ≤ᵇ nBins y then y else x

insertUniqueHist : (String × Axis) → List (String × Axis) → List (String × Axis)
insertUniqueHist h []               = h ∷ []
insertUniqueHist (k , x) ((nm , y) ∷ xs) with k StrP.≟ nm
... | yes _ = (nm , widerAxis x y) ∷ xs
... | no  _ = (nm , y) ∷ insertUniqueHist (k , x) xs

unionHists : List (String × Axis) → List (String × Axis) → List (String × Axis)
unionHists []       ys = ys
unionHists (x ∷ xs) ys = insertUniqueHist x (unionHists xs ys)

-- Same name, different axis.
histClash : (String × Axis) → List (String × Axis) → Bool
histClash _ [] = false
histClash (k , x) ((nm , y) ∷ xs) with k StrP.≟ nm
... | yes _ = not (sameAxis x y) ∨ histClash (k , x) xs
... | no  _ = histClash (k , x) xs

-- The paths of the sites that clash with a later site.
clashes : List (String × Axis) → List String
clashes []       = []
clashes (h ∷ hs) =
  if histClash h hs then proj₁ h ∷ clashes hs else clashes hs

-- Of the slots `ks`, taken one after another, those already in `s`.
clashing : List String → List String → List String
clashing s []       = []
clashing s (k ∷ ks) = (if elemˢ k s then k ∷ [] else []) ++ clashing (k ∷ s) ks

-- The slots applied inside another application of themselves, given the slots
-- `s` already applied around `a` (`HEP.Backend.CheckProofs`).
reapplied : ∀ {Γ} → List String → Analysis Γ → List String
reapplied s empty     = []
reapplied s (a ∥ b)   = reapplied s a ++ reapplied s b
reapplied s (leaf _)  = []
reapplied s (act g a) = clashing s (slotsᵍ g) ++ reapplied (slotsᵍ g ++ s) a

-- Every slot an analysis applies, once.
slots : ∀ {Γ} → Analysis Γ → List String
slots empty     = []
slots (a ∥ b)   = unionˢ (slots a) (slots b)
slots (leaf _)  = []
slots (act g a) = unionˢ (slotsᵍ g) (slots a)

record StaticReport : Set where
  constructor mkReport
  field
    hists          : List (String × Axis)
    sfSlots        : List String
    varIds         : List Shift
    hasDuplicateSF : Bool
    hasHistConflict : Bool

open StaticReport public

-- The histograms of a program, one per path.
programHists : ∀ {Γ} → Program Γ → List (String × Axis)
programHists skip                 = []
programHists (a & b)              = unionHists (programHists a) (programHists b)
programHists (onlyIf c a)          = programHists a
programHists (scale v a)          = programHists a
programHists (put moments site e) = site ∷ []
programHists (put counts k e)     = []
programHists (forObjects c es a)        = programHists a
programHists (define es a)          = programHists a

nonNull : ∀ {A : Set} → List A → Bool
nonNull []      = false
nonNull (_ ∷ _) = true

-- The variations come from `variations`, the same function that decides which
-- points the evaluator runs. The histograms and their clashes are read off
-- the elaborated program, so their paths are the ones the evaluator and the
-- kernels use.
analyze : ∀ {Γ} → Analysis Γ → StaticReport
analyze a = mkReport
  (programHists (elaborate a))
  (slots a)
  (variations a)
  (nonNull (reapplied [] a))
  (nonNull (clashes (histSites (elaborate a))))

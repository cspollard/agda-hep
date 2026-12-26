{-# OPTIONS --without-K --safe #-}

-- What `HEP.Backend.Check` rejects and accepts, and that `compile` emits
-- nothing for what it rejects.
module CheckTests where

open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₁)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Output using (Observable; Written; histʷ; foldᵒ; written; inBins)
open import HEP.Examples.Toy
open import HEP.Examples.Jets
open import HEP.Backend.Static using (analyze; hasHistConflict)
open import HEP.Backend.Check
open import HEP.MLIR.Compile

private
  -- The examples pass.
  _ : check demoAnalysis ≡ []
  _ = refl

  _ : check jetAnalysis ≡ []
  _ = refl

  -- A scale factor inside itself, also around a loop over objects.
  _ : check (withSF "id" (litN 2) (withSF "id" (litN 3) ptH)) ≡ duplicateSF "id" ∷ []
  _ = refl

  _ : check {Jets} (withSF "trig" (litN 2)
                (forEach "jets" (withSF "trig" (litN 2) (hist1D "pt" htAxis (# "pt")))))
      ≡ duplicateSF "trig" ∷ []
  _ = refl

  -- Siblings and the arms of a branch may share a slot.
  _ : check (branch (# "pass_trig") (withSF "id" (litN 2) ptH) (withSF "id" (litN 3) ptH)
             ∥ withSF "id" (litN 2) nJetsH) ≡ []
  _ = refl

  _ : check (ptH ∥ hist1D "pt" (axis 20 0 300) (# "pt")) ≡ histogramClash "pt" ∷ []
  _ = refl

  _ : check {Toy} (hist1D "none" (axis 0 0 1) (# "pt")) ≡ emptyAxis "none" ∷ []
  _ = refl

  -- Two different places would have the same path.
  _ : check {Toy} (channel "a/b" ptH ∥ channel "a" (channel "b" ptH))
      ≡ slashInLabel "a/b" ∷ []
  _ = refl

  -- An empty channel name is a segment of its own, so these do not clash.
  emptyChannel : Analysis Toy
  emptyChannel =
    channel "a" (channel "" ptH) ∥ channel "a" (hist1D "pt" (axis 20 0 300) (# "pt"))

  _ : hasHistConflict (analyze emptyChannel) ≡ false
  _ = refl

  _ : check emptyChannel ≡ []
  _ = refl

  -- Names that would not print as distinct MLIR arguments.
  Odd : Schema
  Odd = "p t" ∶ num ∷ "x" ∶ num ∷ "x" ∶ bool
        ∷ "o" ∶* (("a.b" , num) ∷ ("c" , num) ∷ ("c" , bool) ∷ []) atMost 8 ∷ []

  _ : check {Odd} empty
      ≡ badName "p t" ∷ repeatedName "x" ∷ badName "a.b" ∷ repeatedName "c" ∷ []
  _ = refl

  -- Two rows of one channel with one name, printed or given. Other channels, and
  -- other names, are other rows.
  _ : check (when (# "pass_trig") ptH ∥ when (# "pass_trig") nJetsH)
      ≡ repeatedRow "" "pass_trig" ∷ []
  _ = refl

  _ : check {Toy} (channel "a" (whenAs "sel" (# "pass_trig") ptH
                               ∥ whenAs "sel" (# "is_barrel") nJetsH))
      ≡ repeatedRow "a" "sel" ∷ []
  _ = refl

  _ : check {Toy} (channel "a" (when (# "pass_trig") ptH)
                   ∥ channel "b" (when (# "pass_trig") ptH)
                   ∥ channel "c" (when (# "pass_trig") nJetsH
                                  ∥ whenAs "again" (# "pass_trig") nJetsH)) ≡ []
  _ = refl

  -- A rejected analysis or kernel name gives no MLIR.
  _ : compile "k" (hist1D "none" (axis 0 0 1) (#_ {Toy} "pt"))
      ≡ inj₁ (emptyAxis "none" ∷ [])
  _ = refl

  _ : compile "2x" demoAnalysis
      ≡ inj₁ (badKernelName "2x" ∷ [])
  _ = refl

  _ : compile "k" (when (# "pass_trig") ptH ∥ when (# "pass_trig") nJetsH)
      ≡ inj₁ (repeatedRow "" "pass_trig" ∷ [])
  _ = refl

  -- A written output compiles through `HEP.MLIR.Trial`.
  _ : check
        (channel "c" (keepAs "v" (foldᵒ (histʷ (axis 1 0 1))) ("x" ≔ #_ {Toy} "pt" ⨾ done)))
      ≡ []
  _ = refl

  -- Written output with an empty axis is refused.
  _ : check
        (channel "c" (keepAs "v" (foldᵒ (histʷ (axis 0 0 1))) ("x" ≔ #_ {Toy} "pt" ⨾ done)))
      ≡ emptyAxis "c/v" ∷ []
  _ = refl

  -- Two conflicting written outputs at the same path are refused.
  _ : check
        (  channel "c" (keepAs "v" (foldᵒ (histʷ (axis 1 0 1))) ("x" ≔ #_ {Toy} "pt" ⨾ done))
         ∥ channel "c" (keepAs "v" (foldᵒ (histʷ (axis 2 0 1))) ("x" ≔ #_ {Toy} "pt" ⨾ done)))
      ≡ writtenClash "c/v" ∷ []
  _ = refl

  -- A multi-cell written output filled more than once per event whose `end` is
  -- not a supported paired form is refused.
  badPairedʷ : Written Observable
  badPairedʷ = written {inputs = []} {sums = "s" ∷ []} {keeps = "s" ∷ []}
                 (inBins (axis 2 0 100) (col here))
                 ("s" ≔ col here ⨾ done)
                 ("s" ≔ col here ⨾ done)

  _ : check {Jets}
        (forEach "jets" (keepAs "bad" (foldᵒ badPairedʷ) ("x" ≔ # "pt" ⨾ done)))
      ≡ unsupportedPaired "bad" ∷ []
  _ = refl

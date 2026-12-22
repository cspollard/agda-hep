{-# OPTIONS --without-K --safe #-}

-- The meaning of a histogram bin, `binState`, on concrete events, and the check
-- for where the kernels' sum over fills agrees with it (`HEP.Backend.FillsOnce`).
module PerEventTests where

open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (nothing; just)
open import Data.Nat.Base using (ℕ)
open import Data.Rational.Base using (ℚ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.Examples.Toy
open import HEP.Examples.Jets
open import HEP.Backend.FillsOnce
open import HEP.Category.Fold using (BinMoments; sumw; sumw2; sumwx)
open import HEP.Core.Program using (binState; histState; runEvents; runStream)
open import HEP.Core.Elaborate using (elaborate)
open import HEP.Semantics.PerEvent
open import HEP.MLIR.Compile using (perFillSumw2)

private
  q : ℕ → ℚ
  q = fromℕℚ

------------------------------------------------------------------------
-- One event of weight 1 with two jets in the same bin
------------------------------------------------------------------------

private
  njet : Analysis Jets
  njet = forEach "jets" (hist1D "pt" htAxis (# "pt"))

  two : List (Event Jets)
  two = jetEvent 1 40 ((60 , true) ∷ (70 , false) ∷ []) true ∷ []
    where open import Data.Product.Base using (_,_)

  spec kernel : BinMoments ℚ
  spec   = binState "pt" 2 (runEvents nothing (elaborate njet) two)
  kernel = histState "pt" 2 (runStream nothing (elaborate njet) two)

_ : sumw2 spec ≡ q 4
_ = refl

_ : sumw2 kernel ≡ q 2
_ = refl

_ : sumw spec ≡ sumw kernel
_ = refl

_ : sumwx spec ≡ sumwx kernel
_ = refl

_ : fillsOnceAt "pt" njet ≡ false
_ = refl

_ : perFillSumw2 njet ≡ "pt" ∷ []
_ = refl

------------------------------------------------------------------------
-- The toy analysis: two arms of a `branch` fill `signal/pt`
------------------------------------------------------------------------

_ : fillsOnce demoAnalysis ≡ true
_ = refl

_ : perFillSumw2 demoAnalysis ≡ []
_ = refl

-- So the sum over fills is the bin, in every universe, for every bin and stream.
_ : ∀ u b es → binState "signal/pt" b (runEvents u (elaborate demoAnalysis) es)
             ≡ histState "signal/pt" b (runStream u (elaborate demoAnalysis) es)
_ = binState-checked demoAnalysis "signal/pt" refl

_ : binState "signal/pt" 4 (runEvents (just 1) (elaborate demoAnalysis) demoEvents)
    ≡ histState "signal/pt" 4 (runStream (just 1) (elaborate demoAnalysis) demoEvents)
_ = refl

------------------------------------------------------------------------
-- The jets analysis: the histograms filled once per jet
------------------------------------------------------------------------

_ : perFillSumw2 jetAnalysis
    ≡ "jet/pt" ∷ "jet/hard" ∷ "rel/big" ∷ "rel/ht" ∷ []
_ = refl

_ : fillsOnceAt "sel/ht" jetAnalysis ≡ true
_ = refl

------------------------------------------------------------------------
-- What the check accepts and refuses
------------------------------------------------------------------------

private
  c d : Expr Toy bool
  c = # "pass_trig"
  d = # "is_barrel"

-- Complementary cuts, either way round and below other cuts.
_ : refilled (branch c ptH ptH) ≡ []
_ = refl

_ : refilled (guard (notB c) ptH ∥ guard c ptH) ≡ []
_ = refl

_ : refilled (guard d (guard c ptH) ∥ guard (notB c) (guard d ptH)) ≡ []
_ = refl

-- The same histogram twice, under cuts that are not complements.
_ : refilled (ptH ∥ ptH) ≡ "pt" ∷ []
_ = refl

_ : refilled (guard c ptH ∥ guard d ptH) ≡ "pt" ∷ []
_ = refl

-- Complementary, but not written so: refused all the same.
_ : refilled (guard (ge (# "pt") (litN 50)) ptH
              ∥ guard (ge (litN 49) (# "pt")) ptH) ≡ "pt" ∷ []
_ = refl

-- A third leaf must exclude both arms.
_ : refilled (branch c ptH ptH ∥ guard d ptH) ≡ "pt" ∷ []
_ = refl

-- Different paths do not interact.
_ : refilled (channel "a" ptH ∥ channel "b" ptH ∥ nJetsH) ≡ []
_ = refl

-- A loop over objects that fills nothing of the histogram does not matter.
_ : fillsOnceAt "met" (hist1D "met" metAxis (# "met") ∥ njet) ≡ true
_ = refl

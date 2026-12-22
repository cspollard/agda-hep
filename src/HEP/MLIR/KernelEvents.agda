{-# OPTIONS --without-K --safe #-}

-- What `HEP.MLIR.Kernel.kernel-bin` gives: a finalized histogram buffer holds
-- `binState`, for every analysis. So
--
--   * its `Σw²` cells are the variances of the bins (`HEP.Semantics.Counters`);
--   * two kernels run one after the other on the same buffers, of any widths
--     and over any ranges, leave the bins of all their events;
--   * it is the sum over fills, `histState`, in `Σy` and `Σwx` always and in
--     `Σy²` where no event fills a bin twice (`HEP.Backend.FillsOnce`). There
--     the buffer also determines every covariance between bins of the
--     histogram: the kernels keep none, and none is non-zero.
module HEP.MLIR.KernelEvents where

open import Data.Bool.Base using (true)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
import Data.Fin.Properties as FinP
open import Data.List.Base using (List; map; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
import Data.List.Relation.Unary.Unique.Propositional.Properties as UniqueP
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ; 0ℚ)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Variations using (universes)
open import HEP.Backend.Plan
open import HEP.Backend.FillsOnce using (fillsOnceAt)
open import HEP.Category.Fold using (sumw2)
open import HEP.Core.Program using (binState; histState; runEvents; runStream)
open import HEP.Core.Elaborate using (elaborate)
open import HEP.Semantics.PerEvent using (binState-sumw; binState-sumwx; binState-checked)
open import HEP.Semantics.Counters
  using (Σ-syntax; cov; cov-diagonal; checked-uncorrelated; mergedSumw2; uncorrelated-merged)
open import HEP.MLIR.Sig using (Width)
open import HEP.MLIR.Model
open import HEP.MLIR.LowerAnalysis using (nCuts)
open import HEP.MLIR.Correct using (Stores)
open import HEP.MLIR.Kernel

module _ (env : Env) {Γ : Schema} {event : ℕ → Event Γ} (st : Stores env event)
         (w : Width) (a : Analysis Γ) (nonempty : NonEmptyAxes a)
         (o₀ : _) (zeroed : ∀ c → read o₀ c ≡ 0ℚ) (is : List ℕ)
         {path ax} (h∈ : (path , ax) ∈ planHists (planOf a))
         (j : Fin (nHistSlots (planOf a)))
         (at-j : toℕ j ≡ findHistIdx path (planHists (planOf a))) where

  private
    vs = planVars (planOf a)

  -- The variance of every bin is in the buffer.
  kernel-diagonal
    : ∀ u → u ∈ universes vs → ∀ v → toℕ v ≡ findVarIdx u vs
    → ∀ (b : Fin (nBinSlots (planOf a)))
    → cov (runEvents u (elaborate a) (events env st w a is)) (path , toℕ b) (path , toℕ b)
      ≡ finalize env st w a (loop env st w a o₀ is) (histCell ((v , j) , (b , suc zero)))
  kernel-diagonal u u∈ v at-v b =
    trans (cov-diagonal path (toℕ b) (runEvents u (elaborate a) (events env st w a is)))
          (sym (kernel-bin env st w a nonempty o₀ zeroed is h∈ j at-j b (suc zero) u u∈ v at-v))

  -- The sum over fills, for the linear moments of every histogram and for all
  -- three of one that no event fills twice.
  kernel-hist
    : ∀ (b : Fin (nBinSlots (planOf a))) (k : Fin 3)
    → k ≢ suc zero ⊎ fillsOnceAt path a ≡ true
    → ∀ u → u ∈ universes vs → ∀ v → toℕ v ≡ findVarIdx u vs
    → finalize env st w a (loop env st w a o₀ is) (histCell ((v , j) , (b , k)))
      ≡ momentAt k (histState path (toℕ b) (runStream u (elaborate a) (events env st w a is)))
  kernel-hist b k which u u∈ v at-v =
    trans (kernel-bin env st w a nonempty o₀ zeroed is h∈ j at-j b k u u∈ v at-v) (same k which)
    where
      ess = runEvents u (elaborate a) (events env st w a is)

      same : ∀ k → k ≢ suc zero ⊎ fillsOnceAt path a ≡ true
           → momentAt k (binState path (toℕ b) ess)
             ≡ momentAt k (histState path (toℕ b)
                             (runStream u (elaborate a) (events env st w a is)))
      same k                (inj₂ once) =
        cong (momentAt k) (binState-checked a path once u (toℕ b) (events env st w a is))
      same zero             (inj₁ _)    =
        trans (binState-sumw path (toℕ b) ess) refl
      same (suc zero)       (inj₁ k≢)   = ⊥-elim (k≢ refl)
      same (suc (suc zero)) (inj₁ _)    =
        trans (binState-sumwx path (toℕ b) ess) refl

  -- Of a checked histogram the buffer has the whole covariance matrix: every
  -- entry off the diagonal is zero.
  module _ (once : fillsOnceAt path a ≡ true)
           u (u∈ : u ∈ universes (planVars (planOf a)))
           v (at-v : toℕ v ≡ findVarIdx u (planVars (planOf a))) where

    private
      ess = runEvents u (elaborate a) (events env st w a is)

      -- The `Σw²` cell of a bin.
      cell : Fin (nBinSlots (planOf a)) → ℚ
      cell b =
        finalize env st w a (loop env st w a o₀ is)
                 (histCell ((v , j) , (b , suc zero)))

      cell-sumw2 : ∀ b → cell b ≡ sumw2 (binState path (toℕ b) ess)
      cell-sumw2 b = kernel-bin env st w a nonempty o₀ zeroed is h∈ j at-j b (suc zero) u u∈ v at-v

    kernel-cov
      : (∀ b → cov ess (path , toℕ b) (path , toℕ b) ≡ cell b)
        × (∀ b b′ → b ≢ b′ → cov ess (path , b) (path , b′) ≡ 0ℚ)
    kernel-cov =
        kernel-diagonal u u∈ v at-v
      , checked-uncorrelated a path once u (events env st w a is)

    -- So the variance of merged bins is the sum of their `Σw²` cells.
    kernel-merged
      : ∀ {bs} → Unique bs
      → mergedSumw2 path (map toℕ bs) ess ≡ Σ[ b ← bs ] cell b
    kernel-merged {bs} unique =
      trans (uncorrelated-merged u a path (checked-uncorrelated a path once u)
               (UniqueP.map⁺ FinP.toℕ-injective unique) (events env st w a is))
        (trans (Sum.reduce-map (λ b → sumw2 (binState path b ess)) toℕ bs)
               (Sum.reduce-cong (λ b → sym (cell-sumw2 b)) bs))

-- One kernel after another on the same buffers, each with its own scratch, say
-- a batched one and then the scalar one over the rest: the bins of all the
-- events.
module _ (env : Env) {Γ : Schema} {event : ℕ → Event Γ} (st : Stores env event)
         (a : Analysis Γ) (nonempty : NonEmptyAxes a) (w w′ : Width)
         (o₀ : _) (zeroed : ∀ c → read o₀ c ≡ 0ℚ) (is is′ : List ℕ)
         {path ax} (h∈ : (path , ax) ∈ planHists (planOf a))
         (j : Fin (nHistSlots (planOf a)))
         (at-j : toℕ j ≡ findHistIdx path (planHists (planOf a)))
         (b : Fin (nBinSlots (planOf a))) (k : Fin 3) where

  kernel-bin-split
    : ∀ u → u ∈ universes (planVars (planOf a))
    → ∀ v → toℕ v ≡ findVarIdx u (planVars (planOf a))
    → finalize env st w a (loop env st w′ a (loop env st w a o₀ is) is′)
              (histCell ((v , j) , (b , k)))
      ≡ momentAt k (binState path (toℕ b)
          (runEvents u (elaborate a) (events env st w a is ++ events env st w′ a is′)))
  kernel-bin-split =
    final-bin env st w a nonempty (loop env st w′ a (loop env st w a o₀ is) is′)
              (events env st w a is ++ events env st w′ a is′)
              (loop-split env st a w w′ o₀ zeroed is is′) h∈ j at-j b k

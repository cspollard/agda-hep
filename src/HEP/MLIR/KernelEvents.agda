{-# OPTIONS --without-K --safe #-}

-- The kernel theorem against the meaning of a histogram bin, `binState`, where
-- `HEP.MLIR.Kernel.kernel-hist` is against the sum over fills. `Σy` and `Σwx`
-- of the finalized buffer are always the bin's. `Σy²` is when the histogram
-- passes `HEP.Backend.FillsOnce`; the kernels square each fill, and nothing
-- ends an event in them. There the buffer also determines every covariance
-- between bins of the histogram (`HEP.Semantics.Counters`): the kernels keep
-- none, and none is non-zero.
module HEP.MLIR.KernelEvents where

open import Data.Bool.Base using (true)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
import Data.Fin.Properties as FinP
open import Data.List.Base using (List; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
import Data.List.Relation.Unary.Unique.Propositional.Properties as UniqueP
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ; 0ℚ)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Variations using (universes)
open import HEP.Backend.Plan
open import HEP.Backend.FillsOnce using (fillsOnceAt)
open import HEP.Category.Fold using (sumw2)
open import HEP.Core.Program using (binState; runEvents)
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
         (o₀ : _) (zeroed : ∀ c → read o₀ c ≡ Data.Rational.Base.0ℚ) (is : List ℕ)
         {path ax} (h∈ : (path , ax) ∈ planHists (planOf a))
         (j : Fin (nHistSlots (planOf a)))
         (at-j : toℕ j ≡ findHistIdx path (planHists (planOf a))) where

  private
    vs = planVars (planOf a)

  module _ (b : Fin (nBinSlots (planOf a))) where

    -- `Σy` and `Σwx`, for every analysis.
    kernel-bin-linear
      : ∀ (k : Fin 3) → k ≢ suc zero
      → ∀ u → u ∈ universes vs → ∀ v → toℕ v ≡ findVarIdx u vs
      → finalize env st w a (loop env st w a o₀ is) (histCell ((v , j) , (b , k)))
        ≡ momentAt k (binState path (toℕ b) (runEvents u (elaborate a) (events env st w a is)))
    kernel-bin-linear zero _ u u∈ v at-v =
      trans (kernel-hist env st w a nonempty o₀ zeroed is h∈ j at-j b zero u u∈ v at-v)
            (sym (binState-sumw path (toℕ b) (runEvents u (elaborate a) (events env st w a is))))
    kernel-bin-linear (suc zero) k≢ = ⊥-elim (k≢ refl)
    kernel-bin-linear (suc (suc zero)) _ u u∈ v at-v =
      trans (kernel-hist env st w a nonempty o₀ zeroed is h∈ j at-j b (suc (suc zero)) u u∈ v at-v)
            (sym (binState-sumwx path (toℕ b) (runEvents u (elaborate a) (events env st w a is))))

    -- All three moments, where no event fills a bin of the histogram twice.
    kernel-bin
      : fillsOnceAt path a ≡ true → ∀ (k : Fin 3)
      → ∀ u → u ∈ universes vs → ∀ v → toℕ v ≡ findVarIdx u vs
      → finalize env st w a (loop env st w a o₀ is) (histCell ((v , j) , (b , k)))
        ≡ momentAt k (binState path (toℕ b) (runEvents u (elaborate a) (events env st w a is)))
    kernel-bin once k u u∈ v at-v =
      trans (kernel-hist env st w a nonempty o₀ zeroed is h∈ j at-j b k u u∈ v at-v)
            (cong (momentAt k)
                  (sym (binState-checked a path once u (toℕ b) (events env st w a is))))

  -- The covariance matrix of a checked histogram. The diagonal is in the
  -- buffer, and every other entry is zero.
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
      cell-sumw2 b = kernel-bin b once (suc zero) u u∈ v at-v

    kernel-cov
      : (∀ b → cov ess (path , toℕ b) (path , toℕ b) ≡ cell b)
        × (∀ b b′ → b ≢ b′ → cov ess (path , b) (path , b′) ≡ 0ℚ)
    kernel-cov =
        (λ b → trans (cov-diagonal path (toℕ b) ess) (sym (cell-sumw2 b)))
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

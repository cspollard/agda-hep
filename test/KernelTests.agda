{-# OPTIONS --without-K --safe #-}

-- The hypotheses of the kernel theorem can be met: the toy events as columns,
-- and the demo analysis. (Numbers are compared in `make rt-test`; evaluating
-- the model on them inside Agda runs out of memory.)
module KernelTests where

open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Rational.Base using (ℚ; 0ℚ)
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import HEP.DSL.Types
open import HEP.Examples.Toy
open import HEP.MLIR.Sig using (batch)
open import HEP.MLIR.Model using (Env)
open import HEP.MLIR.Correct using (Stores)
open import HEP.MLIR.Kernel

private

  event : ℕ → Event Toy
  event = pick demoEvents
    where
      pick : List (Event Toy) → ℕ → Event Toy
      pick []       _       = toyEvent 0 0 0 false false
      pick (e ∷ _)  zero    = e
      pick (_ ∷ es) (suc i) = pick es i

  numCol : String → ℕ → ℚ
  numCol "pt" i = lookupRow (row (event i)) here
  numCol _    i = lookupRow (row (event i)) (there here)

  boolCol : String → ℕ → Bool
  boolCol "pass_trig" i = lookupRow (row (event i)) (there (there here))
  boolCol _           i = lookupRow (row (event i)) (there (there (there here)))

  env : Env
  env = record
    { numCol = numCol ; boolCol = boolCol ; wgtCol = λ i → weight (event i)
    ; nllPois = λ _ _ → 0ℚ ; nllGauss = λ _ → 0ℚ }

  stores : Stores env event
  stores = record { storesNum = nums′ ; storesBool = bools′ ; storesWgt = λ _ → refl }
    where
      nums′ : ∀ (r : Ref Toy BTy.num) j
          → Env.numCol env (refName r) j ≡ lookupRow (row (event j)) r
      nums′ here         j = refl
      nums′ (there here) j = refl
      nums′ (there (there (there (there ())))) j

      bools′ : ∀ (r : Ref Toy BTy.bool) j
           → Env.boolCol env (refName r) j ≡ lookupRow (row (event j)) r
      bools′ (there (there here))         j = refl
      bools′ (there (there (there here))) j = refl
      bools′ (there (there (there (there ()))))  j

  nonempty : NonEmptyAxes demoAnalysis
  nonempty = refl ∷ refl ∷ refl ∷ refl ∷ []

-- So the theorem applies to it: scalar or batched, any range of iterations, any
-- zeroed buffers.
demo-hist = kernel-hist env stores (batch 8) demoAnalysis nonempty
demo-cut  = kernel-cut env stores (batch 8) demoAnalysis nonempty

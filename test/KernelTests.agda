{-# OPTIONS --without-K --safe #-}

-- The hypotheses of the kernel theorem can be met: the toy events as columns,
-- and the demo analysis. (Numbers are compared in `make rt-test`; evaluating
-- the model on them inside Agda runs out of memory.)
module KernelTests where

open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_; map; concat)
open import Data.List.Properties using (map-cong)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Rational.Base using (ℚ; 0ℚ)
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong₂)

open import HEP.DSL.Types
open import HEP.Examples.Toy
open import HEP.Backend.FillsOnce using (fillsOnceAt)
open import HEP.MLIR.Model using (Env; objectsOf)
open import HEP.Core.Ragged using (range; objectAt; offset; nthOr; nthOr-map; slice-flat)
open import HEP.Examples.Jets
open import HEP.MLIR.Correct using (Stores)
open import HEP.MLIR.Input using (Holds; stores)
open import HEP.MLIR.Kernel
open import HEP.MLIR.KernelEvents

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
    ; offCol = λ _ _ → 0 ; objNum = λ _ _ _ → 0ℚ ; objBool = λ _ _ _ → false
    ; nllPois = λ _ _ → 0ℚ ; nllGauss = λ _ → 0ℚ }

  stored : Stores env event
  stored = record { storesNum = nums′ ; storesBool = bools′ ; storesWgt = λ _ → refl
                  ; storesObjs = none }
    where
      nums′ : ∀ (r : Ref Toy (val BTy.num)) j
          → Env.numCol env (refName r) j ≡ lookupRow (row (event j)) r
      nums′ here         j = refl
      nums′ (there here) j = refl
      nums′ (there (there (there (there ())))) j

      bools′ : ∀ (r : Ref Toy (val BTy.bool)) j
           → Env.boolCol env (refName r) j ≡ lookupRow (row (event j)) r
      bools′ (there (there here))         j = refl
      bools′ (there (there (there here))) j = refl
      bools′ (there (there (there (there ()))))  j

      -- The toy schema has no collections.
      none : ∀ {m fs} (r : Ref Toy (objs m fs)) i
           → objects (row (event i)) r
             ≡ map (objectAt fs (Env.objNum env (refName r)) (Env.objBool env (refName r)))
                   (objectsOf env (refName r) m i)
      none (there (there (there (there ())))) i

  nonempty : NonEmptyAxes demoAnalysis
  nonempty = refl ∷ refl ∷ refl ∷ refl ∷ []

-- So the theorem applies to it: any range of iterations, any zeroed
-- buffers.
demo-bin  = kernel-bin env stored demoAnalysis nonempty
demo-cut  = kernel-cut env stored demoAnalysis nonempty
-- And where it is the sum over fills.
demo-hist = kernel-hist env stored demoAnalysis nonempty

------------------------------------------------------------------------
-- Collections: any input of jet events, with any number of jets, flattened into
-- ragged arrays
------------------------------------------------------------------------

module Columnar (es : List (RawEvent Jets)) where
  private
    none : RawEvent Jets
    none = jetInput 0 0 [] false

    jetEventAt : ℕ → RawEvent Jets
    jetEventAt = nthOr none es

    jetsIn : RawEvent Jets → List (ORow JetFields)
    jetsIn e = lookupRaw (rowʳ e) (there here)

    pt : ORow JetFields → ℚ
    pt (x ∷ _ ∷ []) = x

    btag : ORow JetFields → Bool
    btag (_ ∷ b ∷ []) = b

    xss : List (List (ORow JetFields))
    xss = map jetsIn es

    flat : List (ORow JetFields)
    flat = concat xss

  -- One flat array per field, and offsets.
  columns : Env
  columns = record
    { numCol  = λ _ i → lookupRaw (rowʳ (jetEventAt i)) here
    ; boolCol = λ _ i → lookupRaw (rowʳ (jetEventAt i)) (there (there here))
    ; wgtCol  = λ i → weightʳ (jetEventAt i)
    ; offCol  = λ _ → offset xss
    ; objNum  = λ _ _ → nthOr 0ℚ (map pt flat)
    ; objBool = λ _ _ → nthOr false (map btag flat)
    ; nllPois = λ _ _ → 0ℚ
    ; nllGauss = λ _ → 0ℚ
    }

  private
    dflt : ORow JetFields
    dflt = 0ℚ ∷ false ∷ []

    object : ∀ j → objectAt JetFields (λ _ → nthOr 0ℚ (map pt flat))
                                      (λ _ → nthOr false (map btag flat)) j
                   ≡ nthOr dflt flat j
    object j =
      trans (cong₂ (λ x b → x ∷ b ∷ [])
                   (nthOr-map pt dflt flat j) (nthOr-map btag dflt flat j))
            (eta (nthOr dflt flat j))
      where
        eta : ∀ (o : ORow JetFields) → pt o ∷ btag o ∷ [] ≡ o
        eta (_ ∷ _ ∷ []) = refl

    slices : ∀ i → jetsIn (jetEventAt i)
                   ≡ map (objectAt JetFields (λ _ → nthOr 0ℚ (map pt flat))
                                             (λ _ → nthOr false (map btag flat)))
                         (range (offset xss i) (offset xss (suc i)))
    slices i = sym
      (trans (map-cong object (range (offset xss i) (offset xss (suc i))))
        (trans (slice-flat dflt xss i) (nthOr-map jetsIn none es i)))

  holds : Holds columns jetEventAt
  holds = record
    { holdsNum  = nums″
    ; holdsBool = bools″
    ; holdsWgt  = λ _ → refl
    ; holdsObjs = jets′
    }
    where
      nums″ : ∀ (r : Ref Jets (val BTy.num)) i
            → Env.numCol columns (refName r) i ≡ lookupRaw (rowʳ (jetEventAt i)) r
      nums″ here i = refl
      nums″ (there (there (there ()))) i

      bools″ : ∀ (r : Ref Jets (val BTy.bool)) i
             → Env.boolCol columns (refName r) i ≡ lookupRaw (rowʳ (jetEventAt i)) r
      bools″ (there (there here)) i = refl
      bools″ (there (there (there ()))) i

      jets′ : ∀ {m fs} (r : Ref Jets (objs m fs)) i
              → lookupRaw (rowʳ (jetEventAt i)) r
                ≡ map (objectAt fs (Env.objNum columns (refName r))
                                   (Env.objBool columns (refName r)))
                      (range (Env.offCol columns (refName r) i)
                           (Env.offCol columns (refName r) (suc i)))
      jets′ (there here) i = slices i
      jets′ (there (there (there ()))) i

  private
    nonemptyJets : NonEmptyAxes jetAnalysis
    nonemptyJets =
      refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ refl
      ∷ refl ∷ refl ∷ []

  -- So the kernel theorems apply to the jet analysis, on the events truncated. Its loop over jets fills
  -- one histogram many times per event, and the bin is right all the same.
  jets-bin = kernel-bin columns (stores holds) jetAnalysis nonemptyJets

  _ : fillsOnceAt "jet/pt" jetAnalysis ≡ false
  _ = refl

  -- Two runs on one pair of buffers.
  jets-split = kernel-bin-split columns (stores holds) jetAnalysis nonemptyJets

  jets-cut  = kernel-cut columns (stores holds) jetAnalysis

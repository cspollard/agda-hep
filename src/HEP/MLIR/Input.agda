{-# OPTIONS --without-K --safe #-}

-- The input of a kernel, with any number of objects in an event, and the events
-- that are read of it: `HEP.DSL.Types.truncate` of each. The kernels do that by
-- their loops, which stop at the maximum, so nothing is copied (`stores`).
module HEP.MLIR.Input where

open import Data.List.Base using (map; take)
open import Data.List.Properties using (take-map)
open import Data.Nat.Base using (ℕ; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

open import HEP.DSL.Types
open import HEP.Core.Ragged using (range; range-take; objectAt)
open import HEP.MLIR.Model using (Env; objectsOf)

-- The columns hold the events that are read: the structure-of-arrays view of the
-- input.
record Stores {Γ} (env : Env) (event : ℕ → Event Γ) : Set where
  field
    storesNum  : ∀ (r : Ref Γ (val num)) j
               → Env.numCol env (refName r) j ≡ lookupRow (row (event j)) r
    storesBool : ∀ (r : Ref Γ (val bool)) j
               → Env.boolCol env (refName r) j ≡ lookupRow (row (event j)) r
    storesWgt  : ∀ j → Env.wgtCol env j ≡ weight (event j)
    storesObjs : ∀ {m fs} (r : Ref Γ (objs m fs)) i
               → objects (row (event i)) r
                 ≡ map (objectAt fs (Env.objNum env (refName r))
                                    (Env.objBool env (refName r)))
                       (objectsOf env (refName r) m i)

open Stores public

-- The columns hold the input: a collection is all the objects that an event owns.
record Holds {Γ} (env : Env) (input : ℕ → RawEvent Γ) : Set where
  field
    holdsNum  : ∀ (r : Ref Γ (val num)) i
              → Env.numCol env (refName r) i ≡ lookupRaw (rowʳ (input i)) r
    holdsBool : ∀ (r : Ref Γ (val bool)) i
              → Env.boolCol env (refName r) i ≡ lookupRaw (rowʳ (input i)) r
    holdsWgt  : ∀ i → Env.wgtCol env i ≡ weightʳ (input i)
    holdsObjs : ∀ {m fs} (r : Ref Γ (objs m fs)) i
              → lookupRaw (rowʳ (input i)) r
                ≡ map (objectAt fs (Env.objNum env (refName r)) (Env.objBool env (refName r)))
                      (range (Env.offCol env (refName r) i) (Env.offCol env (refName r) (suc i)))

open Holds public

-- Then what the kernels read of them is the truncated events.
stores : ∀ {Γ env} {input : ℕ → RawEvent Γ}
       → Holds env input → Stores env (λ i → truncate (input i))
stores {env = env} {input} h = record
  { storesNum  = λ r i → trans (holdsNum h r i) (sym (truncate-val (rowʳ (input i)) r))
  ; storesBool = λ r i → trans (holdsBool h r i) (sym (truncate-val (rowʳ (input i)) r))
  ; storesWgt  = holdsWgt h
  ; storesObjs = λ {m} r i →
      trans (truncate-objs (rowʳ (input i)) r)
        (trans (cong (take m) (holdsObjs h r i))
          (trans (take-map m _) (cong (map _) (range-take m _ _))))
  }

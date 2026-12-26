{-# OPTIONS --without-K --safe #-}

-- What remains to be proved of the trial kernels (`docs/roadmap.md`), as a type:
-- nothing here has a proof. `Correct` says that the lowered update of one event
-- adds, to each cell of each output computed at a point, what the specification
-- says for the event truncated to the maxima of the schema, and changes nothing
-- else in a way that matters: the scratch is zero again. The columns hold any
-- input (`HEP.MLIR.Input.Holds`), as for the kernels that `compile` prints.
--
-- Proved towards it: that the accumulations it needs do this
-- (`HEP.Semantics.Accumulate`), that the slots suffice (`HEP.Semantics.Bounded`),
-- and that the lowered expressions, folds, scopes and ranges of
-- `HEP.MLIR.Trial.Lower` have their values, on the truncated event
-- (`HEP.MLIR.Trial.Scopes`). Missing is that the rest of the lowered terms are
-- those accumulations, as `HEP.MLIR.Correct` proves for the kernels that
-- `compile` prints. Until then `Correct` is only tested (`make trial`).
module HEP.MLIR.Trial.Statement where

open import Data.Nat.Base using (ℕ; _+_; _*_; _<_)
open import Data.Bool.Base using (Bool; true; false; not; _∧_; if_then_else_)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.List.Base using (List; []; _∷_; concatMap; length; upTo; zip)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ) renaming (_+_ to _+ℚ_)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
open import Data.Vec.Base using (lookup)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable.Core using (yes; no; does)

open import Syntax.Ty using (f64)

open import HEP.DSL.Types
open import HEP.DSL.Analysis using (Analysis)
open import HEP.DSL.Dependence using (sameHist)
open import HEP.DSL.Output using (Written; inputs; keeps; cells)
open import HEP.DSL.Point using (Point)
open import HEP.DSL.Variations using (universes)
open import HEP.Backend.Accumulation using (Kindᵒ; binsᵏ; rowᵏ; foldᵏ; kindᵒ; sameKind)
open import HEP.Backend.Plan using (planOf; planVars; nVarSlots)
open import HEP.Semantics.Output using (Record; keptʳ; at)
open import HEP.Semantics.Run using (of)
open import HEP.Semantics.Specification using (meaningEvent)
open import HEP.Semantics.Written using (output; size)
open import HEP.MLIR.Input using (Holds)
open import HEP.MLIR.Model using (Env)
open import HEP.MLIR.Trial.Lower
open import HEP.MLIR.Trial.Model using (sem) renaming (at to cell)

-- The values a record keeps for an output, whatever its kind. For each kind it
-- is `valuesAt`, `tickedAt` or `keptAt` of the specification.
keptBy : (o : Slot) → Record → List (ℚ × ORow (Slot.fields o))
keptBy o (keptʳ p n {zs} o′ y w) with zs ≟ᶠˢ Slot.fields o
... | no _     = []
... | yes refl = if sameKind (kindᵒ o′) (Slot.kind o) ∧ here′ (Slot.kind o) then (w , y) ∷ [] else []
  where
    here′ : Kindᵒ → Bool
    here′ rowᵏ = sameHist (at p) (Slot.place o) ∧ sameHist n (Slot.label o)
    here′ _    = sameHist (joinPath (at p) n) (Slot.label o)

-- The inputs of an output, among those of the run.
inputsFrom : (ℕ → ℚ) → ∀ fs → ℕ → ORow fs
inputsFrom θ []                k = []
inputsFrom θ ((_ , num) ∷ fs)  k = θ k ∷ inputsFrom θ fs (k + 1)
inputsFrom θ ((_ , bool) ∷ fs) k = not (does (θ k ℚP.≟ 0ℚ)) ∷ inputsFrom θ fs (k + 1)

module _ {Γ} (a : Analysis Γ) where
  open Kernel a

  -- An analysis must have one written output to a name, on one type of values,
  -- and no axis without bins, as `HEP.Backend.Check` demands of histograms.
  Correct : (Checked : Set) → Set
  Correct Checked =
      Checked
    → ∀ env (input : ℕ → RawEvent Γ) θ → Holds env input
    → ∀ i out scratch slots pcells pweights
    → (∀ k → cell {Sizes.scratches sizes} {f64} scratch k ≡ 0ℚ)
    → let after = sem env θ update (i , (((out , scratch) , slots) , (pcells , pweights)))
          out′  = proj₁ (proj₁ (proj₁ after)) in
      -- The scratch is zero again.
      (∀ k → cell {Sizes.scratches sizes} {f64} (proj₂ (proj₁ (proj₁ after))) k ≡ 0ℚ)
      -- Number `j` of cell `c` of the output `o`, at the point `u`.
    × (∀ {v u} → (v , u) ∈ zip (upTo (nVarSlots (planOf a))) (universes (planVars (planOf a)))
       → ∀ {o} → o ∈ computed v u
       → ∀ c → c < size (cells (Slot.what o)) → ∀ (j : Fin (length (keeps (Slot.what o))))
       → let W = Slot.what o
             k = Slot.from o + v * Slot.span o + c * length (keeps W) + toℕ j in
         cell {Sizes.outs sizes} {f64} out′ k
         ≡ cell {Sizes.outs sizes} {f64} out k
           +ℚ lookup (of (output W (inputsFrom θ (inputs W) (Slot.θ₀ o)))
                         (concatMap (keptBy o) (meaningEvent u a (truncate (input i)))) c) j)

{-# OPTIONS --without-K --safe #-}

-- The kernels against the specification (`HEP.Semantics.Specification`), for
-- an analysis that `compile` accepts. These are corollaries of `kernel-bin` and
-- `kernel-cut` (`HEP.MLIR.Kernel`), which speak of the core program, and of
-- what the core holds (`HEP.Semantics.Meaning.Core`): after zeroed buffers, a
-- loop over some events and the copy of the nominal slots,
--
--   * `kernel-bin-spec`: every cell of a histogram holds that moment of the
--     bin's content on those events;
--   * `kernel-cut-spec`: every cell of the cutflow holds that field of its
--     row's count on those events.
--
-- As there, this is about the model of the operations (`HEP.MLIR.Model`); the
-- printed text is only tested (`make rt-test`).
module HEP.MLIR.KernelSpec where

open import Data.Fin.Base using (Fin; toℕ)
open import Data.List.Base using (List; lookup)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (Maybe)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ)
open import Data.String.Base using (String)
open import Data.Sum.Base using (inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; trans; cong)

open import HEP.DSL.Types
open import HEP.DSL.Analysis using (Analysis)
open import HEP.DSL.Sites using (cutSites)
open import HEP.DSL.Param using (Param)
open import HEP.DSL.Variations using (Universe; universes)
open import HEP.Backend.Plan
open import HEP.Semantics.Specification using (binContent; rowContent)
open import HEP.Semantics.Meaning.Core using (binState-content; cutState-content)
open import HEP.MLIR.Sig
open import HEP.MLIR.Model
open import HEP.MLIR.LowerAnalysis using (nCuts)
open import HEP.MLIR.Compile using (compile)
open import HEP.MLIR.CompileProofs using (compiled-check; checked-axes; checked-rows)
open import HEP.MLIR.Correct using (Stores)
import HEP.MLIR.Kernel as Kernel

open import Codegen.Correct ΣHEP V using (SetsCC)
open import Syntax.Free.Universal ΣHEP SetsCC V using (⟦_⟧ₒ)

module _ (env : Env) {Γ : Schema} {event : ℕ → Event Γ} (st : Stores env event)
         (w : Width) (a : Analysis Γ)
         {batch : Maybe ℕ} {name mlir : String}
         (compiled : compile batch name a ≡ inj₂ mlir) where

  private
    p : Plan
    p = planOf a

    vs : List Param
    vs = planVars p

    ok = compiled-check batch name a compiled

  module _ (o₀ : ⟦ OutObj p (nCuts a) ⟧ₒ) (zeroed : ∀ c → read o₀ c ≡ 0ℚ) (is : List ℕ) where

    private
      o = Kernel.loop env st w a o₀ is
      es = Kernel.events env st w a is

    module _ {path : String} {ax : Axis} (h∈ : (path , ax) ∈ planHists p)
             (j : Fin (nHistSlots p)) (at-j : toℕ j ≡ findHistIdx path (planHists p))
             (b : Fin (nBinSlots p)) (k : Fin 3) where

      kernel-bin-spec
        : ∀ u → u ∈ universes vs → ∀ v → toℕ v ≡ findVarIdx u vs
        → Kernel.finalize env st w a o (histCell ((v , j) , (b , k)))
          ≡ momentAt k (binContent u a path (toℕ b) es)
      kernel-bin-spec u u∈ v at-v =
        trans (Kernel.kernel-bin env st w a (checked-axes a ok) o₀ zeroed is
                 h∈ j at-j b k u u∈ v at-v)
              (cong (momentAt k) (binState-content a u path (toℕ b) es))

    module _ (j : Fin (nCuts a)) (f : Fin 4) where

      kernel-cut-spec
        : ∀ u → u ∈ universes vs → ∀ v → toℕ v ≡ findVarIdx u vs
        → Kernel.finalize env st w a o (cutCell ((v , j) , f))
          ≡ fieldAt f (rowContent u a (lookup (cutSites "" a) j) es)
      kernel-cut-spec u u∈ v at-v =
        trans (Kernel.kernel-cut env st w a (checked-axes a ok) o₀ zeroed is
                 j f u u∈ v at-v)
              (cong (fieldAt f) (cutState-content a (checked-rows a ok) u es j))

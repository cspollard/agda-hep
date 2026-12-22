{-# OPTIONS --without-K --safe #-}

-- What an analysis that compiles satisfies: the hypothesis of the kernel
-- theorem about axes, no scale factor inside itself, and distinct keys for the
-- cutflow rows (`checked-rows`).
module HEP.MLIR.CompileProofs where

open import Data.Bool.Base using (true)
open import Data.List.Base using (List; []; _∷_; _++_; map; deduplicate; deduplicateᵇ)
open import Data.List.Properties using (++-conicalˡ; ++-conicalʳ)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Maybe.Base using (Maybe)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_×_; _,_; proj₂; uncurry)
open import Data.String.Base using (String)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import HEP.DSL.Types using (Axis; mkAxis)
open import HEP.DSL.Analysis using (Analysis)
open import HEP.Backend.Check
open import HEP.Backend.Static using (reapplied)
open import HEP.Backend.Cutflow using (cutSites)
open import HEP.Backend.CheckProofs using (unrepeated)
open import HEP.Core.Program using (histSites)
open import HEP.Core.Elaborate using (elaborate)
open import HEP.MLIR.Model using (nonEmpty)
open import HEP.MLIR.Kernel using (NonEmptyAxes)
open import HEP.MLIR.Compile

private
  -- A list of problems made from another is empty only if that one is.
  none : ∀ {A : Set} (f : A → Problem) xs → map f xs ≡ [] → xs ≡ []
  none f [] _ = refl

  dedup : ∀ {A : Set} (_==_ : A → A → _) xs → deduplicateᵇ _==_ xs ≡ [] → xs ≡ []
  dedup _ [] _ = refl

  dedup≡ : ∀ {A : Set} (_≟_ : DecidableEquality A) xs → deduplicate _≟_ xs ≡ [] → xs ≡ []
  dedup≡ _ [] _ = refl

  binned : ∀ sites → noBins sites ≡ []
         → All (λ s → nonEmpty (proj₂ s) ≡ true) sites
  binned [] _ = []
  binned ((_ , mkAxis (suc _) _ _) ∷ sites) q = refl ∷ binned sites q

compiled-check : ∀ {Γ} b name (a : Analysis Γ) {mlir}
               → compile b name a ≡ inj₂ mlir → check a ≡ []
compiled-check b name a q with problems b name a in eq
... | [] = ++-conicalʳ (batchProblems b) _ (++-conicalʳ (kernelNameProblems name) _ eq)

module _ {Γ} (a : Analysis Γ) (ok : check a ≡ []) where
  private
    -- The parts of `check`, from the left.
    rest₁ : labelProblems a ++ sfProblems a ++ clashProblems a ++ axisProblems a
              ++ rowProblems a ≡ []
    rest₁ = ++-conicalʳ (schemaProblems Γ) _ ok

    rest₂ : sfProblems a ++ clashProblems a ++ axisProblems a ++ rowProblems a ≡ []
    rest₂ = ++-conicalʳ (labelProblems a) _ rest₁

  checked-sf : reapplied [] a ≡ []
  checked-sf = dedup _ _ (none duplicateSF _ (++-conicalˡ (sfProblems a) _ rest₂))

  private
    rest₃ : axisProblems a ++ rowProblems a ≡ []
    rest₃ = ++-conicalʳ (clashProblems a) _ (++-conicalʳ (sfProblems a) _ rest₂)

  checked-axes : NonEmptyAxes a
  checked-axes =
    binned _ (dedup _ _ (none emptyAxis _ (++-conicalˡ (axisProblems a) _ rest₃)))

  -- No two cutflow rows have the same channel path and name.
  checked-rows : Unique (cutSites "" a)
  checked-rows =
    unrepeated _≟ᵏ_ _ (dedup≡ _ _ (none (uncurry repeatedRow) _
      (++-conicalʳ (axisProblems a) _ rest₃)))

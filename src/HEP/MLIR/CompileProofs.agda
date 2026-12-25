{-# OPTIONS --without-K --safe #-}

-- What an analysis that compiles satisfies: the hypothesis of the kernel
-- theorem about axes, no scale factor inside itself, distinct keys for the
-- cutflow rows (`checked-rows`), and no written output (`checked-lowered`,
-- `checked-records`).
module HEP.MLIR.CompileProofs where

open import Data.Bool.Base using (true)
open import Data.List.Base using (List; []; _∷_; _++_; map; deduplicate; deduplicateᵇ)
open import Data.List.Properties using (++-conicalˡ; ++-conicalʳ)
open import Data.List.Relation.Unary.All using (All; []; _∷_; universal)
open import Data.List.Relation.Unary.All.Properties using (++⁺; concat⁺; map⁺)
open import Data.Empty using (⊥)
open import Data.Unit.Base using (⊤; tt)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Maybe.Base using (Maybe)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_×_; _,_; proj₂; uncurry)
open import Data.String.Base using (String)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)

open import HEP.DSL.Types using (Axis; mkAxis)
open import HEP.DSL.Analysis using (Analysis; empty; _∥_; module FreeAnalyses)
open import HEP.DSL.Generators using (Leaf; histᵍ; tallyᵍ; belowᵍ)
open import HEP.Semantics.Generators using (gen)
open import HEP.Semantics.Weighted using (_·_)
open import HEP.Semantics.Output using (records)
open import HEP.Semantics.Meaning
  using (Record; filled; ticked; noted; meaning; meaning-none; meaning-∥; meaning-leaf; meaning-act)
open import HEP.Backend.Check
open import HEP.Backend.Static using (reapplied)
open import HEP.DSL.Sites using (cutSites)
open import HEP.Backend.CheckProofs using (unrepeated)
open import HEP.Core.Program using (histSites)
open import HEP.Core.Elaborate using (elaborate)
open import HEP.MLIR.Model using (nonEmpty)
open import HEP.MLIR.Kernel using (NonEmptyAxes)
open import HEP.MLIR.Compile

open FreeAnalyses using (leaf; act)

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
              ++ rowProblems a ++ outputProblems a ≡ []
    rest₁ = ++-conicalʳ (schemaProblems Γ) _ ok

    rest₂ : sfProblems a ++ clashProblems a ++ axisProblems a ++ rowProblems a
              ++ outputProblems a ≡ []
    rest₂ = ++-conicalʳ (labelProblems a) _ rest₁

  checked-sf : reapplied [] a ≡ []
  checked-sf = dedup _ _ (none duplicateSF _ (++-conicalˡ (sfProblems a) _ rest₂))

  private
    rest₃ : axisProblems a ++ rowProblems a ++ outputProblems a ≡ []
    rest₃ = ++-conicalʳ (clashProblems a) _ (++-conicalʳ (sfProblems a) _ rest₂)

  checked-axes : NonEmptyAxes a
  checked-axes =
    binned _ (dedup _ _ (none emptyAxis _ (++-conicalˡ (axisProblems a) _ rest₃)))

  -- No two cutflow rows have the same channel path and name.
  checked-rows : Unique (cutSites "" a)
  checked-rows =
    unrepeated _≟ᵏ_ _ (dedup≡ _ _ (none (uncurry repeatedRow) _
      (++-conicalˡ (rowProblems a) _ (++-conicalʳ (axisProblems a) _ rest₃))))

  -- No value is kept for a written output (`checked-records`).
  checked-lowered : unlowered "" a ≡ []
  checked-lowered =
    none notLowered _ (++-conicalʳ (rowProblems a) _ (++-conicalʳ (axisProblems a) _ rest₃))

-- So every record of a compiled analysis is one the core emits for: what
-- `HEP.Semantics.Meaning.Core.emissionsOf` leaves out does not occur.
Lowered : Record → Set
Lowered (filled _ _ _ _ _) = ⊤
Lowered (ticked _ _ _ _)   = ⊤
Lowered (noted _ _ _ _ _)  = ⊥

private
  leaf-lowered : ∀ {Γ} p (l : Leaf Γ) → unlowered p (leaf l) ≡ [] → ∀ u q r
               → All Lowered (records u l q r)
  leaf-lowered p (histᵍ _ _ _) _ u q r = tt ∷ []
  leaf-lowered p (tallyᵍ _ _)  _ u q r = tt ∷ []

checked-records : ∀ {Γ} (a : Analysis Γ) p → unlowered p a ≡ [] → ∀ u w r
                → All Lowered (meaning u a w r)
checked-records empty     p _  u w r = subst (All Lowered) (sym (meaning-none u w r)) []
checked-records (a ∥ b)   p ok u w r =
  subst (All Lowered) (sym (meaning-∥ u a b w r))
    (++⁺ (checked-records a p (++-conicalˡ (unlowered p a) _ ok) u w r)
         (checked-records b p (++-conicalʳ (unlowered p a) _ ok) u w r))
checked-records (leaf l)  p ok u w r =
  subst (All Lowered) (sym (meaning-leaf u l w r)) (leaf-lowered p l ok u w r)
checked-records (act g a) p ok u w r =
  subst (All Lowered) (sym (meaning-act u g a w r))
    (concat⁺ (map⁺ (universal
      (λ (v , x) → checked-records a (belowᵍ p g) ok u (w · v) x) (gen u g r))))

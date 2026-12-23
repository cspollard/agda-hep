{-# OPTIONS --without-K --safe #-}

-- What a renaming does to `meaning`: if `r` reads `r′` through `ρ`
-- (`HEP.Semantics.Reads`), then `renameᵃ ρ a` means on `r` what `a` means on
-- `r′`, record for record and in the same order (`meaning-rename`). This is the one
-- induction on analyses about renaming that the fills, bins and streams need
-- (`HEP.Semantics.Rename`): a renaming is not a step, since it also changes the
-- expressions under a loop.
module HEP.Semantics.Meaning.Rename where

open import Data.List.Base using ([]; _∷_; _++_; map; concatMap)
open import Data.List.Relation.Binary.Pointwise using (Pointwise; []; _∷_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Generators using (renameˡ; renameᵍ; genʳ; underᵍ)
open import HEP.DSL.Rename
open import HEP.DSL.Variations using (Universe)
open import HEP.Semantics.Reads
open import HEP.Semantics.Constructs using (payload-rename; gen-rename; Renames)
open import HEP.Semantics.Generators using (gen)
open import HEP.Semantics.Output using (place)
open import HEP.Semantics.Weighted using (_·_)
open import HEP.Semantics.Meaning

open FreeAnalyses using (leaf; act)

private variable
  Γ Δ : Schema

meaning-rename : ∀ u (ρ : Ren Γ Δ) r r′ → Reads ρ r r′ → (a : Analysis Δ) → ∀ w
            → meaning u (renameᵃ ρ a) w r ≡ meaning u a w r′
meaning-rename u ρ r r′ q empty w = trans (meaning-none u w r) (sym (meaning-none u w r′))
meaning-rename u ρ r r′ q (a ∥ b) w =
  trans (meaning-∥ u (renameᵃ ρ a) (renameᵃ ρ b) w r)
    (trans (cong₂ _++_ (meaning-rename u ρ r r′ q a w) (meaning-rename u ρ r r′ q b w))
           (sym (meaning-∥ u a b w r′)))
meaning-rename u ρ r r′ q (leaf l) w =
  trans (meaning-leaf u (renameˡ ρ l) w r)
    (trans (cong (map (place (proj₁ w) (proj₂ w))) (payload-rename u ρ r r′ q l))
           (sym (meaning-leaf u l w r′)))
meaning-rename u ρ r r′ q (act g a) w =
  trans (meaning-act u g′ (renameᵃ ρ′ a) w r)
    (trans (over (gen u g′ r) (gen u g r′) (gen-rename u ρ r r′ q g))
           (sym (meaning-act u g a w r′)))
  where
    g′ = genʳ (renameᵍ ρ g)
    ρ′ = underᵍ (renameᵍ ρ g)

    over : ∀ m m′ → Pointwise (Renames ρ′) m m′
         → concatMap (λ (v , x) → meaning u (renameᵃ ρ′ a) (w · v) x) m
           ≡ concatMap (λ (v , x) → meaning u a (w · v) x) m′
    over [] [] [] = refl
    over ((v , x) ∷ m) ((_ , x′) ∷ m′) ((refl , reads) ∷ rest) =
      cong₂ _++_ (meaning-rename u ρ′ x x′ reads a (w · v)) (over m m′ rest)

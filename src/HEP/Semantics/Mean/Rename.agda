{-# OPTIONS --without-K --safe #-}

-- What a renaming does to `mean`: if `r` reads `r′` through `ρ`
-- (`HEP.Semantics.Reads`), then `renameᵃ ρ a` means on `r` what `a` means on
-- `r′`, record for record and in the same order (`mean-rename`). This is the one
-- induction on analyses about renaming that the fills, bins and streams need
-- (`HEP.Semantics.Rename`): a renaming is not a step, since it also changes the
-- expressions under a loop.
module HEP.Semantics.Mean.Rename where

open import Data.Bool.Base using (if_then_else_)
open import Data.List.Base using ([]; [_]; _++_; concatMap)
import Data.List.Properties as LP
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (_*_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Generators using (histᵍ; tallyᵍ)
open import HEP.DSL.Rename
open import HEP.DSL.Arrow using (renameArr)
open import HEP.Backend.Eval using (evalExprs)
open import HEP.DSL.Variations using (Universe)
open import HEP.Semantics.Reads
open import HEP.Semantics.Arrow using (arrow-rename)
open import HEP.Semantics.Mean

open FreeAnalyses using (leaf)

private variable
  Γ Δ : Schema

mean-rename : ∀ u (ρ : Ren Γ Δ) r r′ → Reads ρ r r′ → (a : Analysis Δ) → ∀ w
            → mean u (renameᵃ ρ a) w r ≡ mean u a w r′
mean-rename u ρ r r′ q empty w = trans (mean-none u w r) (sym (mean-none u w r′))
mean-rename u ρ r r′ q (a ∥ b) w =
  trans (mean-∥ u (renameᵃ ρ a) (renameᵃ ρ b) w r)
    (trans (cong₂ _++_ (mean-rename u ρ r r′ q a w) (mean-rename u ρ r r′ q b w))
           (sym (mean-∥ u a b w r′)))
mean-rename u ρ r r′ q (channel s a) (p , w) =
  trans (mean-within u s (renameᵃ ρ a) p w r)
    (trans (mean-rename u ρ r r′ q a _) (sym (mean-within u s a p w r′)))
mean-rename u ρ r r′ q (guard c a) w =
  trans (mean-keep u (rename ρ c) (renameᵃ ρ a) w r)
    (trans (cong₂ (λ b l → if b then l else [])
                  (rename-eval u ρ r r′ q c) (mean-rename u ρ r r′ q a w))
           (sym (mean-keep u c a w r′)))
mean-rename u ρ r r′ q (tally n c) (p , w) =
  trans (mean-leaf u (tallyᵍ n (rename ρ c)) (p , w) r)
    (trans (cong (λ b → [ ticked p n b w ]) (rename-eval u ρ r r′ q c))
           (sym (mean-leaf u (tallyᵍ n c) (p , w) r′)))
mean-rename u ρ r r′ q (withSF k v a) (p , w) =
  trans (mean-weigh u k (rename ρ v) (renameᵃ ρ a) p w r)
    (trans (cong (λ x → mean u (renameᵃ ρ a) (p , w * x) r) (rename-eval u ρ r r′ q v))
      (trans (mean-rename u ρ r r′ q a _) (sym (mean-weigh u k v a p w r′))))
mean-rename u ρ r r′ q (hist1D h x e) (p , w) =
  trans (mean-leaf u (histᵍ h x (rename ρ e)) (p , w) r)
    (trans (cong (λ v → [ filled p h x v w ]) (rename-eval u ρ r r′ q e))
           (sym (mean-leaf u (histᵍ h x e) (p , w) r′)))
mean-rename u ρ r r′ q (along f a) w =
  trans (mean-arr u (renameArr ρ f) a w r)
    (trans (cong (mean u a w) (arrow-rename ρ r r′ q f u))
           (sym (mean-arr u f a w r′)))
mean-rename u ρ r r′ q (bind {vs} es a) w =
  trans (mean-bind u (renames ρ es) (renameᵃ (underʳ vs ρ) a) w r)
    (trans (cong (λ v → mean u (renameᵃ (underʳ vs ρ) a) w (bindRow v r))
                 (renames-eval u ρ r r′ q es))
      (trans (mean-rename u (underʳ vs ρ) _ _
                (under-reads vs ρ r r′ q (evalExprs u r′ es)) a w)
             (sym (mean-bind u es a w r′))))
mean-rename u ρ r r′ q (each {fs} {vs} c es a) w =
  trans (mean-each u (ren ρ c) (renames ρ es) (renameᵃ (innerʳ fs (underʳ vs ρ)) a) w r)
    (trans (cong (concatMap _) (q c))
      (trans (LP.concatMap-cong body (lookupRow r′ c)) (sym (mean-each u c es a w r′))))
  where
    body : ∀ o → mean u (renameᵃ (innerʳ fs (underʳ vs ρ)) a) w
                      (innerRow o (bindRow (evalExprs u r (renames ρ es)) r))
                 ≡ mean u a w (innerRow o (bindRow (evalExprs u r′ es) r′))
    body o =
      trans (cong (λ v → mean u (renameᵃ (innerʳ fs (underʳ vs ρ)) a) w
                              (innerRow o (bindRow v r)))
                  (renames-eval u ρ r r′ q es))
            (mean-rename u (innerʳ fs (underʳ vs ρ)) _ _
               (inner-reads fs (underʳ vs ρ) _ _
                  (under-reads vs ρ r r′ q (evalExprs u r′ es)) o)
               a w)

{-# OPTIONS --without-K --safe #-}

-- What a renaming does to `meaning`: if `r` reads `r′` through `ρ`
-- (`HEP.Semantics.Reads`), then `renameᵃ ρ a` means on `r` what `a` means on
-- `r′`, record for record and in the same order (`meaning-rename`). This is the one
-- induction on analyses about renaming that the fills, bins and streams need
-- (`HEP.Semantics.Rename`): a renaming is not a step, since it also changes the
-- expressions under a loop.
module HEP.Semantics.Meaning.Rename where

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
open import HEP.Semantics.Meaning

open FreeAnalyses using (leaf)

private variable
  Γ Δ : Schema

meaning-rename : ∀ u (ρ : Ren Γ Δ) r r′ → Reads ρ r r′ → (a : Analysis Δ) → ∀ w
            → meaning u (renameᵃ ρ a) w r ≡ meaning u a w r′
meaning-rename u ρ r r′ q empty w = trans (meaning-none u w r) (sym (meaning-none u w r′))
meaning-rename u ρ r r′ q (a ∥ b) w =
  trans (meaning-∥ u (renameᵃ ρ a) (renameᵃ ρ b) w r)
    (trans (cong₂ _++_ (meaning-rename u ρ r r′ q a w) (meaning-rename u ρ r r′ q b w))
           (sym (meaning-∥ u a b w r′)))
meaning-rename u ρ r r′ q (channel s a) (p , w) =
  trans (meaning-within u s (renameᵃ ρ a) p w r)
    (trans (meaning-rename u ρ r r′ q a _) (sym (meaning-within u s a p w r′)))
meaning-rename u ρ r r′ q (guard c a) w =
  trans (meaning-keep u (rename ρ c) (renameᵃ ρ a) w r)
    (trans (cong₂ (λ b l → if b then l else [])
                  (rename-eval u ρ r r′ q c) (meaning-rename u ρ r r′ q a w))
           (sym (meaning-keep u c a w r′)))
meaning-rename u ρ r r′ q (tally n c) (p , w) =
  trans (meaning-leaf u (tallyᵍ n (rename ρ c)) (p , w) r)
    (trans (cong (λ b → [ ticked p n b w ]) (rename-eval u ρ r r′ q c))
           (sym (meaning-leaf u (tallyᵍ n c) (p , w) r′)))
meaning-rename u ρ r r′ q (withSF k v a) (p , w) =
  trans (meaning-weigh u k (rename ρ v) (renameᵃ ρ a) p w r)
    (trans (cong (λ x → meaning u (renameᵃ ρ a) (p , w * x) r) (rename-eval u ρ r r′ q v))
      (trans (meaning-rename u ρ r r′ q a _) (sym (meaning-weigh u k v a p w r′))))
meaning-rename u ρ r r′ q (hist1D h x e) (p , w) =
  trans (meaning-leaf u (histᵍ h x (rename ρ e)) (p , w) r)
    (trans (cong (λ v → [ filled p h x v w ]) (rename-eval u ρ r r′ q e))
           (sym (meaning-leaf u (histᵍ h x e) (p , w) r′)))
meaning-rename u ρ r r′ q (along f a) w =
  trans (meaning-arr u (renameArr ρ f) a w r)
    (trans (cong (meaning u a w) (arrow-rename ρ r r′ q f u))
           (sym (meaning-arr u f a w r′)))
meaning-rename u ρ r r′ q (bind {vs} es a) w =
  trans (meaning-bind u (renames ρ es) (renameᵃ (underʳ vs ρ) a) w r)
    (trans (cong (λ v → meaning u (renameᵃ (underʳ vs ρ) a) w (bindRow v r))
                 (renames-eval u ρ r r′ q es))
      (trans (meaning-rename u (underʳ vs ρ) _ _
                (under-reads vs ρ r r′ q (evalExprs u r′ es)) a w)
             (sym (meaning-bind u es a w r′))))
meaning-rename u ρ r r′ q (each {fs} {vs} c es a) w =
  trans (meaning-each u (ren ρ c) (renames ρ es) (renameᵃ (innerʳ fs (underʳ vs ρ)) a) w r)
    (trans (cong (concatMap _) (q c))
      (trans (LP.concatMap-cong body (lookupRow r′ c)) (sym (meaning-each u c es a w r′))))
  where
    body : ∀ o → meaning u (renameᵃ (innerʳ fs (underʳ vs ρ)) a) w
                      (innerRow o (bindRow (evalExprs u r (renames ρ es)) r))
                 ≡ meaning u a w (innerRow o (bindRow (evalExprs u r′ es) r′))
    body o =
      trans (cong (λ v → meaning u (renameᵃ (innerʳ fs (underʳ vs ρ)) a) w
                              (innerRow o (bindRow v r)))
                  (renames-eval u ρ r r′ q es))
            (meaning-rename u (innerʳ fs (underʳ vs ρ)) _ _
               (inner-reads fs (underʳ vs ρ) _ _
                  (under-reads vs ρ r r′ q (evalExprs u r′ es)) o)
               a w)

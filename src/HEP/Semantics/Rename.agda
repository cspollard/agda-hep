{-# OPTIONS --without-K --safe #-}

-- What a renaming means for analyses (`docs/Categories.md` §9.4, item 1). If
-- `r` reads `r′` through `ρ` (`HEP.Semantics.Reads`, re-exported here), then on
-- `r` the renaming of an analysis does what the analysis does on `r′`:
--
--   * `rename-fills`: the fills are the same, in the same order; hence
--     `rename-evalStream`. `rename-binState`: so are the histogram bins. Both
--     come from `meaning-rename` (`HEP.Semantics.Meaning.Rename`), since fills and
--     bins are images of `meaning`;
--   * `rename-cutflow`: the cutflow entries are the same, names and counts, on
--     events and streams (`rename-cutflowStream`). It is proved by induction:
--     the cutflow is an image of `meaning` only if the rows have distinct keys.
--
-- Every row of `Γ` reads some row of `Δ` (`pull`), so equivalent analyses stay
-- equivalent when renamed (`rename-≋`, `rename-≋ᶠ`). The
-- converse needs every row of `Δ` to be read from one of `Γ`
-- (`rename-≋-reflects`); it fails when two columns are renamed to one
-- (`test/RenameTests.agda`).
module HEP.Semantics.Rename where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; not; if_then_else_)
open import Data.List.Base using (List; []; _∷_; [_]; _++_; map; concatMap; zipWith; foldl)
open import Data.List.Properties using (concatMap-cong)
open import Data.List.Relation.Binary.Permutation.Propositional using (↭-reflexive)
import Data.List.Relation.Binary.Permutation.Propositional as Perm
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; _*_; _+_; _≤ᵇ_)
import Data.Rational.Properties as ℚP
open import Relation.Nullary.Decidable.Core using (does)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Rename
open import HEP.DSL.Variations using (Universe; universes; variations)
open import HEP.DSL.Sites using (cutSites-rename)
open import HEP.Semantics.Reads public
open import HEP.Semantics.Arrow using (arrow-rename)
open import HEP.Backend.Eval
open import HEP.Backend.Cutflow
open import HEP.Core.Algebra using (cata; cata-cong)
open import HEP.Category.CMon using (⟦_⟧ʰ)
open import HEP.Core.Program using (binState; runEvents; endBin; module Moments)
open import HEP.Core.Elaborate using (elaborate)
open import HEP.Semantics
open import HEP.Semantics.Meaning.Eval using (embeds; fills; meaningEvent)
open import HEP.Semantics.Specification using (binTotal)
open import HEP.Semantics.Meaning.Core using (binState-meaning)
open import HEP.Semantics.Meaning.Rename using (meaning-rename)
open import HEP.Semantics.Cutflow

private variable
  Γ Δ : Schema
  τ   : BTy
  fs  : Fields
  c   : CTy

------------------------------------------------------------------------
-- Fills
------------------------------------------------------------------------

rename-fills : (ρ : Ren Γ Δ) (r : Row Γ) (r′ : Row Δ) → Reads ρ r r′
             → (a : Analysis Δ) → ∀ p w u
             → ⟦ renameᵃ ρ a ⟧ (mkCtx r p w u) ≡ ⟦ a ⟧ (mkCtx r′ p w u)
rename-fills ρ r r′ q a p w u =
  trans (embeds (renameᵃ ρ a) u [ p ] w r)
    (trans (cong (concatMap (fills u)) (meaning-rename u ρ r r′ q a ([ p ] , w)))
           (sym (embeds a u [ p ] w r′)))

-- The event of `Δ` that an event of `Γ` holds.
readEvent : Ren Γ Δ → Event Γ → Event Δ
readEvent ρ e = mkEvent (weight e) (pull ρ (row e))

rename-evalUnder : (ρ : Ren Γ Δ) (a : Analysis Δ) → ∀ vs e
                 → evalUnder vs (renameᵃ ρ a) e ≡ evalUnder vs a (readEvent ρ e)
rename-evalUnder ρ a vs e =
  concatMap-cong
    (λ u → rename-fills ρ (row e) _ (pull-reads ρ (row e)) a "" (weight e) u)
    (universes vs)

rename-evalStreamUnder
  : (ρ : Ren Γ Δ) (a : Analysis Δ) → ∀ vs es
  → evalStreamUnder vs (renameᵃ ρ a) es
    ≡ evalStreamUnder vs a (map (readEvent ρ) es)
rename-evalStreamUnder ρ a vs []       = refl
rename-evalStreamUnder ρ a vs (e ∷ es) =
  cong₂ _++_ (rename-evalUnder ρ a vs e) (rename-evalStreamUnder ρ a vs es)

rename-evalStream : (ρ : Ren Γ Δ) (a : Analysis Δ) → ∀ es
                  → evalStream (renameᵃ ρ a) es ≡ evalStream a (map (readEvent ρ) es)
rename-evalStream ρ a es =
  trans (cong (λ vs → evalStreamUnder vs (renameᵃ ρ a) es) (variations-rename ρ a))
        (rename-evalStreamUnder ρ a (variations a) es)

------------------------------------------------------------------------
-- Histogram bins
------------------------------------------------------------------------

rename-binState
  : (ρ : Ren Γ Δ) (a : Analysis Δ) → ∀ u h b es
  → binState h b (runEvents u (elaborate (renameᵃ ρ a)) es)
    ≡ binState h b (runEvents u (elaborate a) (map (readEvent ρ) es))
rename-binState ρ a u h b es =
  trans (binState-meaning (renameᵃ ρ a) u h b es)
    (trans (Moments.reduce-cong
             (λ e → cong (λ m → endBin (⟦ binTotal h b ⟧ʰ m))
                         (meaning-rename u ρ (row e) _ (pull-reads ρ (row e)) a ([] , weight e)))
             es)
      (trans (sym (Moments.reduce-map (perEvent a) (readEvent ρ) es))
             (sym (binState-meaning a u h b (map (readEvent ρ) es)))))
  where
    perEvent : ∀ {Θ} (x : Analysis Θ) → Event Θ → _
    perEvent x e = endBin (⟦ binTotal h b ⟧ʰ (meaningEvent u x e))

------------------------------------------------------------------------
-- Cutflows
------------------------------------------------------------------------

-- The whole entries, in order: a renaming keeps the names of the rows.
rename-cutflow : (ρ : Ren Γ Δ) (r : Row Γ) (r′ : Row Δ) → Reads ρ r r′
               → (a : Analysis Δ) → ∀ p w u b
               → cutflow (renameᵃ ρ a) (mkCutCtx r p w u b)
                 ≡ cutflow a (mkCutCtx r′ p w u b)
rename-cutflow ρ r r′ q empty p w u b = refl
rename-cutflow ρ r r′ q (a ∥ a′) p w u b =
  cong₂ _++_ (rename-cutflow ρ r r′ q a p w u b) (rename-cutflow ρ r r′ q a′ p w u b)
rename-cutflow ρ r r′ q (channel s a) p w u b =
  rename-cutflow ρ r r′ q a (joinPath p s) w u b
rename-cutflow ρ r r′ q (guard c a) p w u b =
  trans (cong (λ x → cutflow (renameᵃ ρ a) (mkCutCtx r p w u (b ∧ x)))
              (rename-eval u ρ r r′ q c))
        (rename-cutflow ρ r r′ q a p w u (b ∧ evalExpr u r′ c))
rename-cutflow ρ r r′ q (tally n c) p w u b =
  cong (λ x → cutEntry u p n w b x ∷ []) (rename-eval u ρ r r′ q c)
rename-cutflow ρ r r′ q (withSF k v a) p w u b =
  trans (cong (λ x → cutflow (renameᵃ ρ a) (mkCutCtx r p (w * x) u b))
              (rename-eval u ρ r r′ q v))
        (rename-cutflow ρ r r′ q a p (w * evalExpr u r′ v) u b)
rename-cutflow ρ r r′ q (hist1D n x e) p w u b = refl
rename-cutflow ρ r r′ q (along f a) p w u b =
  cong (λ x → cutflow a (mkCutCtx x p w u b)) (arrow-rename ρ r r′ q f u)
rename-cutflow ρ r r′ q (bind {vs} es a) p w u b =
  trans (cong (λ v → cutflow (renameᵃ (underʳ vs ρ) a) (mkCutCtx (bindRow v r) p w u b))
              (renames-eval u ρ r r′ q es))
        (rename-cutflow (underʳ vs ρ) _ _
           (under-reads vs ρ r r′ q (evalExprs u r′ es)) a p w u b)
rename-cutflow ρ r r′ q (each {fs} {vs} c es a) p w u b =
  trans (cong (foldl (λ t o → zipWith mergeCutEntry t (left o b)) (left zeroObj false))
              (q c))
        (merge (lookupRow r′ c) _ _ (body zeroObj false))
  where
    ρ′ = innerʳ fs (underʳ vs ρ)

    left right : ORow fs → Bool → List CutEntry
    left o reached =
      cutflow (renameᵃ ρ′ a)
        (mkCutCtx (innerRow o (bindRow (evalExprs u r (renames ρ es)) r)) p w u reached)
    right o reached =
      cutflow a (mkCutCtx (innerRow o (bindRow (evalExprs u r′ es) r′)) p w u reached)

    body : ∀ o reached → left o reached ≡ right o reached
    body o reached =
      trans (cong (λ v → cutflow (renameᵃ ρ′ a)
                           (mkCutCtx (innerRow o (bindRow v r)) p w u reached))
                  (renames-eval u ρ r r′ q es))
            (rename-cutflow ρ′ _ _
               (inner-reads fs (underʳ vs ρ) _ _
                  (under-reads vs ρ r r′ q (evalExprs u r′ es)) o)
               a p w u reached)

    merge : ∀ os t t′ → t ≡ t′
          → foldl (λ t o → zipWith mergeCutEntry t (left o b)) t os
            ≡ foldl (λ t o → zipWith mergeCutEntry t (right o b)) t′ os
    merge []       t t′ e = e
    merge (o ∷ os) t t′ e = merge os _ _ (cong₂ (zipWith mergeCutEntry) e (body o b))

rename-cutflowUnder : (ρ : Ren Γ Δ) (a : Analysis Δ) → ∀ vs e
                    → cutflowUnder vs (renameᵃ ρ a) e ≡ cutflowUnder vs a (readEvent ρ e)
rename-cutflowUnder ρ a vs e =
  concatMap-cong
    (λ u → rename-cutflow ρ (row e) _ (pull-reads ρ (row e)) a "" (weight e) u true)
    (universes vs)

rename-evalCutflow : (ρ : Ren Γ Δ) (a : Analysis Δ) → ∀ e
                   → evalCutflow (renameᵃ ρ a) e ≡ evalCutflow a (readEvent ρ e)
rename-evalCutflow ρ a e =
  trans (cong (λ vs → cutflowUnder vs (renameᵃ ρ a) e) (variations-rename ρ a))
        (rename-cutflowUnder ρ a (variations a) e)

rename-cutflowStream : (ρ : Ren Γ Δ) (a : Analysis Δ) → ∀ es
                     → cutflowStream (renameᵃ ρ a) es
                       ≡ cutflowStream a (map (readEvent ρ) es)
rename-cutflowStream ρ a []       =
  cong₂ (λ vs ks → concatMap (λ u → map (λ (p , n) → mkCutEntry u p n 0 0 0ℚ 0ℚ) ks)
                             (universes vs))
        (variations-rename ρ a) (cutSites-rename ρ a "")
rename-cutflowStream {Γ = Γ} ρ a (e ∷ es) = later es _ _ (rename-evalCutflow ρ a e)
  where
    later : ∀ es t t′ → t ≡ t′
          → foldl (λ t e′ → zipWith mergeCutEntry t (evalCutflow (renameᵃ ρ a) e′)) t es
            ≡ foldl (λ t e′ → zipWith mergeCutEntry t (evalCutflow a e′)) t′
                    (map (readEvent ρ) es)
    later []        t t′ q = q
    later (e′ ∷ es) t t′ q =
      later es _ _ (cong₂ (zipWith mergeCutEntry) q (rename-evalCutflow ρ a e′))

------------------------------------------------------------------------
-- Equivalence
------------------------------------------------------------------------

private
  at-pull : (ρ : Ren Γ Δ) (a : Analysis Δ) (ctx : EvalCtx Γ)
          → ⟦ renameᵃ ρ a ⟧ ctx
            ≡ ⟦ a ⟧ (mkCtx (pull ρ (ctxRow ctx)) (ctxPath ctx)
                           (ctxWeight ctx) (ctxVar ctx))
  at-pull ρ a ctx =
    rename-fills ρ (ctxRow ctx) _ (pull-reads ρ (ctxRow ctx)) a
                 (ctxPath ctx) (ctxWeight ctx) (ctxVar ctx)

rename-≋ : (ρ : Ren Γ Δ) {a b : Analysis Δ} → a ≋ b → renameᵃ ρ a ≋ renameᵃ ρ b
rename-≋ ρ {a} {b} eq = mk≋ λ ctx →
  Perm.trans (↭-reflexive (at-pull ρ a ctx))
    (Perm.trans (at eq _) (↭-reflexive (sym (at-pull ρ b ctx))))

-- The converse, if `s` makes a row of `Γ` that holds any given row of `Δ`.
rename-≋-reflects : (ρ : Ren Γ Δ) (s : Row Δ → Row Γ) → (∀ r′ → pull ρ (s r′) ≡ r′)
                  → {a b : Analysis Δ} → renameᵃ ρ a ≋ renameᵃ ρ b → a ≋ b
rename-≋-reflects ρ s section {a} {b} eq = mk≋ λ ctx →
  Perm.trans (↭-reflexive (sym (back a ctx)))
    (Perm.trans (at eq _) (↭-reflexive (back b ctx)))
  where
    back : ∀ x (ctx : EvalCtx _)
         → ⟦ renameᵃ ρ x ⟧ (mkCtx (s (ctxRow ctx)) (ctxPath ctx)
                                  (ctxWeight ctx) (ctxVar ctx))
           ≡ ⟦ x ⟧ ctx
    back x ctx =
      trans (at-pull ρ x _)
            (cong (λ r → ⟦ x ⟧ (mkCtx r (ctxPath ctx) (ctxWeight ctx) (ctxVar ctx)))
                  (section (ctxRow ctx)))

rename-≋ᶠ : (ρ : Ren Γ Δ) {a b : Analysis Δ}
          → a ≋ᶠ b → renameᵃ ρ a ≋ᶠ renameᵃ ρ b
rename-≋ᶠ ρ {a} {b} eq = mk≋ᶠ λ ctx →
  trans (back a ctx) (trans (rows-at eq _) (sym (back b ctx)))
  where
    back : ∀ x (ctx : CutCtx _)
         → cutflow (renameᵃ ρ x) ctx
           ≡ cutflow x (mkCutCtx (pull ρ (cRow ctx)) (cPath ctx) (cWeight ctx)
                                 (cVar ctx) (cReached ctx))
    back x ctx =
      rename-cutflow ρ (cRow ctx) _ (pull-reads ρ (cRow ctx)) x
                     (cPath ctx) (cWeight ctx) (cVar ctx) (cReached ctx)

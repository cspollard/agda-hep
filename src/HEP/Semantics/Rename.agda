{-# OPTIONS --without-K --safe #-}

-- What a renaming means for analyses (`docs/Categories.md`, "Arrows"). If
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
open import Data.List.Relation.Binary.Pointwise using (Pointwise; []; _∷_)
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
open import HEP.DSL.Point using (Point)
open import HEP.DSL.Variations using (universes; defaultPoints)
open import HEP.DSL.Sites using (cutSites-rename)
open import HEP.Semantics.Reads public
open import HEP.DSL.Generators
  using (belowᵍ; renameᵍ; genʳ; underᵍ; renameᵍ-path)
open import HEP.Semantics.Constructs using (payload-rename; gen-rename; Renames)
open import HEP.Semantics.Generators using (gen)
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

open FreeAnalyses using (leaf; act)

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
  trans (cong (λ vs → evalStreamUnder vs (renameᵃ ρ a) es) (defaultPoints-rename ρ a))
        (rename-evalStreamUnder ρ a (defaultPoints a) es)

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
rename-cutflow ρ r r′ q (leaf l) p w u b =
  cong (concatMap (tickEntry u p w b)) (payload-rename u ρ r r′ q l)
rename-cutflow ρ r r′ q (act g a) p w u b =
  cong₂ addRows
    (cong (zeroRows u)
          (trans (cutSites-rename ρ′ a (belowᵍ p g′))
                 (cong (λ x → cutSites (foldl joinPath p x) a) (renameᵍ-path ρ g))))
    (over (gen u g′ r) (gen u g r′) (gen-rename u ρ r r′ q g))
  where
    g′ = genʳ (renameᵍ ρ g)
    ρ′ = underᵍ (renameᵍ ρ g)

    left  = λ y → cutflow (renameᵃ ρ′ a) (rowCtxᶜ (mkCutCtx r p w u b) y)
    right = λ y → cutflow a (rowCtxᶜ (mkCutCtx r′ p w u b) y)

    over : ∀ m m′ → Pointwise (Renames ρ′) m m′ → map left m ≡ map right m′
    over [] [] [] = refl
    over (((s , v) , x) ∷ m) ((_ , x′) ∷ m′) ((refl , reads) ∷ rest) =
      cong₂ _∷_ (rename-cutflow ρ′ x x′ reads a (foldl joinPath p s) (w * v) u b)
                (over m m′ rest)

rename-cutflowUnder : (ρ : Ren Γ Δ) (a : Analysis Δ) → ∀ vs e
                    → cutflowUnder vs (renameᵃ ρ a) e ≡ cutflowUnder vs a (readEvent ρ e)
rename-cutflowUnder ρ a vs e =
  concatMap-cong
    (λ u → rename-cutflow ρ (row e) _ (pull-reads ρ (row e)) a "" (weight e) u true)
    (universes vs)

rename-evalCutflow : (ρ : Ren Γ Δ) (a : Analysis Δ) → ∀ e
                   → evalCutflow (renameᵃ ρ a) e ≡ evalCutflow a (readEvent ρ e)
rename-evalCutflow ρ a e =
  trans (cong (λ vs → cutflowUnder vs (renameᵃ ρ a) e) (defaultPoints-rename ρ a))
        (rename-cutflowUnder ρ a (defaultPoints a) e)

rename-cutflowStream : (ρ : Ren Γ Δ) (a : Analysis Δ) → ∀ es
                     → cutflowStream (renameᵃ ρ a) es
                       ≡ cutflowStream a (map (readEvent ρ) es)
rename-cutflowStream ρ a []       =
  cong₂ (λ vs ks → concatMap (λ u → map (λ (p , n) → mkCutEntry u p n 0 0 0ℚ 0ℚ) ks)
                             (universes vs))
        (defaultPoints-rename ρ a) (cutSites-rename ρ a "")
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

{-# OPTIONS --without-K --safe #-}

-- What a renaming means (`docs/Categories.md` §9.4, item 1). `Reads ρ r r′`
-- says that `r` holds, at the column `ρ` gives, what `r′` holds at each column.
-- Then on `r` the renaming of a thing does what the thing does on `r′`:
--
--   * `rename-eval`: expressions have the same value, in every universe;
--   * `rename-fills`: the fills of an analysis are the same, in the same order;
--     hence `rename-evalStream` and `rename-binState`;
--   * `run-rename`: a core program emits the same;
--   * `rename-cutflow`: the cutflow entries are the same, names and counts, on
--     events and streams (`rename-cutflowStream`).
--
-- Every row of `Γ` reads some row of `Δ` (`pull`), so equivalent analyses stay
-- equivalent when renamed (`rename-≋`, `rename-≋ᶠ`). The
-- converse needs every row of `Δ` to be read from one of `Γ`
-- (`rename-≋-reflects`); it fails when two columns are renamed to one
-- (`test/RenameTests.agda`).
module HEP.Semantics.Rename where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; not; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; map; concatMap; zipWith; foldl)
open import Data.List.Properties using (concatMap-cong)
open import Data.List.Relation.Binary.Permutation.Propositional using (↭-reflexive)
import Data.List.Relation.Binary.Permutation.Propositional as Perm
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; _*_; _+_; _≤ᵇ_)
import Data.Rational.Properties as ℚP
open import Relation.Nullary.Decidable.Core using (does)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Rename
open import HEP.DSL.Variations using (Universe; universes; variations)
open import HEP.Backend.Eval
open import HEP.Backend.Cutflow
open import HEP.Core.Algebra using (cata; cata-cong)
open import HEP.Core.Program
  using (binState; runEvents; histState; endBin; run; Program; skip; _&_; guard; scale;
         put; each; bind; moments; counts)
open import HEP.Core.Rename
open import HEP.Core.Elaborate using (elaborate)
open import HEP.Core.Reducer using (Reducer; momentsR)
open import HEP.Semantics
open import HEP.Semantics.Core using (core-fills; only-fills; fillEmission)
open import HEP.Semantics.Cutflow

private variable
  Γ Δ : Schema
  τ   : BTy
  fs  : Fields
  c   : CTy

------------------------------------------------------------------------
-- Rows
------------------------------------------------------------------------

Reads : Ren Γ Δ → Row Γ → Row Δ → Set
Reads {Δ = Δ} ρ r r′ = ∀ {c} (x : Ref Δ c) → lookupRow r (ren ρ x) ≡ lookupRow r′ x

-- The row of `Δ` that `r` holds.
pull : Ren Γ Δ → Row Γ → Row Δ
pull []      r = []
pull (x ∷ ρ) r = lookupRow r x ∷ pull ρ r

pull-reads : (ρ : Ren Γ Δ) (r : Row Γ) → Reads ρ r (pull ρ r)
pull-reads (x ∷ ρ) r here      = refl
pull-reads (x ∷ ρ) r (there y) = pull-reads ρ r y

-- A row is what its columns hold.
row-ext : (r r′ : Row Γ) → (∀ {c} (x : Ref Γ c) → lookupRow r x ≡ lookupRow r′ x)
        → r ≡ r′
row-ext []      []      p = refl
row-ext (v ∷ r) (w ∷ s) p = cong₂ _∷_ (p here) (row-ext r s (λ x → p (there x)))

-- So `pull ρ r` is the only row that `r` reads through `ρ`.
reads-pull : (ρ : Ren Γ Δ) (r : Row Γ) (r′ : Row Δ) → Reads ρ r r′ → pull ρ r ≡ r′
reads-pull ρ r r′ q = row-ext _ _ λ x → trans (sym (pull-reads ρ r x)) (q x)

pull-id : (r : Row Γ) → pull idʳ r ≡ r
pull-id r = reads-pull idʳ r r (λ x → cong (lookupRow r) (ren-id x))

pull-∘ : ∀ {Θ} (ρ : Ren Γ Δ) (σ : Ren Δ Θ) (r : Row Γ)
       → pull (ρ ∘ʳ σ) r ≡ pull σ (pull ρ r)
pull-∘ ρ σ r = reads-pull (ρ ∘ʳ σ) r _ λ x →
  trans (cong (lookupRow r) (ren-∘ ρ σ x))
        (trans (pull-reads ρ r (ren σ x)) (pull-reads σ (pull ρ r) x))

private
  lookup-toScalar : ∀ Γ (r : Row Γ) (x : Ref Γ (val τ))
                  → lookupRow (scalarRow Γ r) (toScalar Γ x) ≡ lookupRow r x
  lookup-toScalar (column _ (val _) ∷ Γ)  (v ∷ r) here      = refl
  lookup-toScalar (column _ (val _) ∷ Γ)  (v ∷ r) (there x) = lookup-toScalar Γ r x
  lookup-toScalar (column _ (objs _) ∷ Γ) (v ∷ r) (there x) = lookup-toScalar Γ r x

  scalars-reads : ∀ {Γ} Δ (ρ : Ren Γ Δ) (r : Row Γ) (r′ : Row Δ) → Reads ρ r r′
                → Reads (innerʳ [] ρ) (scalarRow Γ r) (scalarRow Δ r′)
  scalars-reads {Γ} (column _ (val σ) ∷ Δ) ρ₀@(y ∷ ρ) r (v ∷ r′) q here =
    trans (cong (lookupRow (scalarRow Γ r)) (ren-inner-toScalar ρ₀ here))
          (trans (lookup-toScalar Γ r y) (q here))
  scalars-reads {Γ} (column n (val σ) ∷ Δ) ρ₀@(y ∷ ρ) r (v ∷ r′) q (there x) =
    trans (cong (lookupRow (scalarRow Γ r)) (tail x))
          (scalars-reads Δ ρ r r′ (λ z → q (there z)) x)
    where
      tail : ∀ {c} (x : Ref (scalars Δ) c)
           → ren (innerʳ [] ρ₀) (there x) ≡ ren (innerʳ [] ρ) x
      tail x = trans (ren-inner-[] ρ₀ (there x)) (sym (ren-inner-[] ρ x))
  scalars-reads {Γ} (column _ (objs _) ∷ Δ) ρ₀@(y ∷ ρ) r (v ∷ r′) q x =
    trans (cong (lookupRow (scalarRow Γ r))
                (trans (ren-inner-[] ρ₀ x) (sym (ren-inner-[] ρ x))))
          (scalars-reads Δ ρ r r′ (λ z → q (there z)) x)

-- An object's row, for any object.
inner-reads : ∀ fs (ρ : Ren Γ Δ) r r′ → Reads ρ r r′ → (o : ORow fs)
            → Reads (innerʳ fs ρ) (innerRow o r) (innerRow o r′)
inner-reads []       ρ r r′ q [] x = scalars-reads _ ρ r r′ q x
inner-reads (_ ∷ fs) ρ r r′ q (v ∷ o) here = refl
inner-reads (_ ∷ fs) ρ r r′ q (v ∷ o) (there x) =
  trans (cong (lookupRow (v ∷ innerRow o r)) (ren-inner-there fs ρ x))
        (inner-reads fs ρ r r′ q o x)

under-reads : ∀ vs (ρ : Ren Γ Δ) r r′ → Reads ρ r r′ → (w : ORow vs)
            → Reads (underʳ vs ρ) (bindRow w r) (bindRow w r′)
under-reads [] ρ r r′ q [] x =
  trans (cong (lookupRow r) (ren-under-[] ρ x)) (q x)
under-reads (_ ∷ vs) ρ r r′ q (v ∷ w) here = refl
under-reads (_ ∷ vs) ρ r r′ q (v ∷ w) (there x) =
  trans (cong (lookupRow (v ∷ bindRow w r)) (ren-under-there vs ρ x))
        (under-reads vs ρ r r′ q w x)

------------------------------------------------------------------------
-- Expressions
------------------------------------------------------------------------

private
  cong₃ : ∀ {A B C D : Set} (f : A → B → C → D) {a a′ b b′ c c′}
        → a ≡ a′ → b ≡ b′ → c ≡ c′ → f a b c ≡ f a′ b′ c′
  cong₃ f refl refl refl = refl

rename-eval  : ∀ u (ρ : Ren Γ Δ) r r′ → Reads ρ r r′ → (e : Expr Δ τ)
             → evalExpr u r (rename ρ e) ≡ evalExpr u r′ e
renames-eval : ∀ u (ρ : Ren Γ Δ) r r′ → Reads ρ r r′ → (es : Exprs Δ fs)
             → evalExprs u r (renames ρ es) ≡ evalExprs u r′ es
rename-eval u ρ r r′ q (col x)     = q x
rename-eval u ρ r r′ q (lit d)     = refl
rename-eval u ρ r r′ q (litB b)    = refl
rename-eval u ρ r r′ q (add a b)   =
  cong₂ _+_ (rename-eval u ρ r r′ q a) (rename-eval u ρ r r′ q b)
rename-eval u ρ r r′ q (mul a b)   =
  cong₂ _*_ (rename-eval u ρ r r′ q a) (rename-eval u ρ r r′ q b)
rename-eval u ρ r r′ q (ge a b)    =
  cong₂ (λ x y → y ≤ᵇ x) (rename-eval u ρ r r′ q a) (rename-eval u ρ r r′ q b)
rename-eval u ρ r r′ q (eqN a b)   =
  cong₂ (λ x y → does (x ℚP.≟ y))
        (rename-eval u ρ r r′ q a) (rename-eval u ρ r r′ q b)
rename-eval u ρ r r′ q (andB a b)  =
  cong₂ _∧_ (rename-eval u ρ r r′ q a) (rename-eval u ρ r r′ q b)
rename-eval u ρ r r′ q (orB a b)   =
  cong₂ _∨_ (rename-eval u ρ r r′ q a) (rename-eval u ρ r r′ q b)
rename-eval u ρ r r′ q (notB a)    = cong not (rename-eval u ρ r r′ q a)
rename-eval u ρ r r′ q (ite c t f) =
  cong₃ (λ x y z → if x then y else z)
        (rename-eval u ρ r r′ q c) (rename-eval u ρ r r′ q t)
        (rename-eval u ρ r r′ q f)
rename-eval u ρ r r′ q (varied v a b) with active u v
... | true  = rename-eval u ρ r r′ q b
... | false = rename-eval u ρ r r′ q a
rename-eval u ρ r r′ q (fold {fs} c items start step result) =
  cong (λ s → evalExpr u (asRow s) result)
       (trans (cong (cata _) (q c))
              (cata-cong refl
                 (λ s o → cong (λ i → evalExprs u (stepRow s i) step)
                            (renames-eval u (innerʳ fs ρ) _ _
                               (inner-reads fs ρ r r′ q o) items))
                 (lookupRow r′ c)))

renames-eval u ρ r r′ q done         = refl
renames-eval u ρ r r′ q (n ≔ e ⨾ es) =
  cong₂ _∷_ (rename-eval u ρ r r′ q e) (renames-eval u ρ r r′ q es)

------------------------------------------------------------------------
-- Core programs
------------------------------------------------------------------------

run-rename : ∀ u (ρ : Ren Γ Δ) r r′ → Reads ρ r r′ → (w : ℚ) (a : Program Δ)
           → run u r w (renameᵖ ρ a) ≡ run u r′ w a
run-rename u ρ r r′ q w skip    = refl
run-rename u ρ r r′ q w (a & b) =
  cong₂ _++_ (run-rename u ρ r r′ q w a) (run-rename u ρ r r′ q w b)
run-rename u ρ r r′ q w (guard c a) =
  cong₂ (λ b l → if b then l else [])
        (rename-eval u ρ r r′ q c) (run-rename u ρ r r′ q w a)
run-rename u ρ r r′ q w (scale v a) =
  trans (cong (λ x → run u r (w * x) (renameᵖ ρ a)) (rename-eval u ρ r r′ q v))
        (run-rename u ρ r r′ q (w * evalExpr u r′ v) a)
run-rename u ρ r r′ q w (put moments site e) rewrite rename-eval u ρ r r′ q e = refl
run-rename u ρ r r′ q w (put counts k e)     rewrite rename-eval u ρ r r′ q e = refl
run-rename u ρ r r′ q w (bind {vs} es a) =
  trans (cong (λ v → run u (bindRow v r) w (renameᵖ (underʳ vs ρ) a))
              (renames-eval u ρ r r′ q es))
        (run-rename u (underʳ vs ρ) _ _
           (under-reads vs ρ r r′ q (evalExprs u r′ es)) w a)
run-rename u ρ r r′ q w (each {fs} {vs} c es a) =
  trans (cong (concatMap _) (q c))
        (concatMap-cong
          (λ o → trans
             (cong (λ v → run u (innerRow o (bindRow v r)) w
                            (renameᵖ (innerʳ fs (underʳ vs ρ)) a))
                   (renames-eval u ρ r r′ q es))
             (run-rename u (innerʳ fs (underʳ vs ρ)) _ _
                (inner-reads fs (underʳ vs ρ) _ _
                   (under-reads vs ρ r r′ q (evalExprs u r′ es)) o)
                w a))
          (lookupRow r′ c))

------------------------------------------------------------------------
-- Fills
------------------------------------------------------------------------

rename-fills : (ρ : Ren Γ Δ) (r : Row Γ) (r′ : Row Δ) → Reads ρ r r′
             → (a : Analysis Δ) → ∀ p w u
             → ⟦ renameᵃ ρ a ⟧ (mkCtx r p w u) ≡ ⟦ a ⟧ (mkCtx r′ p w u)
rename-fills ρ r r′ q empty p w u = refl
rename-fills ρ r r′ q (a ∥ b) p w u =
  cong₂ _++_ (rename-fills ρ r r′ q a p w u) (rename-fills ρ r r′ q b p w u)
rename-fills ρ r r′ q (channel s a) p w u =
  rename-fills ρ r r′ q a (joinPath p s) w u
rename-fills ρ r r′ q (guard c a) p w u =
  cong₂ (λ b l → if b then l else [])
        (rename-eval u ρ r r′ q c) (rename-fills ρ r r′ q a p w u)
rename-fills ρ r r′ q (tally n c) p w u = refl
rename-fills ρ r r′ q (withSF k v a) p w u =
  trans (cong (λ x → ⟦ renameᵃ ρ a ⟧ (mkCtx r p (w * x) u))
              (rename-eval u ρ r r′ q v))
        (rename-fills ρ r r′ q a p (w * evalExpr u r′ v) u)
rename-fills ρ r r′ q (hist1D n x e) p w u =
  cong (λ v → mkFill (joinPath p n) u x v w ∷ []) (rename-eval u ρ r r′ q e)
rename-fills ρ r r′ q (bind {vs} es a) p w u =
  trans (cong (λ v → ⟦ renameᵃ (underʳ vs ρ) a ⟧ (mkCtx (bindRow v r) p w u))
              (renames-eval u ρ r r′ q es))
        (rename-fills (underʳ vs ρ) _ _
           (under-reads vs ρ r r′ q (evalExprs u r′ es)) a p w u)
rename-fills ρ r r′ q (each {fs} {vs} c es a) p w u =
  trans (cong (concatMap _) (q c))
        (concatMap-cong
          (λ o → trans
             (cong (λ v → ⟦ renameᵃ (innerʳ fs (underʳ vs ρ)) a ⟧
                            (mkCtx (innerRow o (bindRow v r)) p w u))
                   (renames-eval u ρ r r′ q es))
             (rename-fills (innerʳ fs (underʳ vs ρ)) _ _
                (inner-reads fs (underʳ vs ρ) _ _
                   (under-reads vs ρ r r′ q (evalExprs u r′ es)) o)
                a p w u))
          (lookupRow r′ c))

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

private
  rename-histState
    : (ρ : Ren Γ Δ) (a : Analysis Δ) → ∀ u h b (e : Event Γ)
    → histState h b (run u (row e) (weight e) (elaborate (renameᵃ ρ a)))
      ≡ histState h b (run u (pull ρ (row e)) (weight e) (elaborate a))
  rename-histState ρ a u h b e =
    trans (fills (renameᵃ ρ a) (row e))
      (trans (cong (λ l → histState h b (map fillEmission l))
                   (rename-fills ρ (row e) _ (pull-reads ρ (row e)) a "" (weight e) u))
             (sym (fills a (pull ρ (row e)))))
    where
      fills : ∀ {Θ} (x : Analysis Θ) r
            → histState h b (run u r (weight e) (elaborate x))
              ≡ histState h b (map fillEmission (⟦ x ⟧ (mkCtx r "" (weight e) u)))
      fills x r =
        trans (only-fills h b (run u r (weight e) (elaborate x)))
              (cong (histState h b) (core-fills x "" 0 r (weight e) u))

rename-binState
  : (ρ : Ren Γ Δ) (a : Analysis Δ) → ∀ u h b es
  → binState h b (runEvents u (elaborate (renameᵃ ρ a)) es)
    ≡ binState h b (runEvents u (elaborate a) (map (readEvent ρ) es))
rename-binState ρ a u h b []       = refl
rename-binState ρ a u h b (e ∷ es) =
  cong₂ (Reducer._∙_ momentsR)
        (cong endBin (rename-histState ρ a u h b e))
        (rename-binState ρ a u h b es)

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
rename-cutflowStream ρ a []       = refl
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

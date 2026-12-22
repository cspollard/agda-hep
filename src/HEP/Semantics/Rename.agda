{-# OPTIONS --without-K --safe #-}

-- What a renaming means (`docs/Categories.md` §9.4, item 1). `Reads ρ r r′`
-- says that `r` holds, at the column `ρ` gives, what `r′` holds at each column.
-- Then on `r` the renaming of a thing does what the thing does on `r′`:
--
--   * `rename-eval`: expressions have the same value, in every universe;
--   * `rename-fills`: the fills of an analysis are the same, in the same order;
--     hence `rename-evalStream` and `rename-binState`;
--   * `run-rename`: a core program emits the same;
--   * `rename-rows`: the cutflow counts are the same, row by row, on events and
--     streams (`rename-rows-stream`). The printed name of a cut may differ. The
--     entries are equal if the renaming keeps names (`rename-cutflow`).
--
-- Every row of `Γ` reads some row of `Δ` (`pull`), so equivalent analyses stay
-- equivalent when renamed (`rename-≋`, and `rename-≋ᶠ` if names are kept). The
-- converse needs every row of `Δ` to be read from one of `Γ`
-- (`rename-≋-reflects`); it fails when two columns are renamed to one
-- (`test/RenameTests.agda`).
module HEP.Semantics.Rename where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; not; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; map; concatMap; zipWith; foldl)
open import Data.List.Properties using (concatMap-cong; map-++; map-id; map-∘)
open import Data.List.Relation.Binary.Permutation.Propositional using (↭-reflexive)
import Data.List.Relation.Binary.Permutation.Propositional as Perm
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; _*_; _+_; _≤ᵇ_)
import Data.Rational.Properties as ℚP
open import Relation.Nullary.Decidable.Core using (does)
open import Data.String.Base using (String)
open import Data.Unit.Base using (⊤; tt)
open import Function.Base using (id)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Rename
open import HEP.DSL.Show using (showExpr)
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
open import HEP.Semantics.Core using (core-fills; only-fills; fillEmission; rows)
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
rename-fills ρ r r′ q (tally c) p w u = refl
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

-- The entry with its printed name changed.
relabel : (String → String) → CutEntry → CutEntry
relabel f e = record e { cutName = f (cutName e) }

private
  relabel-cutEntry : ∀ f u p name name′ w reached passed
                   → f name ≡ f name′
                   → relabel f (cutEntry u p name w reached passed)
                     ≡ relabel f (cutEntry u p name′ w reached passed)
  relabel-cutEntry f u p name name′ w true true eq =
    cong (λ n → mkCutEntry u p n _ _ _ _) eq
  relabel-cutEntry f u p name name′ w true false eq =
    cong (λ n → mkCutEntry u p n _ _ _ _) eq
  relabel-cutEntry f u p name name′ w false passed eq =
    cong (λ n → mkCutEntry u p n _ _ _ _) eq

  map-zipWith : ∀ f t s
              → map (relabel f) (zipWith mergeCutEntry t s)
                ≡ zipWith mergeCutEntry (map (relabel f) t) (map (relabel f) s)
  map-zipWith f []      s       = refl
  map-zipWith f (_ ∷ t) []      = refl
  map-zipWith f (_ ∷ t) (_ ∷ s) = cong (_ ∷_) (map-zipWith f t s)

  merge-cong : ∀ f {t t′ s s′}
             → map (relabel f) t ≡ map (relabel f) t′
             → map (relabel f) s ≡ map (relabel f) s′
             → map (relabel f) (zipWith mergeCutEntry t s)
               ≡ map (relabel f) (zipWith mergeCutEntry t′ s′)
  merge-cong f {t} {t′} {s} {s′} p q =
    trans (map-zipWith f t s)
      (trans (cong₂ (zipWith mergeCutEntry) p q) (sym (map-zipWith f t′ s′)))

  merge-foldl : ∀ f {A : Set} (g h : A → List CutEntry)
              → (∀ x → map (relabel f) (g x) ≡ map (relabel f) (h x))
              → ∀ xs t t′ → map (relabel f) t ≡ map (relabel f) t′
              → map (relabel f) (foldl (λ s x → zipWith mergeCutEntry s (g x)) t xs)
                ≡ map (relabel f) (foldl (λ s x → zipWith mergeCutEntry s (h x)) t′ xs)
  merge-foldl f g h p []       t t′ q = q
  merge-foldl f g h p (x ∷ xs) t t′ q =
    merge-foldl f g h p xs _ _ (merge-cong f q (p x))

  ++-relabel : ∀ f {xs xs′ ys ys′}
             → map (relabel f) xs ≡ map (relabel f) xs′
             → map (relabel f) ys ≡ map (relabel f) ys′
             → map (relabel f) (xs ++ ys) ≡ map (relabel f) (xs′ ++ ys′)
  ++-relabel f {xs} {xs′} {ys} {ys′} p q =
    trans (map-++ (relabel f) xs ys)
      (trans (cong₂ _++_ p q) (sym (map-++ (relabel f) xs′ ys′)))

  -- The cutflows agree up to `f` on names, if `f` cannot tell a cut from its
  -- renaming, for a kind of renaming `P` that the liftings preserve.
  module Relabel
    (f : String → String)
    (P : ∀ {Γ Δ} → Ren Γ Δ → Set)
    (P-inner : ∀ {Γ Δ} fs {ρ : Ren Γ Δ} → P ρ → P (innerʳ fs ρ))
    (P-under : ∀ {Γ Δ} vs {ρ : Ren Γ Δ} → P ρ → P (underʳ vs ρ))
    (P-name : ∀ {Γ Δ} (ρ : Ren Γ Δ) → P ρ → (e : Expr Δ bool)
            → f (showExpr (rename ρ e)) ≡ f (showExpr e))
    where

    go : ∀ {Γ Δ} (ρ : Ren Γ Δ) → P ρ → (r : Row Γ) (r′ : Row Δ) → Reads ρ r r′
       → (a : Analysis Δ) → ∀ p w u b
       → map (relabel f) (cutflow (renameᵃ ρ a) (mkCutCtx r p w u b))
         ≡ map (relabel f) (cutflow a (mkCutCtx r′ p w u b))
    go ρ h r r′ q empty p w u b = refl
    go ρ h r r′ q (a ∥ a′) p w u b =
      ++-relabel f (go ρ h r r′ q a p w u b) (go ρ h r r′ q a′ p w u b)
    go ρ h r r′ q (channel s a) p w u b = go ρ h r r′ q a (joinPath p s) w u b
    go ρ h r r′ q (guard c a) p w u b =
      trans (cong (λ x → map (relabel f)
                           (cutflow (renameᵃ ρ a) (mkCutCtx r p w u (b ∧ x))))
                  (rename-eval u ρ r r′ q c))
            (go ρ h r r′ q a p w u (b ∧ evalExpr u r′ c))
    go ρ h r r′ q (tally c) p w u b =
      cong (_∷ [])
        (trans (cong (λ x → relabel f
                               (cutEntry u p (showExpr (rename ρ c)) w b x))
                     (rename-eval u ρ r r′ q c))
               (relabel-cutEntry f u p _ _ w b (evalExpr u r′ c) (P-name ρ h c)))
    go ρ h r r′ q (withSF k v a) p w u b =
      trans (cong (λ x → map (relabel f)
                           (cutflow (renameᵃ ρ a) (mkCutCtx r p (w * x) u b)))
                  (rename-eval u ρ r r′ q v))
            (go ρ h r r′ q a p (w * evalExpr u r′ v) u b)
    go ρ h r r′ q (hist1D n x e) p w u b = refl
    go ρ h r r′ q (bind {vs} es a) p w u b =
      trans (cong (λ v → map (relabel f)
                           (cutflow (renameᵃ (underʳ vs ρ) a)
                              (mkCutCtx (bindRow v r) p w u b)))
                  (renames-eval u ρ r r′ q es))
            (go (underʳ vs ρ) (P-under vs {ρ} h) _ _
                (under-reads vs ρ r r′ q (evalExprs u r′ es)) a p w u b)
    go {Γ} ρ h r r′ q (each {fs} {vs} c es a) p w u b =
      trans (cong (λ os → map (relabel f)
                            (foldl (λ t o → zipWith mergeCutEntry t (left o b))
                                   (left zeroObj false) os))
                  (q c))
            (merge-foldl f (λ o → left o b) (λ o → right o b) (λ o → body o b)
               (lookupRow r′ c) _ _ (body zeroObj false))
      where
        ρ′ = innerʳ fs (underʳ vs ρ)
        h′ = P-inner fs {underʳ vs ρ} (P-under vs {ρ} h)

        left : ORow fs → Bool → List CutEntry
        left o reached =
          cutflow (renameᵃ ρ′ a)
            (mkCutCtx (innerRow o (bindRow (evalExprs u r (renames ρ es)) r))
                      p w u reached)

        right : ORow fs → Bool → List CutEntry
        right o reached =
          cutflow a (mkCutCtx (innerRow o (bindRow (evalExprs u r′ es) r′))
                              p w u reached)

        body : ∀ o reached → map (relabel f) (left o reached)
                             ≡ map (relabel f) (right o reached)
        body o reached =
          trans (cong (λ v → map (relabel f)
                               (cutflow (renameᵃ ρ′ a)
                                  (mkCutCtx (innerRow o (bindRow v r)) p w u reached)))
                      (renames-eval u ρ r r′ q es))
                (go ρ′ h′ _ _
                    (inner-reads fs (underʳ vs ρ) _ _
                       (under-reads vs ρ r r′ q (evalExprs u r′ es)) o)
                    a p w u reached)

    under : ∀ {Γ Δ} (ρ : Ren Γ Δ) → P ρ → (a : Analysis Δ) → ∀ vs e
          → map (relabel f) (cutflowUnder vs (renameᵃ ρ a) e)
            ≡ map (relabel f) (cutflowUnder vs a (readEvent ρ e))
    under ρ h a vs e = each-u (universes vs)
      where
        each-u : ∀ us → map (relabel f) (concatMap
                          (λ u → cutflow (renameᵃ ρ a)
                                   (mkCutCtx (row e) "" (weight e) u true)) us)
                        ≡ map (relabel f) (concatMap
                          (λ u → cutflow a
                                   (mkCutCtx (pull ρ (row e)) "" (weight e) u true)) us)
        each-u []       = refl
        each-u (u ∷ us) =
          ++-relabel f
            (go ρ h (row e) _ (pull-reads ρ (row e)) a "" (weight e) u true)
            (each-u us)

    event : ∀ {Γ Δ} (ρ : Ren Γ Δ) → P ρ → (a : Analysis Δ) (e : Event Γ)
          → map (relabel f) (evalCutflow (renameᵃ ρ a) e)
            ≡ map (relabel f) (evalCutflow a (readEvent ρ e))
    event ρ h a e =
      trans (cong (λ vs → map (relabel f) (cutflowUnder vs (renameᵃ ρ a) e))
                  (variations-rename ρ a))
            (under ρ h a (variations a) e)

    stream : ∀ {Γ Δ} (ρ : Ren Γ Δ) → P ρ → (a : Analysis Δ) → ∀ es
           → map (relabel f) (cutflowStream (renameᵃ ρ a) es)
             ≡ map (relabel f) (cutflowStream a (map (readEvent ρ) es))
    stream ρ h a []       = refl
    stream ρ h a (e ∷ es) =
      later es (evalCutflow (renameᵃ ρ a) e) (evalCutflow a (readEvent ρ e))
            (event ρ h a e)
      where
        step : ∀ {Θ} → Analysis Θ → List CutEntry → Event Θ → List CutEntry
        step x t e′ = zipWith mergeCutEntry t (evalCutflow x e′)

        later : ∀ es t t′ → map (relabel f) t ≡ map (relabel f) t′
              → map (relabel f) (foldl (step (renameᵃ ρ a)) t es)
                ≡ map (relabel f) (foldl (step a) t′ (map (readEvent ρ) es))
        later []        t t′ q = q
        later (e′ ∷ es) t t′ q =
          later es _ _ (merge-cong f q (event ρ h a e′))

  -- Forgetting the name, under any renaming.
  module Unnamed = Relabel (λ _ → "") (λ _ → ⊤) (λ _ _ → tt) (λ _ _ → tt)
                           (λ _ _ _ → refl)

  -- Keeping the name, under renamings that do.
  module Named = Relabel id KeepsNames keeps-inner keeps-under
                         (λ ρ h e → show-rename ρ h e)

  -- The counts do not see names.
  rows-relabel : ∀ {xs ys} f → map (relabel f) xs ≡ map (relabel f) ys
               → rows xs ≡ rows ys
  rows-relabel {xs} {ys} f p =
    trans (map-∘ xs) (trans (cong rows p) (sym (map-∘ ys)))

  unrelabel : ∀ {xs ys} → map (relabel id) xs ≡ map (relabel id) ys → xs ≡ ys
  unrelabel {xs} {ys} p = trans (sym (map-id xs)) (trans p (map-id ys))

-- The counts, row by row in order, under any renaming.
rename-rows : (ρ : Ren Γ Δ) (r : Row Γ) (r′ : Row Δ) → Reads ρ r r′
            → (a : Analysis Δ) → ∀ p w u b
            → rows (cutflow (renameᵃ ρ a) (mkCutCtx r p w u b))
              ≡ rows (cutflow a (mkCutCtx r′ p w u b))
rename-rows ρ r r′ q a p w u b =
  rows-relabel (λ _ → "") (Unnamed.go ρ tt r r′ q a p w u b)

rename-rows-event : (ρ : Ren Γ Δ) (a : Analysis Δ) (e : Event Γ)
                  → rows (evalCutflow (renameᵃ ρ a) e)
                    ≡ rows (evalCutflow a (readEvent ρ e))
rename-rows-event ρ a e = rows-relabel (λ _ → "") (Unnamed.event ρ tt a e)

rename-rows-stream : (ρ : Ren Γ Δ) (a : Analysis Δ) → ∀ es
                   → rows (cutflowStream (renameᵃ ρ a) es)
                     ≡ rows (cutflowStream a (map (readEvent ρ) es))
rename-rows-stream ρ a es = rows-relabel (λ _ → "") (Unnamed.stream ρ tt a es)

-- The whole entries, if every column keeps its name.
rename-cutflow : (ρ : Ren Γ Δ) → KeepsNames ρ → (r : Row Γ) (r′ : Row Δ)
               → Reads ρ r r′ → (a : Analysis Δ) → ∀ p w u b
               → cutflow (renameᵃ ρ a) (mkCutCtx r p w u b)
                 ≡ cutflow a (mkCutCtx r′ p w u b)
rename-cutflow ρ h r r′ q a p w u b = unrelabel (Named.go ρ h r r′ q a p w u b)

rename-cutflowStream : (ρ : Ren Γ Δ) → KeepsNames ρ → (a : Analysis Δ) → ∀ es
                     → cutflowStream (renameᵃ ρ a) es
                       ≡ cutflowStream a (map (readEvent ρ) es)
rename-cutflowStream ρ h a es = unrelabel (Named.stream ρ h a es)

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

rename-≋ᶠ : (ρ : Ren Γ Δ) → KeepsNames ρ → {a b : Analysis Δ}
          → a ≋ᶠ b → renameᵃ ρ a ≋ᶠ renameᵃ ρ b
rename-≋ᶠ ρ h {a} {b} eq = mk≋ᶠ λ ctx →
  trans (back a ctx) (trans (rows-at eq _) (sym (back b ctx)))
  where
    back : ∀ x (ctx : CutCtx _)
         → cutflow (renameᵃ ρ x) ctx
           ≡ cutflow x (mkCutCtx (pull ρ (cRow ctx)) (cPath ctx) (cWeight ctx)
                                 (cVar ctx) (cReached ctx))
    back x ctx =
      rename-cutflow ρ h (cRow ctx) _ (pull-reads ρ (cRow ctx)) x
                     (cPath ctx) (cWeight ctx) (cVar ctx) (cReached ctx)

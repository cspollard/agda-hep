{-# OPTIONS --without-K --safe #-}

-- What a renaming means on rows, expressions and core programs
-- (`docs/Language.md`). `Reads ρ r r′` says that `r` holds, at the
-- column `ρ` gives, what `r′` holds at each column; for a collection, the same
-- objects, whatever the two maxima. Then on `r` the renaming of
-- a thing does what the thing does on `r′`:
--
--   * `rename-eval`: expressions have the same value, at every point;
--   * `run-rename`: a core program emits the same.
--
-- What it means for analyses is in `HEP.Semantics.Rename`.
module HEP.Semantics.Reads where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; not; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; concatMap)
open import Data.List.Properties using (concatMap-cong)
open import Data.Rational.Base using (ℚ; _*_; _+_; _≤ᵇ_)
import Data.Rational.Properties as ℚP
open import Data.Refinement using (value)
open import Relation.Nullary.Decidable.Core using (does)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)

open import HEP.DSL.Types
open import HEP.DSL.Expr
  using (Expr; Exprs; col; lit; litB; add; mul; ge; eqN; andB; orB; notB; ite;
         varied; fold; done; _≔_⨾_)
open import HEP.DSL.Renaming
open import HEP.DSL.Point using (Point; active)
open import HEP.Semantics.Expr using (evalExpr; evalExprs)
open import HEP.Core.Algebra using (cata; cata-cong)
open import HEP.Core.Program
  using (run; Program; skip; _&_; onlyIf; scale; put; forObjects; define; moments; counts)
open import HEP.Core.Rename

private variable
  Γ Δ : Schema
  τ   : BTy
  fs  : Fields

------------------------------------------------------------------------
-- Rows
------------------------------------------------------------------------

Reads : Ren Γ Δ → Row Γ → Row Δ → Set
Reads {Δ = Δ} ρ r r′ = ∀ {c} (x : Ref Δ c) → lookupSource r (ren ρ x) ≡ lookupRow r′ x

-- So a collection has the same objects.
reads-objects : ∀ {m} (ρ : Ren Γ Δ) r r′ → Reads ρ r r′ → (c : Ref Δ (objs m fs))
              → objects r (source (ren ρ c)) ≡ objects r′ c
reads-objects ρ r r′ q c = cong value (q c)

-- The row of `Δ` that `r` holds.
pull : Ren Γ Δ → Row Γ → Row Δ
pull []      r = []
pull (x ∷ ρ) r = lookupSource r x ∷ pull ρ r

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
pull-id r = reads-pull idʳ r r (λ x → trans (cong (lookupSource r) (ren-id x)) (lookup-itself r x))

pull-∘ : ∀ {Θ} (ρ : Ren Γ Δ) (σ : Ren Δ Θ) (r : Row Γ)
       → pull (ρ ∘ʳ σ) r ≡ pull σ (pull ρ r)
pull-∘ ρ σ r = reads-pull (ρ ∘ʳ σ) r _ λ x →
  trans (cong (lookupSource r) (ren-∘ ρ σ x))
        (trans (reads-through (ren σ x)) (pull-reads σ (pull ρ r) x))
  where
    reads-through : ∀ {c} (x : Source _ c)
                  → lookupSource r (through (ren ρ) x) ≡ lookupSource (pull ρ r) x
    reads-through {val _}    x            = pull-reads ρ r x
    reads-through {objs _ _} (within x p) = cong (loosen p) (pull-reads ρ r x)

private
  lookup-toScalar : ∀ Γ (r : Row Γ) (x : Ref Γ (val τ))
                  → lookupRow (scalarRow Γ r) (toScalar Γ x) ≡ lookupRow r x
  lookup-toScalar (column _ (val _) ∷ Γ)  (v ∷ r) here      = refl
  lookup-toScalar (column _ (val _) ∷ Γ)  (v ∷ r) (there x) = lookup-toScalar Γ r x
  lookup-toScalar (column _ (objs _ _) ∷ Γ) (v ∷ r) (there x) = lookup-toScalar Γ r x

  scalars-reads : ∀ {Γ} Δ (ρ : Ren Γ Δ) (r : Row Γ) (r′ : Row Δ) → Reads ρ r r′
                → Reads (innerʳ [] ρ) (scalarRow Γ r) (scalarRow Δ r′)
  scalars-reads {Γ} (column _ (val σ) ∷ Δ) ρ₀@(y ∷ ρ) r (v ∷ r′) q here =
    trans (cong (lookupSource (scalarRow Γ r)) (ren-inner-toScalar ρ₀ here))
          (trans (lookup-toScalar Γ r y) (q here))
  scalars-reads {Γ} (column n (val σ) ∷ Δ) ρ₀@(y ∷ ρ) r (v ∷ r′) q (there x) =
    trans (cong (lookupSource (scalarRow Γ r)) (tail x))
          (scalars-reads Δ ρ r r′ (λ z → q (there z)) x)
    where
      tail : ∀ {c} (x : Ref (scalars Δ) c)
           → ren (innerʳ [] ρ₀) (there x) ≡ ren (innerʳ [] ρ) x
      tail x = trans (ren-inner-[] ρ₀ (there x)) (sym (ren-inner-[] ρ x))
  scalars-reads {Γ} (column _ (objs _ _) ∷ Δ) ρ₀@(y ∷ ρ) r (v ∷ r′) q x =
    trans (cong (lookupSource (scalarRow Γ r))
                (trans (ren-inner-[] ρ₀ x) (sym (ren-inner-[] ρ x))))
          (scalars-reads Δ ρ r r′ (λ z → q (there z)) x)

-- An object's row, for any object.
inner-reads : ∀ fs (ρ : Ren Γ Δ) r r′ → Reads ρ r r′ → (o : ORow fs)
            → Reads (innerʳ fs ρ) (innerRow o r) (innerRow o r′)
inner-reads []       ρ r r′ q [] x = scalars-reads _ ρ r r′ q x
inner-reads (_ ∷ fs) ρ r r′ q (v ∷ o) here = refl
inner-reads (_ ∷ fs) ρ r r′ q (v ∷ o) (there x) =
  trans (cong (lookupSource (v ∷ innerRow o r)) (ren-inner-there fs ρ x))
        (trans (lookup-past₁ v (innerRow o r) (ren (innerʳ fs ρ) x)) (inner-reads fs ρ r r′ q o x))

under-reads : ∀ vs (ρ : Ren Γ Δ) r r′ → Reads ρ r r′ → (w : ORow vs)
            → Reads (underʳ vs ρ) (bindRow w r) (bindRow w r′)
under-reads [] ρ r r′ q [] x =
  trans (cong (lookupSource r) (ren-under-[] ρ x)) (q x)
under-reads (_ ∷ vs) ρ r r′ q (v ∷ w) here = refl
under-reads (_ ∷ vs) ρ r r′ q (v ∷ w) (there x) =
  trans (cong (lookupSource (v ∷ bindRow w r)) (ren-under-there vs ρ x))
        (trans (lookup-past₁ v (bindRow w r) (ren (underʳ vs ρ) x)) (under-reads vs ρ r r′ q w x))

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
rename-eval u ρ r r′ q (varied v s a b) with active u v s
... | true  = rename-eval u ρ r r′ q b
... | false = rename-eval u ρ r r′ q a
rename-eval u ρ r r′ q (fold {fs} c items start step result) =
  cong (λ s → evalExpr u (asRow s) result)
       (trans (cong (cata _) (reads-objects ρ r r′ q c))
              (cata-cong refl
                 (λ s o → cong (λ i → evalExprs u (stepRow s i) step)
                            (renames-eval u (innerʳ fs ρ) _ _
                               (inner-reads fs ρ r r′ q o) items))
                 (objects r′ c)))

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
run-rename u ρ r r′ q w (onlyIf c a) =
  cong₂ (λ b l → if b then l else [])
        (rename-eval u ρ r r′ q c) (run-rename u ρ r r′ q w a)
run-rename u ρ r r′ q w (scale v a) =
  trans (cong (λ x → run u r (w * x) (renameᵖ ρ a)) (rename-eval u ρ r r′ q v))
        (run-rename u ρ r r′ q (w * evalExpr u r′ v) a)
run-rename u ρ r r′ q w (put moments site e) rewrite rename-eval u ρ r r′ q e = refl
run-rename u ρ r r′ q w (put counts k e)     rewrite rename-eval u ρ r r′ q e = refl
run-rename u ρ r r′ q w (define {vs} es a) =
  trans (cong (λ v → run u (bindRow v r) w (renameᵖ (underʳ vs ρ) a))
              (renames-eval u ρ r r′ q es))
        (run-rename u (underʳ vs ρ) _ _
           (under-reads vs ρ r r′ q (evalExprs u r′ es)) w a)
run-rename u ρ r r′ q w (forObjects {fs} {vs} c es a) =
  trans (cong (concatMap _) (reads-objects ρ r r′ q c))
        (concatMap-cong
          (λ o → trans
             (cong (λ v → run u (innerRow o (bindRow v r)) w
                            (renameᵖ (innerʳ fs (underʳ vs ρ)) a))
                   (renames-eval u ρ r r′ q es))
             (run-rename u (innerʳ fs (underʳ vs ρ)) _ _
                (inner-reads fs (underʳ vs ρ) _ _
                   (under-reads vs ρ r r′ q (evalExprs u r′ es)) o)
                w a))
          (objects r′ c))

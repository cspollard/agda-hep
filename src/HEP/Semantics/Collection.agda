{-# OPTIONS --without-K --safe #-}

-- What the collections of `HEP.DSL.Collection` mean, and their laws
-- (`docs/Language.md`). `elems` is the list a value is on a row, in a
-- universe, so a variation in the cut changes which objects there are, and one
-- in a field their values. Each law holds at every point.
--
--   * `elems-≤`: a selection has at most as many objects as its source may have.
--   * `select-id`: keeping every object with its own fields is the collection.
--   * `select-fuse`: a selection of a selection is one pass
--     (without weights).
--   * `foldᶜ-eval`: a fold over a value is the fold over that list.
--   * `forEachIn-meaning`: looping over a value is looping over that list, with
--     the same records in the same order (without weights).
--   * `elems-rename`: a renamed collection reads the renamed row.
--   * `weighAll-factor`: the factor of `weighAll` is the product over the list.
module HEP.Semantics.Collection where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; not; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; map; filterᵇ; concatMap; foldl; foldr; length)
import Data.List.Properties as LP
open import Data.Bool.Properties using (T?)
open import Data.Nat.Base using (_≤_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_,_)
open import Data.Empty using (⊥)
open import Data.Rational.Base using (ℚ; 1ℚ; _+_; _*_; _≤ᵇ_)
import Data.Rational.Properties as ℚP
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable.Core using (does)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Fold as F using (Fold)
open import HEP.DSL.Rename using (Ren; ren; renameᵃ; innerʳ; toScalar)
import HEP.DSL.Rename as R
open import HEP.DSL.Point using (Point; active)
open import HEP.DSL.Collection
open Substituting
open import HEP.Core.Algebra using (next)
open import HEP.Semantics.Expr using (evalExpr; evalExprs)
import HEP.Semantics.Fold as SF
open import HEP.Semantics.Reads
open import HEP.Semantics.Meaning
open import HEP.Semantics.Meaning.Rename using (meaning-rename)

private variable
  Γ Δ        : Schema
  τ          : BTy
  fs gs I    : Fields
  A B        : Set

------------------------------------------------------------------------
-- Meaning
------------------------------------------------------------------------

elems : Point → Row Γ → Coll Γ gs → List (ORow gs)
elems u r (whole c)                = objects r c
elems u r (selectRef c keep fields) =
  map (λ o → evalExprs u (innerRow o r) fields)
      (filterᵇ (λ o → evalExpr u (innerRow o r) keep) (objects r c))

-- No more objects than the source may have.
elems-≤ : ∀ u (r : Row Γ) (C : Coll Γ gs) → length (elems u r C) ≤ mostOf C
elems-≤ u r (whole c)                 = objects-≤ r c
elems-≤ u r (selectRef c keep fields) =
  subst (_≤ _) (sym (LP.length-map _ (filterᵇ passes (objects r c))))
    (ℕP.≤-trans (LP.length-filter (λ o → T? (passes o)) (objects r c)) (objects-≤ r c))
  where passes = λ o → evalExpr u (innerRow o r) keep

------------------------------------------------------------------------
-- Substitution
------------------------------------------------------------------------

private
  module _ (flat : ∀ {hs m} → Ref Δ (objs m hs) → ⊥) (σ : ∀ {τ} → Ref Δ (val τ) → Expr Γ τ)
           (u : Point) (r : Row Γ) (r′ : Row Δ)
           (ok : ∀ {τ} (x : Ref Δ (val τ)) → evalExpr u r (σ x) ≡ lookupRow r′ x) where
    sub-eval  : (e : Expr Δ τ) → evalExpr u r (sub flat σ e) ≡ evalExpr u r′ e
    subs-eval : (es : Exprs Δ I) → evalExprs u r (subs flat σ es) ≡ evalExprs u r′ es
    sub-eval (col x)     = ok x
    sub-eval (lit _)     = refl
    sub-eval (litB _)    = refl
    sub-eval (add a b)   = cong₂ _+_ (sub-eval a) (sub-eval b)
    sub-eval (mul a b)   = cong₂ _*_ (sub-eval a) (sub-eval b)
    sub-eval (ge a b)    = cong₂ (λ x y → y ≤ᵇ x) (sub-eval a) (sub-eval b)
    sub-eval (eqN a b)   =
      cong₂ (λ x y → does (x ℚP.≟ y)) (sub-eval a) (sub-eval b)
    sub-eval (andB a b)  = cong₂ _∧_ (sub-eval a) (sub-eval b)
    sub-eval (orB a b)   = cong₂ _∨_ (sub-eval a) (sub-eval b)
    sub-eval (notB a)    = cong not (sub-eval a)
    sub-eval (ite c t f) rewrite sub-eval c | sub-eval t | sub-eval f = refl
    sub-eval (varied v s a b) with active u v s
    ... | true  = sub-eval b
    ... | false = sub-eval a
    sub-eval (fold c _ _ _ _) with () ← flat c
    subs-eval done         = refl
    subs-eval (n ≔ e ⨾ es) = cong₂ _∷_ (sub-eval e) (subs-eval es)

  lookup-fromScalar : ∀ Γ (r : Row Γ) (x : Ref (scalars Γ) (val τ))
                    → lookupRow (scalarRow Γ r) x ≡ lookupRow r (fromScalar Γ x)
  lookup-fromScalar (column _ (val _) ∷ Γ)  (v ∷ r) here      = refl
  lookup-fromScalar (column _ (val _) ∷ Γ)  (v ∷ r) (there x) = lookup-fromScalar Γ r x
  lookup-fromScalar (column _ (objs _ _) ∷ Γ) (v ∷ r) x         = lookup-fromScalar Γ r x

  lookup-toScalar : ∀ Γ (r : Row Γ) (x : Ref Γ (val τ))
                  → lookupRow (scalarRow Γ r) (toScalar Γ x) ≡ lookupRow r x
  lookup-toScalar (column _ (val _) ∷ Γ)  (v ∷ r) here      = refl
  lookup-toScalar (column _ (val _) ∷ Γ)  (v ∷ r) (there x) = lookup-toScalar Γ r x
  lookup-toScalar (column _ (objs _ _) ∷ Γ) (v ∷ r) (there x) = lookup-toScalar Γ r x

  lookup-event : ∀ fs {Γ} (o : ORow fs) (r : Row Γ) (x : Ref Γ (val τ))
               → lookupRow (innerRow o r) (eventRef fs x) ≡ lookupRow r x
  lookup-event []       {Γ} []      r x = lookup-toScalar Γ r x
  lookup-event (_ ∷ fs)     (_ ∷ o) r x = lookup-event fs o r x

  beside-eval : ∀ u (r : Row Γ) (r′ : Row Δ) (fields : Exprs Γ gs)
                  (scalar : ∀ {τ} → Ref Δ (val τ) → Expr Γ τ)
              → (∀ {τ} (x : Ref Δ (val τ)) → evalExpr u r (scalar x) ≡ lookupRow r′ x)
              → (x : Ref (inner gs Δ) (val τ))
              → evalExpr u r (beside fields scalar x)
                ≡ lookupRow (innerRow (evalExprs u r fields) r′) x
  beside-eval {Δ = Δ} u r r′ done scalar ok x =
    trans (ok (fromScalar Δ x)) (sym (lookup-fromScalar Δ r′ x))
  beside-eval u r r′ (_ ≔ e ⨾ _)  scalar ok here      = refl
  beside-eval u r r′ (_ ≔ _ ⨾ es) scalar ok (there x) = beside-eval u r r′ es scalar ok x

  tabulate-row : ∀ u (r : Row Γ) (o : ORow gs) (g : ∀ {τ} → Ref (vars gs) (val τ) → Expr Γ τ)
               → (∀ {τ} (x : Ref (vars gs) (val τ)) → evalExpr u r (g x) ≡ lookupRow (asRow o) x)
               → evalExprs u r (F.tabulate g) ≡ o
  tabulate-row u r []      g p = refl
  tabulate-row u r (_ ∷ o) g p =
    cong₂ _∷_ (p here) (tabulate-row u r o (λ x → g (there x)) (λ x → p (there x)))

  lookup-field : ∀ fs {Γ} (o : ORow fs) (r : Row Γ) (x : Ref (vars fs) (val τ))
               → lookupRow (innerRow o r) (fieldRef fs x) ≡ lookupRow (asRow o) x
  lookup-field (_ ∷ fs) (_ ∷ o) r here      = refl
  lookup-field (_ ∷ fs) (_ ∷ o) r (there x) = lookup-field fs o r x

  allFields-eval : ∀ u (o : ORow fs) (r : Row Γ) → evalExprs u (innerRow o r) (allFields fs) ≡ o
  allFields-eval {fs = fs} u o r = tabulate-row u _ o _ (lookup-field fs o r)

------------------------------------------------------------------------
-- Laws of the values
------------------------------------------------------------------------

private
  filter-true : (xs : List A) → filterᵇ (λ _ → true) xs ≡ xs
  filter-true []       = refl
  filter-true (x ∷ xs) = cong (x ∷_) (filter-true xs)

  filter-cong : {p q : A → Bool} → (∀ x → p x ≡ q x) → ∀ xs → filterᵇ p xs ≡ filterᵇ q xs
  filter-cong e []       = refl
  filter-cong {q = q} e (x ∷ xs) rewrite e x with q x
  ... | true  = cong (x ∷_) (filter-cong e xs)
  ... | false = filter-cong e xs

  -- Keep, compute, keep, compute: once over the list.
  filter-map-filter : (p : A → Bool) (f : A → B) (q : B → Bool) → ∀ xs
                    → filterᵇ q (map f (filterᵇ p xs))
                      ≡ map f (filterᵇ (λ x → p x ∧ q (f x)) xs)
  filter-map-filter p f q []       = refl
  filter-map-filter p f q (x ∷ xs) with p x
  ... | false = filter-map-filter p f q xs
  ... | true with q (f x)
  ...   | true  = cong (f x ∷_) (filter-map-filter p f q xs)
  ...   | false = filter-map-filter p f q xs

  concatMap-select : {C : Set} (p : A → Bool) (f : A → B) (k : B → List C) → ∀ xs
                   → concatMap (λ x → if p x then k (f x) else []) xs
                     ≡ concatMap k (map f (filterᵇ p xs))
  concatMap-select p f k []       = refl
  concatMap-select p f k (x ∷ xs) with p x
  ... | true  = cong (k (f x) ++_) (concatMap-select p f k xs)
  ... | false = concatMap-select p f k xs

select-id : ∀ {m} u (r : Row Γ) (c : Ref Γ (objs m fs))
          → elems u r (selectRef c (litB true) (allFields fs)) ≡ elems u r (whole c)
select-id u r c =
  trans (cong (map _) (filter-true (objects r c)))
        (trans (LP.map-cong (λ o → allFields-eval u o r) (objects r c))
               (LP.map-id (objects r c)))

select-fuse : ∀ u (r : Row Γ) (C : Coll Γ fs) (k : Expr (inner fs Γ) bool)
                (f : Exprs (inner fs Γ) gs)
            → elems u r (refine C k f)
              ≡ map (λ o → evalExprs u (innerRow o r) f)
                    (filterᵇ (λ o → evalExpr u (innerRow o r) k) (elems u r C))
select-fuse u r (whole c) k f = refl
select-fuse {Γ} {fs} u r (selectRef {fs = es} c k₁ f₁) k₂ f₂ =
  trans (cong (map _) (filter-cong {q = λ o → p₁ o ∧ p₂ (g₁ o)}
                         (λ o → cong (p₁ o ∧_) (sub-eval (noColls fs) σ′ u _ (at o) (ok o) k₂)) os))
    (trans (LP.map-cong (λ o → subs-eval (noColls fs) σ′ u _ (at o) (ok o) f₂) kept)
      (trans (LP.map-∘ {g = g₂} {f = g₁} kept)
             (cong (map g₂) (sym (filter-map-filter p₁ g₁ p₂ os)))))
  where
    os = objects r c
    p₁ = λ o → evalExpr u (innerRow o r) k₁
    g₁ = λ o → evalExprs u (innerRow o r) f₁
    p₂ = λ o → evalExpr u (innerRow o r) k₂
    g₂ = λ o → evalExprs u (innerRow o r) f₂
    at = λ o → innerRow (g₁ o) r
    kept = filterᵇ (λ o → p₁ o ∧ p₂ (g₁ o)) os

    σ′ : ∀ {τ} → Ref (inner fs Γ) (val τ) → Expr (inner es Γ) τ
    σ′ = beside f₁ (λ x → col (eventRef es x))

    ok : ∀ o {τ} (x : Ref (inner fs Γ) (val τ))
       → evalExpr u (innerRow o r) (σ′ x)
         ≡ lookupRow (innerRow (evalExprs u (innerRow o r) f₁) r) x
    ok o = beside-eval u (innerRow o r) r f₁ _ (lookup-event es o r)

------------------------------------------------------------------------
-- Folds
------------------------------------------------------------------------

private
  run-guarded : ∀ u (f : Fold I τ) (k : A → Bool) (g : A → ORow I) xs
              → SF.run u (guarded f) (map (λ x → k x ∷ g x) xs) ≡ SF.run u f (map g (filterᵇ k xs))
  run-guarded {I = I} {A = A} u f k g xs =
    trans (SF.run-prefilter u (col here) (F.premap rest f) (map h xs))
      (trans (SF.run-premap u rest f (filterᵇ keeps (map h xs))) (cong (SF.run u f) (tails xs)))
    where
      h : A → ORow (("keep" , bool) ∷ I)
      h x = k x ∷ g x

      rest : Exprs (vars (("keep" , bool) ∷ I)) I
      rest = F.tabulate {J = I} (λ x → col (there x))

      keeps : ORow (("keep" , bool) ∷ I) → Bool
      keeps = SF.apply u (col here)

      tails : ∀ xs → map (λ o → evalExprs u (asRow o) rest) (filterᵇ keeps (map h xs))
                     ≡ map g (filterᵇ k xs)
      tails []       = refl
      tails (x ∷ xs) with k x
      ... | true  = cong₂ _∷_ (tabulate-row u _ (g x) _ (λ _ → refl)) (tails xs)
      ... | false = tails xs

-- A fold over a value, whatever its start, step, state and result, is the fold
-- over the selected, mapped list.
foldᶜ-eval : ∀ u (r : Row Γ) (C : Coll Γ gs) (items : Exprs (inner gs Γ) I) (f : Fold I τ)
           → evalExpr u r (foldᶜ C items f)
             ≡ SF.run u f (map (λ o → evalExprs u (innerRow o r) items) (elems u r C))
foldᶜ-eval u r (whole c) items f = SF.run-over u r c items f
foldᶜ-eval {Γ} {gs} u r (selectRef {fs = es} c keep fields) items f =
  trans (SF.run-over u r c ("keep" ≔ keep ⨾ subs (noColls gs) σ items) (guarded f))
    (trans (run-guarded u f p (λ o → evalExprs u (innerRow o r) (subs (noColls gs) σ items)) os)
      (cong (SF.run u f)
        (trans (LP.map-cong (λ o → subs-eval (noColls gs) σ u _ (innerRow (g o) r) (ok o) items)
                            (filterᵇ p os))
               (LP.map-∘ {g = λ o → evalExprs u (innerRow o r) items} {f = g} (filterᵇ p os)))))
  where
    os = objects r c
    p  = λ o → evalExpr u (innerRow o r) keep
    g  = λ o → evalExprs u (innerRow o r) fields

    σ : ∀ {τ} → Ref (inner gs Γ) (val τ) → Expr (inner es Γ) τ
    σ = beside fields (λ x → col (eventRef es x))

    ok : ∀ o {τ} (x : Ref (inner gs Γ) (val τ))
       → evalExpr u (innerRow o r) (σ x)
         ≡ lookupRow (innerRow (evalExprs u (innerRow o r) fields) r) x
    ok o = beside-eval u (innerRow o r) r fields _ (lookup-event es o r)

------------------------------------------------------------------------
-- Loops
------------------------------------------------------------------------

private
  through-reads : ∀ gs fs (v : ORow gs) (o : ORow fs) (r : Row Γ)
                → Reads (throughʳ gs fs) (bindRow v (innerRow o r)) (innerRow v r)
  through-reads {Γ} gs fs v o r {objs _ _} x with () ← noColls gs x
  through-reads {Γ} gs fs v o r {val _}  x =
    trans (cong (lookupRow (bindRow v (innerRow o r)))
                (R.ren-tabulate (inner gs Γ) (through gs fs) x))
          (go gs v x)
    where
      go : ∀ gs (v : ORow gs) {τ} (x : Ref (inner gs Γ) (val τ))
         → lookupRow (bindRow v (innerRow o r)) (throughᵛ gs fs x) ≡ lookupRow (innerRow v r) x
      go []       []      x = trans (lookup-event fs o r (fromScalar Γ x))
                                    (sym (lookup-fromScalar Γ r x))
      go (_ ∷ gs) (_ ∷ v) here      = refl
      go (_ ∷ gs) (_ ∷ v) (there x) = go gs v x

forEachIn-meaning : ∀ u (C : Coll Γ gs) (a : Analysis (inner gs Γ)) w r
                  → meaning u (forEachIn C a) w r
                    ≡ concatMap (λ o → meaning u a w (innerRow o r)) (elems u r C)
forEachIn-meaning u (whole c) a w r = meaning-each u c done a w r
forEachIn-meaning {gs = gs} u (selectRef {fs = es} c keep fields) a w r =
  trans (meaning-each u c done _ w r)
    (trans (LP.concatMap-cong one (objects r c))
           (concatMap-select _ _ (λ o → meaning u a w (innerRow o r)) (objects r c)))
  where
    one : ∀ o → meaning u (guard keep (bind fields (renameᵃ (throughʳ gs es) a))) w (innerRow o r)
                ≡ (if evalExpr u (innerRow o r) keep
                   then meaning u a w (innerRow (evalExprs u (innerRow o r) fields) r) else [])
    one o =
      trans (meaning-keep u keep _ w (innerRow o r))
        (cong (λ m → if evalExpr u (innerRow o r) keep then m else [])
          (trans (meaning-bind u fields _ w (innerRow o r))
                 (meaning-rename u (throughʳ gs es) _ _
                    (through-reads gs es (evalExprs u (innerRow o r) fields) o r) a w)))

------------------------------------------------------------------------
-- Renaming
------------------------------------------------------------------------

elems-rename : ∀ u (ρ : Ren Γ Δ) r r′ → Reads ρ r r′ → (C : Coll Δ gs)
             → elems u r (renameᶜ ρ C) ≡ elems u r′ C
elems-rename u ρ r r′ q (whole c) = reads-objects ρ r r′ q c
elems-rename u ρ r r′ q (selectRef {fs} c k f) =
  trans (cong (λ xs → map _ (filterᵇ _ xs)) (reads-objects ρ r r′ q c))
    (trans (cong (map _)
             (filter-cong {q = λ o → evalExpr u (innerRow o r′) k}
               (λ o → rename-eval u (innerʳ fs ρ) _ _ (inner-reads fs ρ r r′ q o) k)
               (objects r′ c)))
           (LP.map-cong (λ o → renames-eval u (innerʳ fs ρ) _ _ (inner-reads fs ρ r r′ q o) f)
                        (filterᵇ (λ o → evalExpr u (innerRow o r′) k) (objects r′ c))))

------------------------------------------------------------------------
-- Weights
------------------------------------------------------------------------

private
  prod : List ℚ → ℚ
  prod = foldr _*_ 1ℚ

  value : ORow (("x" , num) ∷ []) → ℚ
  value (x ∷ []) = x

  run-product : ∀ u xs → SF.run u F.product xs ≡ prod (map value xs)
  run-product u xs = trans (go xs 1ℚ) (ℚP.*-identityˡ _)
    where
      go : ∀ xs (s : ℚ)
         → SF.apply u (Fold.result F.product) (foldl (next (SF.denote u F.product)) (s ∷ []) xs)
           ≡ s * prod (map value xs)
      go []              s = sym (ℚP.*-identityʳ s)
      go ((x ∷ []) ∷ xs) s = trans (go xs (s * x)) (ℚP.*-assoc s x _)

-- What `weighAll` weighs the event by.
weighAll-factor : ∀ u (r : Row Γ) (C : Coll Γ gs) (w : Expr (inner gs Γ) num)
                → evalExpr u r (foldᶜ C ("x" ≔ w ⨾ done) F.product)
                  ≡ foldr _*_ 1ℚ (map (λ o → evalExpr u (innerRow o r) w) (elems u r C))
weighAll-factor u r C w =
  trans (foldᶜ-eval u r C ("x" ≔ w ⨾ done) F.product)
    (trans (run-product u (map _ (elems u r C))) (cong prod (sym (LP.map-∘ (elems u r C)))))

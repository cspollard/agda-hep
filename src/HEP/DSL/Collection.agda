{-# OPTIONS --without-K --safe #-}

-- Collections as values (`docs/Language.md`). A `Coll Γ gs` is a
-- collection computed from one of the row: for each object of a source column,
-- in order, those that pass one cut, each with a tuple of computed fields `gs`.
-- It is a pure map: it has no weights and records nothing.
--
--   goodJets = select "jets" (ge pt′ (litN 40)) ("pt" ≔ pt′ ⨾ done)
--
-- Folds and loops over it are derived forms. They expand to the syntax of
-- today (`fold`, `each`, `guard`, `bind`), so there is no new generator or leaf
-- and the core and the kernels need nothing:
--   * `foldᶜ` folds over the source, with the items read through the fields and
--     the step skipping the objects that fail (`countIn`, `sumIn`, `leadingIn`);
--   * `forEachIn` loops over the source, cuts, binds the fields and runs the
--     body, moved by a renaming.
-- A field that failing objects also compute is dropped by the cut.
--
-- The weights of objects are ordinary fields. `withSF s (# "sf")` inside a loop
-- weighs each object's fills by its own factor. `weighAll` weighs the event by
-- the product over the objects of the value, so it leaves out those that failed.
--
-- A selection has no more objects than its source (`mostOf`). The maximum is that
-- of the source: the objects of an event that are read are the first `m` jets, and
-- the good ones are chosen among them.
--
-- What these mean is in `HEP.Semantics.Collection`.
module HEP.DSL.Collection where

open import Data.Bool.Base using (T; true)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using ([]; _∷_) renaming (_++_ to _++ˡ_)
open import Data.Maybe.Base using (is-just)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)
open import Data.String.Base using (String)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Fold as F using (Fold)
open import HEP.DSL.Rename
  using (Ren; ren; Source; source; rename; renames; renameᵃ; toScalar; innerʳ)
import HEP.DSL.Rename as R
open import HEP.DSL.Step using (Step; weighˢ)

private variable
  Γ Δ      : Schema
  τ        : BTy
  fs gs I  : Fields
  m        : ℕ

------------------------------------------------------------------------
-- Values
------------------------------------------------------------------------

-- What one object of the source is kept for, and what is computed of it. Both
-- read the object's fields and the event's scalars. `whole` is apart from a
-- `selectRef` that keeps everything, which means the same
-- (`HEP.Semantics.Collection.select-id`), so that a collection passed on costs
-- nothing.
data Coll (Γ : Schema) : Fields → Set where
  whole     : ∀ {fs m} → Ref Γ (objs m fs) → Coll Γ fs
  selectRef : ∀ {fs gs m} → Ref Γ (objs m fs) → (keep : Expr (inner fs Γ) bool)
            → (fields : Exprs (inner fs Γ) gs) → Coll Γ gs

-- The most objects it has: those of its source.
mostOf : Coll Γ fs → ℕ
mostOf (whole {m = m} _)         = m
mostOf (selectRef {m = m} _ _ _) = m

-- The same, from the source's name.
from : (name : String) {p : T (is-just (findColl name Γ))}
     → Coll Γ (fields (fromIsJust (findColl name Γ) p))
from {Γ} name {p} = whole (collRef (fromIsJust (findColl name Γ) p))

select : (name : String) {p : T (is-just (findColl name Γ))}
       → Expr (inner (fields (fromIsJust (findColl name Γ) p)) Γ) bool
       → Exprs (inner (fields (fromIsJust (findColl name Γ) p)) Γ) gs
       → Coll Γ gs
select {Γ} name {p} = selectRef (collRef (fromIsJust (findColl name Γ) p))

------------------------------------------------------------------------
-- What the derived forms are built from
------------------------------------------------------------------------

-- Not for users: a module, so that `open import` does not bring its names.
module Substituting where

  -- Substituting for the columns of a schema without collections, so that there
  -- is no fold to go under. An object's row is one, which is why a definition on
  -- objects may be substituted, and one on events may not.
  module _ (flat : ∀ {m hs} → Ref Δ (objs m hs) → ⊥) (σ : ∀ {τ} → Ref Δ (val τ) → Expr Γ τ) where
    sub  : Expr Δ τ → Expr Γ τ
    subs : Exprs Δ I → Exprs Γ I
    sub (col x)          = σ x
    sub (lit d)          = lit d
    sub (litB b)         = litB b
    sub (add a b)        = add (sub a) (sub b)
    sub (mul a b)        = mul (sub a) (sub b)
    sub (ge a b)         = ge (sub a) (sub b)
    sub (eqN a b)        = eqN (sub a) (sub b)
    sub (andB a b)       = andB (sub a) (sub b)
    sub (orB a b)        = orB (sub a) (sub b)
    sub (notB a)         = notB (sub a)
    sub (ite c t f)      = ite (sub c) (sub t) (sub f)
    sub (varied p s a b) = varied p s (sub a) (sub b)
    sub (fold c _ _ _ _) = ⊥-elim (flat c)
    subs done            = done
    subs (n ≔ e ⨾ es)    = n ≔ sub e ⨾ subs es

  -- A scalar column of the event, among all of its columns.
  fromScalar : ∀ Γ → Ref (scalars Γ) (val τ) → Ref Γ (val τ)
  fromScalar (column _ (val _) ∷ Γ)  here      = here
  fromScalar (column _ (val _) ∷ Γ)  (there x) = there (fromScalar Γ x)
  fromScalar (column _ (objs _ _) ∷ Γ) x         = there (fromScalar Γ x)

  -- A scalar of the event, from beside an object. By position, so a field of
  -- the same name does not capture it.
  eventRef : ∀ fs {Γ} → Ref Γ (val τ) → Ref (inner fs Γ) (val τ)
  eventRef []       {Γ} x = toScalar Γ x
  eventRef (_ ∷ fs)     x = there (eventRef fs x)

  -- What a column of one object of `Δ` is, given the object's fields and the
  -- event's scalars.
  beside : (fields : Exprs Γ gs) (scalar : ∀ {τ} → Ref Δ (val τ) → Expr Γ τ)
         → Ref (inner gs Δ) (val τ) → Expr Γ τ
  beside {Δ = Δ} done     scalar x         = scalar (fromScalar Δ x)
  beside (_ ≔ e ⨾ _)      scalar here      = e
  beside (_ ≔ _ ⨾ es)     scalar (there x) = beside es scalar x

  -- The row of an object of the value, from the source object's row with the
  -- computed fields bound ahead of it.
  throughᵛ : ∀ gs fs → Ref (inner gs Γ) (val τ) → Ref (vars gs ++ˡ inner fs Γ) (val τ)
  throughᵛ {Γ} []       fs x         = eventRef fs (fromScalar Γ x)
  throughᵛ     (_ ∷ gs) fs here      = here
  throughᵛ     (_ ∷ gs) fs (there x) = there (throughᵛ gs fs x)

  through : ∀ gs fs {c} → Ref (inner gs Γ) c → Source (vars gs ++ˡ inner fs Γ) c
  through gs fs {val _}  x = throughᵛ gs fs x
  through gs fs {objs _ _} x = ⊥-elim (noColls gs x)

  throughʳ : ∀ gs fs → Ren (vars gs ++ˡ inner fs Γ) (inner gs Γ)
  throughʳ {Γ} gs fs = R.tabulate (inner gs Γ) (through gs fs)

open Substituting

------------------------------------------------------------------------
-- All the fields, and definitions from definitions
------------------------------------------------------------------------

fieldRef : ∀ fs {Γ} → Ref (vars fs) (val τ) → Ref (inner fs Γ) (val τ)
fieldRef (_ ∷ fs) here      = here
fieldRef (_ ∷ fs) (there x) = there (fieldRef fs x)

-- The fields of an object, as they are.
allFields : ∀ fs {Γ} → Exprs (inner fs Γ) fs
allFields fs = F.tabulate (λ x → col (fieldRef fs x))

-- A selection of a selection. The second reads the fields of the first and the
-- same event, and the two are one selection of the source: one loop, one cut.
refine : Coll Γ fs → Expr (inner fs Γ) bool → Exprs (inner fs Γ) gs → Coll Γ gs
refine (whole c) keep fields = selectRef c keep fields
refine {Γ} {fs} (selectRef {fs = es} c k₁ f₁) k₂ f₂ =
  selectRef c (andB k₁ (sub (noColls fs) σ k₂)) (subs (noColls fs) σ f₂)
  where
    σ : ∀ {τ} → Ref (inner fs Γ) (val τ) → Expr (inner es Γ) τ
    σ = beside f₁ (λ x → col (eventRef es x))

-- A collection written on `Δ`, moved to `Γ`.
renameᶜ : Ren Γ Δ → Coll Δ fs → Coll Γ fs
renameᶜ ρ (whole c)          = whole (source (ren ρ c))
renameᶜ ρ (selectRef {fs} c k f) =
  selectRef (source (ren ρ c)) (rename (innerʳ fs ρ) k) (renames (innerʳ fs ρ) f)

------------------------------------------------------------------------
-- Folds
------------------------------------------------------------------------

-- Any fold, skipping the objects whose first item is false. It is the step that
-- is guarded: giving the failing objects zero items would be wrong for folds
-- that do not add, such as `count` and `leading`.
guarded : Fold I τ → Fold (("keep" , bool) ∷ I) τ
guarded {I = I} f =
  F.prefilter (col here) (F.premap (F.tabulate {J = I} (λ x → col (there x))) f)

-- Any fold over the objects of the value. The items read its fields.
foldᶜ : (C : Coll Γ gs) → Exprs (inner gs Γ) I → Fold I τ → Expr Γ τ
foldᶜ (whole c) items f = F.overRef c items f
foldᶜ {Γ} {gs} (selectRef {fs = es} c keep fields) items f =
  F.overRef c ("keep" ≔ keep ⨾ subs (noColls gs) (beside fields (λ x → col (eventRef es x))) items)
            (guarded f)

countIn : Coll Γ gs → Expr Γ num
countIn C = foldᶜ C done F.count

sumIn : Coll Γ gs → Expr (inner gs Γ) num → Expr Γ num
sumIn C e = foldᶜ C ("x" ≔ e ⨾ done) F.sum

-- `value` of the object with the largest `key` (the first such), and `z` if the
-- value has no object.
leadingIn : Coll Γ gs → (key value : Expr (inner gs Γ) num) → Decimal → Expr Γ num
leadingIn C k v z = foldᶜ C ("k" ≔ k ⨾ "v" ≔ v ⨾ done) (F.leading z)

------------------------------------------------------------------------
-- Loops
------------------------------------------------------------------------

-- The body once per object of the value. The cut is silent. Values computed
-- once per event are bound first (`bind`, `letˢ`), and the collection defined
-- over the larger schema.
forEachIn : Coll Γ gs → Analysis (inner gs Γ) → Analysis Γ
forEachIn (whole c) a = each c done a
forEachIn {gs = gs} (selectRef {fs = es} c keep fields) a =
  each c done (guard keep (bind fields (renameᵃ (throughʳ gs es) a)))

------------------------------------------------------------------------
-- Cutflow rows and weights
------------------------------------------------------------------------

-- One row, called `name`: each object of the source passes or fails the cut.
-- A selection of a `refine`d value counts from the source. Written twice in one
-- channel it is refused, as cuts are (`HEP.Backend.Check`).
countObjects : String → Coll Γ gs → Analysis Γ
countObjects n (whole c)         = each c done (tally n (litB true))
countObjects n (selectRef c k _) = each c done (tally n k)

-- The joint weight: the event is weighed by the product of `w` over the objects
-- of the value. The slot is counted once per application, not once per object.
-- A factor of the objects that fail, such as an inefficiency, needs the product
-- over the source: `weighAll s (from "jets") (ite keep sf ineff)`.
weighAll : String → (C : Coll Γ gs) → Expr (inner gs Γ) num → Step Γ Γ
weighAll s C w = weighˢ s (foldᶜ C ("x" ≔ w ⨾ done) F.product)

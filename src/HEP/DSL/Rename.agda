{-# OPTIONS --without-K --safe #-}

-- Renamings (`docs/Categories.md` §9.3) acting on analyses, by replacing
-- references, also inside `fold` and `each`; nothing is copied. So an analysis
-- written on `Δ` runs on `Γ`. At an arrow only the arrow is renamed
-- (`renameArr`), and what comes after it is left alone. The renamings and their
-- action on expressions are in `HEP.DSL.Renaming`, re-exported here.
--
-- Proved here, as equalities of syntax:
--   * identity and composite renamings act as the identity and the composite
--     (`renameᵃ-id`, `renameᵃ-∘`);
--   * an analysis and its renaming mention the same variations
--     (`variations-rename`).
--
-- A renaming keeps the names of the cutflow rows.
--
-- What a renaming means is in `HEP.Semantics.Rename`.
module HEP.DSL.Rename where

open import Data.Bool.Base using (Bool; true; false; _∧_; not; if_then_else_; T)
open import Data.Bool.ListAction using (any)
open import Data.List.Base using (List; []; _∷_) renaming (_++_ to _++ˡ_; map to mapˡ)
open import Data.Maybe.Base using (Maybe; just; nothing; is-just)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.String.Base using (String)
import Data.String.Properties as StrP
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary.Decidable.Core using (does)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Arrow
open import HEP.DSL.Renaming public
open import HEP.DSL.Variations using (unionℕ; exprVars; exprsVars; variations)

private variable
  Γ Δ Θ : Schema
  τ     : BTy
  c     : CTy
  fs    : Fields

------------------------------------------------------------------------
-- The action
------------------------------------------------------------------------

renameᵃ : Ren Γ Δ → Analysis Δ → Analysis Γ
renameᵃ ρ empty          = empty
renameᵃ ρ (a ∥ b)        = renameᵃ ρ a ∥ renameᵃ ρ b
renameᵃ ρ (channel s a)  = channel s (renameᵃ ρ a)
renameᵃ ρ (guard c a)    = guard (rename ρ c) (renameᵃ ρ a)
renameᵃ ρ (tally n c)    = tally n (rename ρ c)
renameᵃ ρ (withSF k w a) = withSF k (rename ρ w) (renameᵃ ρ a)
renameᵃ ρ (hist1D n x e) = hist1D n x (rename ρ e)
renameᵃ ρ (each {fs} {vs} c es a) =
  each (ren ρ c) (renames ρ es) (renameᵃ (innerʳ fs (underʳ vs ρ)) a)
renameᵃ ρ (bind {vs} es a) = bind (renames ρ es) (renameᵃ (underʳ vs ρ) a)
-- Only the arrow changes: what comes after it reads the same columns.
renameᵃ ρ (along f a)    = along (renameArr ρ f) a

-- The counted combinators commute with renaming on the nose, as `guard` and
-- `withSF` do by definition. A row keeps its name, so for `when`, which names
-- it by the printed cut, the name stays the one printed before renaming.
rename-whenAs : (ρ : Ren Γ Δ) (n : String) (c : Expr Δ bool) (a : Analysis Δ)
              → renameᵃ ρ (whenAs n c a) ≡ whenAs n (rename ρ c) (renameᵃ ρ a)
rename-whenAs ρ n c a = refl

rename-branchAs : (ρ : Ren Γ Δ) (n : String) (c : Expr Δ bool) (t f : Analysis Δ)
                → renameᵃ ρ (branchAs n c t f)
                  ≡ branchAs n (rename ρ c) (renameᵃ ρ t) (renameᵃ ρ f)
rename-branchAs ρ n c t f = refl

------------------------------------------------------------------------
-- Functoriality
------------------------------------------------------------------------

private
  cong₃ : ∀ {A B C D : Set} (f : A → B → C → D) {a a′ b b′ c c′}
        → a ≡ a′ → b ≡ b′ → c ≡ c′ → f a b c ≡ f a′ b′ c′
  cong₃ f refl refl refl = refl

renameᵃ-id : (a : Analysis Γ) → renameᵃ idʳ a ≡ a
renameᵃ-id empty          = refl
renameᵃ-id (a ∥ b)        = cong₂ _∥_ (renameᵃ-id a) (renameᵃ-id b)
renameᵃ-id (channel s a)  = cong (channel s) (renameᵃ-id a)
renameᵃ-id (guard c a)    = cong₂ guard (rename-id c) (renameᵃ-id a)
renameᵃ-id (tally n c)    = cong (tally n) (rename-id c)
renameᵃ-id (withSF k w a) = cong₂ (withSF k) (rename-id w) (renameᵃ-id a)
renameᵃ-id (hist1D n x e) = cong (hist1D n x) (rename-id e)
renameᵃ-id (each {fs} {vs} c es a) =
  cong₃ each (ren-id c) (renames-id es)
    (trans (cong (λ σ → renameᵃ (innerʳ fs σ) a) (underʳ-id vs))
      (trans (cong (λ σ → renameᵃ σ a) (innerʳ-id fs)) (renameᵃ-id a)))
renameᵃ-id (bind {vs} es a) =
  cong₂ bind (renames-id es)
        (trans (cong (λ σ → renameᵃ σ a) (underʳ-id vs)) (renameᵃ-id a))
renameᵃ-id (along f a) = cong (λ g → along g a) (renameArr-id f)

renameᵃ-∘ : (ρ : Ren Γ Δ) (σ : Ren Δ Θ) (a : Analysis Θ)
          → renameᵃ (ρ ∘ʳ σ) a ≡ renameᵃ ρ (renameᵃ σ a)
renameᵃ-∘ ρ σ empty          = refl
renameᵃ-∘ ρ σ (a ∥ b)        = cong₂ _∥_ (renameᵃ-∘ ρ σ a) (renameᵃ-∘ ρ σ b)
renameᵃ-∘ ρ σ (channel s a)  = cong (channel s) (renameᵃ-∘ ρ σ a)
renameᵃ-∘ ρ σ (guard c a)    = cong₂ guard (rename-∘ ρ σ c) (renameᵃ-∘ ρ σ a)
renameᵃ-∘ ρ σ (tally n c)    = cong (tally n) (rename-∘ ρ σ c)
renameᵃ-∘ ρ σ (withSF k w a) =
  cong₂ (withSF k) (rename-∘ ρ σ w) (renameᵃ-∘ ρ σ a)
renameᵃ-∘ ρ σ (hist1D n x e) = cong (hist1D n x) (rename-∘ ρ σ e)
renameᵃ-∘ ρ σ (each {fs} {vs} c es a) =
  cong₃ each (ren-∘ ρ σ c) (renames-∘ ρ σ es)
    (trans (cong (λ τ → renameᵃ (innerʳ fs τ) a) (underʳ-∘ vs ρ σ))
      (trans (cong (λ τ → renameᵃ τ a) (innerʳ-∘ fs (underʳ vs ρ) (underʳ vs σ)))
             (renameᵃ-∘ (innerʳ fs (underʳ vs ρ)) (innerʳ fs (underʳ vs σ)) a)))
renameᵃ-∘ ρ σ (bind {vs} es a) =
  cong₂ bind (renames-∘ ρ σ es)
        (trans (cong (λ τ → renameᵃ τ a) (underʳ-∘ vs ρ σ))
               (renameᵃ-∘ (underʳ vs ρ) (underʳ vs σ) a))
renameᵃ-∘ ρ σ (along f a) = cong (λ g → along g a) (renameArr-∘ ρ σ f)

------------------------------------------------------------------------
-- Variations
------------------------------------------------------------------------

exprVars-rename  : (ρ : Ren Γ Δ) (e : Expr Δ τ) → exprVars (rename ρ e) ≡ exprVars e
exprsVars-rename : (ρ : Ren Γ Δ) (es : Exprs Δ fs)
                 → exprsVars (renames ρ es) ≡ exprsVars es
exprVars-rename ρ (col x)        = refl
exprVars-rename ρ (lit d)        = refl
exprVars-rename ρ (litB b)       = refl
exprVars-rename ρ (add a b)      =
  cong₂ unionℕ (exprVars-rename ρ a) (exprVars-rename ρ b)
exprVars-rename ρ (mul a b)      =
  cong₂ unionℕ (exprVars-rename ρ a) (exprVars-rename ρ b)
exprVars-rename ρ (ge a b)       =
  cong₂ unionℕ (exprVars-rename ρ a) (exprVars-rename ρ b)
exprVars-rename ρ (eqN a b)      =
  cong₂ unionℕ (exprVars-rename ρ a) (exprVars-rename ρ b)
exprVars-rename ρ (andB a b)     =
  cong₂ unionℕ (exprVars-rename ρ a) (exprVars-rename ρ b)
exprVars-rename ρ (orB a b)      =
  cong₂ unionℕ (exprVars-rename ρ a) (exprVars-rename ρ b)
exprVars-rename ρ (notB a)       = exprVars-rename ρ a
exprVars-rename ρ (ite c t f)    =
  cong₂ unionℕ (exprVars-rename ρ c)
        (cong₂ unionℕ (exprVars-rename ρ t) (exprVars-rename ρ f))
exprVars-rename ρ (varied v a b) =
  cong (unionℕ (v ∷ []))
       (cong₂ unionℕ (exprVars-rename ρ a) (exprVars-rename ρ b))
exprVars-rename ρ (fold {fs} c items start step result) =
  cong (λ i → unionℕ i (unionℕ (exprsVars start)
                         (unionℕ (exprsVars step) (exprVars result))))
       (exprsVars-rename (innerʳ fs ρ) items)
exprsVars-rename ρ done         = refl
exprsVars-rename ρ (n ≔ e ⨾ es) =
  cong₂ unionℕ (exprVars-rename ρ e) (exprsVars-rename ρ es)

variations-rename : (ρ : Ren Γ Δ) (a : Analysis Δ)
                  → variations (renameᵃ ρ a) ≡ variations a
variations-rename ρ empty          = refl
variations-rename ρ (a ∥ b)        =
  cong₂ unionℕ (variations-rename ρ a) (variations-rename ρ b)
variations-rename ρ (channel s a)  = variations-rename ρ a
variations-rename ρ (guard c a)    =
  cong₂ unionℕ (exprVars-rename ρ c) (variations-rename ρ a)
variations-rename ρ (tally n c)    = exprVars-rename ρ c
variations-rename ρ (withSF k w a) =
  cong₂ unionℕ (exprVars-rename ρ w) (variations-rename ρ a)
variations-rename ρ (hist1D n x e) = exprVars-rename ρ e
variations-rename ρ (each {fs} {vs} c es a) =
  cong₂ unionℕ (exprsVars-rename ρ es)
        (variations-rename (innerʳ fs (underʳ vs ρ)) a)
variations-rename ρ (bind {vs} es a) =
  cong₂ unionℕ (exprsVars-rename ρ es) (variations-rename (underʳ vs ρ) a)
variations-rename ρ (along f a) =
  cong (λ vs → unionℕ vs (variations a))
       (trans (cong exprsVars (valuesOf-rename ρ f)) (exprsVars-rename ρ (valuesOf f)))

------------------------------------------------------------------------
-- A renaming by name
------------------------------------------------------------------------

private
  -- The name in `Γ` of the column of `Δ` called `n`: the pair for it, if any.
  target : List (String × String) → String → String
  target []             n = n
  target ((a , b) ∷ ps) n = if does (n StrP.≟ a) then b else target ps n

  has : String → List String → Bool
  has n = any (λ m → does (n StrP.≟ m))

  -- Every pair names a column of `Δ`, and no column twice. A misspelt name
  -- would otherwise leave its column to be found under its own name.
  usable : List (String × String) → Schema → Bool
  usable []             Δ = true
  usable ((a , _) ∷ ps) Δ =
    has a (mapˡ colName Δ) ∧ not (has a (mapˡ proj₁ ps)) ∧ usable ps Δ

  match : List (String × String) → ∀ Γ Δ → Maybe (Ren Γ Δ)
  match ps Γ []               = just []
  match ps Γ (column n c ∷ Δ) with findRef (target ps n) c Γ | match ps Γ Δ
  ... | just x  | just ρ  = just (x ∷ ρ)
  ... | just _  | nothing = nothing
  ... | nothing | _       = nothing

-- `renaming? ps Γ Δ` takes each column of `Δ` to the column of `Γ` with the
-- same name and type, or, if `(name in Δ , name in Γ)` is in `ps`, with the name
-- given there.
renaming? : List (String × String) → ∀ Γ Δ → Maybe (Ren Γ Δ)
renaming? ps Γ Δ = if usable ps Δ then match ps Γ Δ else nothing

-- A missing column or a type mismatch is a type error, as for `#_`. Both
-- schemas must be known from the context.
byNameWith : (ps : List (String × String)) {_ : T (is-just (renaming? ps Γ Δ))}
           → Ren Γ Δ
byNameWith {Γ} {Δ} ps {p} = fromIsJust (renaming? ps Γ Δ) p

-- Projection: every column under its own name.
byName : {p : T (is-just (renaming? [] Γ Δ))} → Ren Γ Δ
byName {p = p} = byNameWith [] {p}

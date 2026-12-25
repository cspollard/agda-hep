{-# OPTIONS --without-K --safe #-}

-- Renamings (`docs/Language.md`) acting on analyses, by replacing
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
import Data.Nat.Properties as ℕP
open import Data.List.Base using (List; []; _∷_) renaming (_++_ to _++ˡ_; map to mapˡ)
open import Data.Maybe.Base using (Maybe; just; nothing; is-just)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.String.Base using (String)
import Data.String.Properties as StrP
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary.Decidable.Core using (does; yes; no)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Generators
open import HEP.DSL.Renaming public
open import HEP.DSL.Point using (unionˢ; atShift)
open import HEP.DSL.Variations using (variations; defaultPoints)
open import HEP.DSL.Uses public using (exprVars-rename; exprsVars-rename)

open FreeAnalyses using (leaf; act)

private variable
  Γ Δ Θ : Schema
  τ     : BTy
  c     : CTy
  fs    : Fields

------------------------------------------------------------------------
-- The action
------------------------------------------------------------------------

renameᵃ : Ren Γ Δ → Analysis Δ → Analysis Γ
renameᵃ ρ empty     = empty
renameᵃ ρ (a ∥ b)   = renameᵃ ρ a ∥ renameᵃ ρ b
renameᵃ ρ (leaf l)  = leaf (renameˡ ρ l)
renameᵃ ρ (act g a) = act (genʳ (renameᵍ ρ g)) (renameᵃ (underᵍ (renameᵍ ρ g)) a)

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

renameᵃ-id : (a : Analysis Γ) → renameᵃ idʳ a ≡ a
renameᵃ-id empty     = refl
renameᵃ-id (a ∥ b)   = cong₂ _∥_ (renameᵃ-id a) (renameᵃ-id b)
renameᵃ-id (leaf l)  = cong leaf (renameˡ-id l)
renameᵃ-id (act g a) =
  trans (cong (λ x → act (genʳ x) (renameᵃ (underᵍ x) a)) (renameᵍ-id g))
        (cong (act g) (renameᵃ-id a))

renameᵃ-∘ : (ρ : Ren Γ Δ) (σ : Ren Δ Θ) (a : Analysis Θ)
          → renameᵃ (ρ ∘ʳ σ) a ≡ renameᵃ ρ (renameᵃ σ a)
renameᵃ-∘ ρ σ empty     = refl
renameᵃ-∘ ρ σ (a ∥ b)   = cong₂ _∥_ (renameᵃ-∘ ρ σ a) (renameᵃ-∘ ρ σ b)
renameᵃ-∘ ρ σ (leaf l)  = cong leaf (renameˡ-∘ ρ σ l)
renameᵃ-∘ ρ σ (act g a) =
  trans (cong (λ x → act (genʳ x) (renameᵃ (underᵍ x) a)) (renameᵍ-∘ ρ σ g))
        (cong (act (genʳ (renameᵍ ρ (genʳ (renameᵍ σ g)))))
              (renameᵃ-∘ (underᵍ (renameᵍ ρ (genʳ (renameᵍ σ g))))
                         (underᵍ (renameᵍ σ g)) a))

------------------------------------------------------------------------
-- Variations
------------------------------------------------------------------------

variations-rename : (ρ : Ren Γ Δ) (a : Analysis Δ)
                  → variations (renameᵃ ρ a) ≡ variations a
variations-rename ρ empty     = refl
variations-rename ρ (a ∥ b)   =
  cong₂ unionˢ (variations-rename ρ a) (variations-rename ρ b)
variations-rename ρ (leaf l)  = cong (λ vs → unionˢ vs []) (renameˡ-vars ρ l)
variations-rename ρ (act g a) =
  cong₂ unionˢ (renameᵍ-vars ρ g) (variations-rename (underᵍ (renameᵍ ρ g)) a)

defaultPoints-rename : (ρ : Ren Γ Δ) (a : Analysis Δ)
                     → defaultPoints (renameᵃ ρ a) ≡ defaultPoints a
defaultPoints-rename ρ a = cong (mapˡ atShift) (variations-rename ρ a)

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

  -- The column called `name`, if it can stand for one of type `c`.
  findSource : String → (c : CTy) (Γ : Schema) → Maybe (Source Γ c)
  findSource name (val τ)     Γ = findRef name (val τ) Γ
  findSource name (objs n fs) Γ with findColl name Γ
  ... | nothing = nothing
  ... | just (someColl {m} {gs} x) with gs ≟ᶠˢ fs | m ℕP.≤? n
  ...   | yes refl | yes p = just (within x p)
  ...   | _        | _     = nothing

  match : List (String × String) → ∀ Γ Δ → Maybe (Ren Γ Δ)
  match ps Γ []               = just []
  match ps Γ (column n c ∷ Δ) with findSource (target ps n) c Γ | match ps Γ Δ
  ... | just x  | just ρ  = just (x ∷ ρ)
  ... | just _  | nothing = nothing
  ... | nothing | _       = nothing

-- `renaming? ps Γ Δ` takes each column of `Δ` to the column of `Γ` with the
-- same name and type (for a collection, a maximum that is not larger), or, if `(name in Δ , name in Γ)` is in `ps`, with the name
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

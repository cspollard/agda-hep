{-# OPTIONS --without-K --safe #-}

-- The generating steps and the leaves of analyses, over the schemas and
-- expressions of the DSL. Analyses are the free presheaf of commutative monoids
-- on these leaves, over the free category on these steps
-- (`HEP.Category.FreePresheaf`; `HEP.DSL.Analysis`).
--
-- `bindᵍ es`, and `eachᵍ` with values, are generators of their own although an
-- arrow could say the same: an arrow gives every column of its schema, so the
-- kernels would copy each scalar column and print differently. The meaning of
-- all the generators is one function (`gen`, `HEP.Semantics.Generators`).
--
-- What the syntax has to know of one generator or leaf is here, one function for
-- each fact. Everything else about analyses is uniform in them, with a clause for
-- `empty`, `∥`, a leaf and a generator's action. That the variations listed are
-- all that are used is proved here (`usesᵍ-unlisted`, `selectsˡ-unlisted`,
-- `observesˡ-unlisted`), the listing being syntax too. What is proved of these
-- facts against the meaning is in `HEP.Semantics.Constructs`, and their lowering
-- to the core in `HEP.Core.Elaborate`. `docs/Categories.md`, "Adding a generator
-- or a leaf", lists what a new one needs.
module HEP.DSL.Generators where

open import Data.Bool.Base using (Bool; false; true; if_then_else_)
open import Data.List.Base using (List; []; _∷_; [_]; foldl) renaming (_++_ to _++ˡ_)
open import Data.List.Membership.Propositional using (_∉_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Show using (show)
open import Data.Quiver using (Quiver)
open import Data.String.Base using (String; _++_)
import Data.String.Properties as StrP
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; isEquivalence)
open import Relation.Nullary.Decidable.Core using (does)

open import HEP.DSL.Types
open import HEP.DSL.Expr
  using (Expr; Exprs; done; _≔_⨾_; lit; mul; showExpr; showExprAlg; foldExprs)
open import HEP.DSL.Arrow
open import HEP.DSL.Param using (Param)
open import HEP.DSL.Renaming
open import HEP.DSL.Uses

private variable
  Δ₀ Γ₀ Θ : Schema

-- One step from `Γ`.
data Gen (Γ : Schema) : Schema → Set where
  -- Into a named channel.
  withinᵍ : String → Gen Γ Γ
  -- A silent cut.
  keepᵍ   : Expr Γ bool → Gen Γ Γ
  -- A scale factor, in a named slot.
  weighᵍ  : String → Expr Γ num → Gen Γ Γ
  -- A pure map between schemas.
  arrᵍ    : ∀ {Δ} → Γ ⇒ Δ → Gen Γ Δ
  -- Once per object of a collection, with values computed once per event.
  eachᵍ   : ∀ {fs vs} → Ref Γ (objs fs) → Exprs Γ vs → Gen Γ (inner fs (vars vs ++ˡ Γ))
  -- New scalar columns, in front of the schema.
  bindᵍ   : ∀ {vs} → Exprs Γ vs → Gen Γ (vars vs ++ˡ Γ)

-- What can be recorded.
data Leaf (Γ : Schema) : Set where
  -- A 1D histogram fill: name, axis, observable.
  histᵍ  : String → Axis → Expr Γ num → Leaf Γ
  -- A cutflow row: its name, and the condition counted.
  tallyᵍ : String → Expr Γ bool → Leaf Γ

Gens : Quiver 0ℓ 0ℓ 0ℓ
Gens = record { Obj = Schema ; _⇒_ = Gen ; _≈_ = _≡_ ; equiv = isEquivalence }

------------------------------------------------------------------------
-- A generator: what it reads and records of itself
------------------------------------------------------------------------

private variable
  Γ Δ : Schema

-- The channels it goes into.
pathᵍ : Gen Γ Δ → List String
pathᵍ (withinᵍ s)  = [ s ]
pathᵍ (keepᵍ _)    = []
pathᵍ (weighᵍ _ _) = []
pathᵍ (arrᵍ _)     = []
pathᵍ (eachᵍ _ _)  = []
pathᵍ (bindᵍ _)    = []

-- The channel path after it, from the path before.
belowᵍ : String → Gen Γ Δ → String
belowᵍ p g = foldl joinPath p (pathᵍ g)

-- Can the rows it gives, or their weights, differ from nominal under `v`?
usesᵍ : Param → Gen Γ Δ → Bool
usesᵍ v (withinᵍ _)  = false
usesᵍ v (keepᵍ c)    = uses v c
usesᵍ v (weighᵍ _ w) = uses v w
usesᵍ v (arrᵍ f)     = usesAll v (valuesOf f)
usesᵍ v (eachᵍ _ es) = usesAll v es
usesᵍ v (bindᵍ es)   = usesAll v es

-- The variations its expressions name.
varsᵍ : Gen Γ Δ → List Param
varsᵍ (withinᵍ _)  = []
varsᵍ (keepᵍ c)    = exprVars c
varsᵍ (weighᵍ _ w) = exprVars w
varsᵍ (arrᵍ f)     = exprsVars (valuesOf f)
varsᵍ (eachᵍ _ es) = exprsVars es
varsᵍ (bindᵍ es)   = exprsVars es

-- A variation it does not name, it does not use.
usesᵍ-unlisted : ∀ v (g : Gen Γ Δ) → v ∉ varsᵍ g → usesᵍ v g ≡ false
usesᵍ-unlisted v (withinᵍ _)  _ = refl
usesᵍ-unlisted v (keepᵍ c)      = uses-unlisted v c
usesᵍ-unlisted v (weighᵍ _ w)   = uses-unlisted v w
usesᵍ-unlisted v (arrᵍ f)       = usesAll-unlisted v (valuesOf f)
usesᵍ-unlisted v (eachᵍ _ es)   = usesAll-unlisted v es
usesᵍ-unlisted v (bindᵍ es)     = usesAll-unlisted v es

-- The scale-factor slots its weight takes.
slotsᵍ : Gen Γ Δ → List String
slotsᵍ (withinᵍ _)  = []
slotsᵍ (keepᵍ _)    = []
slotsᵍ (weighᵍ k _) = [ k ]
slotsᵍ (arrᵍ _)     = []
slotsᵍ (eachᵍ _ _)  = []
slotsᵍ (bindᵍ _)    = []

-- With the weight of slot `k` multiplied by `c`.
rescaleᵍ : String → Decimal → Gen Γ Δ → Gen Γ Δ
rescaleᵍ k c (withinᵍ s)  = withinᵍ s
rescaleᵍ k c (keepᵍ e)    = keepᵍ e
rescaleᵍ k c (weighᵍ j w) = weighᵍ j (if does (j StrP.≟ k) then mul w (lit c) else w)
rescaleᵍ k c (arrᵍ f)     = arrᵍ f
rescaleᵍ k c (eachᵍ r es) = eachᵍ r es
rescaleᵍ k c (bindᵍ es)   = bindᵍ es

-- How many rows it gives. Say `repeats` if in doubt: `HEP.Backend.FillsOnce`
-- then keeps a total for each event.
data Kind (Γ : Schema) : Schema → Set where
  -- At most the row itself, and only if these cuts hold.
  filters : List (Expr Γ bool) → Kind Γ Γ
  -- At most one row, of any kind.
  maps    : ∀ {Δ} → Kind Γ Δ
  -- Any number of rows.
  repeats : ∀ {Δ} → Kind Γ Δ

kindᵍ : Gen Γ Δ → Kind Γ Δ
kindᵍ (withinᵍ _)  = filters []
kindᵍ (keepᵍ c)    = filters [ c ]
kindᵍ (weighᵍ _ _) = filters []
kindᵍ (arrᵍ _)     = maps
kindᵍ (eachᵍ _ _)  = repeats
kindᵍ (bindᵍ _)    = maps

-- The generators of plain steps (`HEP.DSL.Step`): cuts, weights and arrows.
data Plainly : Gen Γ Δ → Set where
  isKeep  : (c : Expr Γ bool) → Plainly (keepᵍ c)
  isWeigh : (k : String) (w : Expr Γ num) → Plainly (weighᵍ k w)
  isArr   : (f : Γ ⇒ Δ) → Plainly (arrᵍ f)

plain? : (g : Gen Γ Δ) → Maybe (Plainly g)
plain? (withinᵍ _)  = nothing
plain? (keepᵍ c)    = just (isKeep c)
plain? (weighᵍ k w) = just (isWeigh k w)
plain? (arrᵍ f)     = just (isArr f)
plain? (eachᵍ _ _)  = nothing
plain? (bindᵍ _)    = nothing

-- The line it prints, above what comes after.
headerᵍ : Gen Γ Δ → String
headerᵍ (withinᵍ s)  = "channel " ++ s
headerᵍ (keepᵍ c)    = "where " ++ showExpr c
headerᵍ (weighᵍ k w) = "sf " ++ k ++ " " ++ showExpr w
headerᵍ (arrᵍ f)     = "along " ++ showArr f
headerᵍ (eachᵍ c es) = "each " ++ refName c ++ bound es
  where
    bound : ∀ {Γ vs} → Exprs Γ vs → String
    bound done = ""
    bound es@(_ ≔ _ ⨾ _) = " with " ++ foldExprs showExprAlg es
headerᵍ (bindᵍ es)   = "let " ++ foldExprs showExprAlg es

------------------------------------------------------------------------
-- A generator: renaming
------------------------------------------------------------------------

-- A renamed generator, and the renaming of what comes after it.
record Renamedᵍ (Γ Δ : Schema) : Set where
  constructor renamed
  field
    {middle} : Schema
    genʳ     : Gen Γ middle
    underᵍ   : Ren middle Δ

open Renamedᵍ public

renameᵍ : Ren Γ Δ → Gen Δ Θ → Renamedᵍ Γ Θ
renameᵍ ρ (withinᵍ s)  = renamed (withinᵍ s) ρ
renameᵍ ρ (keepᵍ c)    = renamed (keepᵍ (rename ρ c)) ρ
renameᵍ ρ (weighᵍ k w) = renamed (weighᵍ k (rename ρ w)) ρ
-- Only the arrow changes: what comes after it reads the same columns.
renameᵍ ρ (arrᵍ f)     = renamed (arrᵍ (renameArr ρ f)) idʳ
renameᵍ ρ (eachᵍ {fs} {vs} c es) =
  renamed (eachᵍ (ren ρ c) (renames ρ es)) (innerʳ fs (underʳ vs ρ))
renameᵍ ρ (bindᵍ {vs} es) = renamed (bindᵍ (renames ρ es)) (underʳ vs ρ)

private
  cong₃ : ∀ {A B C D : Set} (f : A → B → C → D) {a a′ b b′ c c′}
        → a ≡ a′ → b ≡ b′ → c ≡ c′ → f a b c ≡ f a′ b′ c′
  cong₃ f refl refl refl = refl

renameᵍ-id : (g : Gen Γ Δ) → renameᵍ idʳ g ≡ renamed g idʳ
renameᵍ-id (withinᵍ s)  = refl
renameᵍ-id (keepᵍ c)    = cong (λ c → renamed (keepᵍ c) idʳ) (rename-id c)
renameᵍ-id (weighᵍ k w) = cong (λ w → renamed (weighᵍ k w) idʳ) (rename-id w)
renameᵍ-id (arrᵍ f)     = cong (λ f → renamed (arrᵍ f) idʳ) (renameArr-id f)
renameᵍ-id (eachᵍ {fs} {vs} c es) =
  cong₃ (λ c es σ → renamed (eachᵍ c es) σ) (ren-id c) (renames-id es)
        (trans (cong (innerʳ fs) (underʳ-id vs)) (innerʳ-id fs))
renameᵍ-id (bindᵍ {vs} es) =
  cong₂ (λ es σ → renamed (bindᵍ es) σ) (renames-id es) (underʳ-id vs)

private
  idʳ-∘ : idʳ {Γ} ≡ idʳ ∘ʳ idʳ
  idʳ-∘ = ren-ext _ _ λ x →
    sym (trans (ren-∘ idʳ idʳ x) (cong (ren idʳ) (ren-id x)))

renameᵍ-∘ : (ρ : Ren Γ₀ Γ) (σ : Ren Γ Δ) (g : Gen Δ Θ)
          → let inner-σ = renameᵍ σ g
                outer   = renameᵍ ρ (genʳ inner-σ)
            in renameᵍ (ρ ∘ʳ σ) g ≡ renamed (genʳ outer) (underᵍ outer ∘ʳ underᵍ inner-σ)
renameᵍ-∘ ρ σ (withinᵍ s)  = refl
renameᵍ-∘ ρ σ (keepᵍ c)    = cong (λ c → renamed (keepᵍ c) (ρ ∘ʳ σ)) (rename-∘ ρ σ c)
renameᵍ-∘ ρ σ (weighᵍ k w) = cong (λ w → renamed (weighᵍ k w) (ρ ∘ʳ σ)) (rename-∘ ρ σ w)
renameᵍ-∘ ρ σ (arrᵍ f)     =
  cong₂ (λ f τ → renamed (arrᵍ f) τ) (renameArr-∘ ρ σ f) idʳ-∘
renameᵍ-∘ ρ σ (eachᵍ {fs} {vs} c es) =
  cong₃ (λ c es τ → renamed (eachᵍ c es) τ) (ren-∘ ρ σ c) (renames-∘ ρ σ es)
        (trans (cong (innerʳ fs) (underʳ-∘ vs ρ σ))
               (innerʳ-∘ fs (underʳ vs ρ) (underʳ vs σ)))
renameᵍ-∘ ρ σ (bindᵍ {vs} es) =
  cong₂ (λ es τ → renamed (bindᵍ es) τ) (renames-∘ ρ σ es) (underʳ-∘ vs ρ σ)

renameᵍ-path : (ρ : Ren Γ Δ) (g : Gen Δ Θ) → pathᵍ (genʳ (renameᵍ ρ g)) ≡ pathᵍ g
renameᵍ-path ρ (withinᵍ _)  = refl
renameᵍ-path ρ (keepᵍ _)    = refl
renameᵍ-path ρ (weighᵍ _ _) = refl
renameᵍ-path ρ (arrᵍ _)     = refl
renameᵍ-path ρ (eachᵍ _ _)  = refl
renameᵍ-path ρ (bindᵍ _)    = refl

renameᵍ-vars : (ρ : Ren Γ Δ) (g : Gen Δ Θ) → varsᵍ (genʳ (renameᵍ ρ g)) ≡ varsᵍ g
renameᵍ-vars ρ (withinᵍ _)  = refl
renameᵍ-vars ρ (keepᵍ c)    = exprVars-rename ρ c
renameᵍ-vars ρ (weighᵍ _ w) = exprVars-rename ρ w
renameᵍ-vars ρ (arrᵍ f)     =
  trans (cong exprsVars (valuesOf-rename ρ f)) (exprsVars-rename ρ (valuesOf f))
renameᵍ-vars ρ (eachᵍ _ es) = exprsVars-rename ρ es
renameᵍ-vars ρ (bindᵍ es)   = exprsVars-rename ρ es

------------------------------------------------------------------------
-- A leaf
------------------------------------------------------------------------

-- The histogram it fills, by name, if it fills one. A leaf fills at most one;
-- to fill several, add leaves with `∥`.
histNameˡ : Leaf Γ → Maybe String
histNameˡ (histᵍ n _ _) = just n
histNameˡ (tallyᵍ _ _)  = nothing

-- The cutflow rows it declares, by name.
rowNamesˡ : Leaf Γ → List String
rowNamesˡ (histᵍ _ _ _) = []
rowNamesˡ (tallyᵍ n _)  = [ n ]

-- Can what it counts, or how often, differ from nominal under `v`?
selectsˡ : Param → Leaf Γ → Bool
selectsˡ v (histᵍ _ _ _) = false
selectsˡ v (tallyᵍ _ c)  = uses v c

-- Can a value it observes?
observesˡ : Param → Leaf Γ → Bool
observesˡ v (histᵍ _ _ e) = uses v e
observesˡ v (tallyᵍ _ _)  = false

varsˡ : Leaf Γ → List Param
varsˡ (histᵍ _ _ e) = exprVars e
varsˡ (tallyᵍ _ c)  = exprVars c

selectsˡ-unlisted : ∀ v (l : Leaf Γ) → v ∉ varsˡ l → selectsˡ v l ≡ false
selectsˡ-unlisted v (histᵍ _ _ _) _ = refl
selectsˡ-unlisted v (tallyᵍ _ c)    = uses-unlisted v c

observesˡ-unlisted : ∀ v (l : Leaf Γ) → v ∉ varsˡ l → observesˡ v l ≡ false
observesˡ-unlisted v (histᵍ _ _ e)  = uses-unlisted v e
observesˡ-unlisted v (tallyᵍ _ _) _ = refl

-- Its line, at an indentation.
showˡ : String → Leaf Γ → String
showˡ i (histᵍ s x e) =
  i ++ "hist " ++ s ++ " [" ++ show (nBins x) ++ ", "
    ++ showDec (axLo x) ++ ", " ++ showDec (axHi x) ++ "] "
    ++ showExpr e ++ "\n"
showˡ i (tallyᵍ n c) = i ++ "count " ++ showExpr c ++ named (showExpr c) ++ "\n"
  where
    -- The row's name, if it is not the printed cut.
    named : String → String
    named c = if does (n StrP.≟ c) then "" else " as " ++ n

renameˡ : Ren Γ Δ → Leaf Δ → Leaf Γ
renameˡ ρ (histᵍ n x e) = histᵍ n x (rename ρ e)
renameˡ ρ (tallyᵍ n c)  = tallyᵍ n (rename ρ c)

renameˡ-id : (l : Leaf Γ) → renameˡ idʳ l ≡ l
renameˡ-id (histᵍ n x e) = cong (histᵍ n x) (rename-id e)
renameˡ-id (tallyᵍ n c)  = cong (tallyᵍ n) (rename-id c)

renameˡ-∘ : (ρ : Ren Γ₀ Γ) (σ : Ren Γ Δ) (l : Leaf Δ)
          → renameˡ (ρ ∘ʳ σ) l ≡ renameˡ ρ (renameˡ σ l)
renameˡ-∘ ρ σ (histᵍ n x e) = cong (histᵍ n x) (rename-∘ ρ σ e)
renameˡ-∘ ρ σ (tallyᵍ n c)  = cong (tallyᵍ n) (rename-∘ ρ σ c)

renameˡ-rows : (ρ : Ren Γ Δ) (l : Leaf Δ) → rowNamesˡ (renameˡ ρ l) ≡ rowNamesˡ l
renameˡ-rows ρ (histᵍ _ _ _) = refl
renameˡ-rows ρ (tallyᵍ _ _)  = refl

renameˡ-vars : (ρ : Ren Γ Δ) (l : Leaf Δ) → varsˡ (renameˡ ρ l) ≡ varsˡ l
renameˡ-vars ρ (histᵍ _ _ e) = exprVars-rename ρ e
renameˡ-vars ρ (tallyᵍ _ c)  = exprVars-rename ρ c

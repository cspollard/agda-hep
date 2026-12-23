{-# OPTIONS --without-K --safe #-}

-- Can one event fill a bin twice? If not, the sum of squares over fills is the
-- `Σy²` over events that a bin means (`HEP.Semantics.PerEvent`, which proves
-- this check sound). Then kernels square each fill, and need not keep the
-- event's total.
--
-- The check is conservative. A histogram passes if no `each` fills it, and any
-- two of the `hist1D` leaves that fill it are under syntactically complementary
-- cuts, `c` and `notB c`, as the arms of a `branch` are. It never looks at
-- values, so it also refuses cuts that exclude each other in some other way.
module HEP.Backend.FillsOnce where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; not; if_then_else_)
open import Data.List.Base
  using (List; []; _∷_; _++_; map; filterᵇ; deduplicateᵇ; null)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties
  using (++-commutativeMonoid)
open import Data.Maybe.Base using (Maybe; just; nothing; is-just)
open import Data.Product.Base using (Σ; _,_)
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Dependence using (sameHist; fills; pathsˡ)
open import HEP.DSL.Generators using (Kind; filters; maps; repeats; kindᵍ; belowᵍ)
open import HEP.DSL.Equality using (_≟ᴱ_)
import HEP.DSL.PathFold

open FreeAnalyses using (_≈ᵗ_; leaf; act)

private
  variable
    Γ : Schema

-- Is `d` a negation, and of what?
negation : (d : Expr Γ bool) → Maybe (Σ (Expr Γ bool) (λ c → d ≡ notB c))
negation (notB c) = just (c , refl)
negation _        = nothing

-- `d` is written `notB c`.
isNot : Expr Γ bool → Expr Γ bool → Bool
isNot c d with negation d
... | just (c′ , _) = is-just (c ≟ᴱ c′)
... | nothing       = false

complementary : Expr Γ bool → Expr Γ bool → Bool
complementary c d = isNot c d ∨ isNot d c

-- Some cut of `ds` is the complement of `c`.
against : Expr Γ bool → List (Expr Γ bool) → Bool
against c []       = false
against c (d ∷ ds) = complementary c d ∨ against c ds

-- No event passes all the cuts of both lists.
exclusive : List (Expr Γ bool) → List (Expr Γ bool) → Bool
exclusive []       ds = false
exclusive (c ∷ cs) ds = against c ds ∨ exclusive cs ds

exclusiveAll : List (Expr Γ bool) → List (List (Expr Γ bool)) → Bool
exclusiveAll cs []         = true
exclusiveAll cs (ds ∷ dss) = exclusive cs ds ∧ exclusiveAll cs dss

pairwise : List (List (Expr Γ bool)) → Bool
pairwise []         = true
pairwise (cs ∷ css) = exclusiveAll cs css ∧ pairwise css

-- What the cuts above the leaves look like from above a generator. A cut of a
-- generator that keeps the row holds there too. Those under one that changes the
-- row are in another schema, so they do not leave it: what is under it counts as
-- one leaf with no cuts, and `loops` asks that its own leaves exclude each other.
-- Nothing is said of a generator that repeats rows: `loops` refuses a fill there.
leavesᵏ : ∀ {Γ Δ} → Kind Γ Δ → List (List (Expr Δ bool)) → List (List (Expr Γ bool))
leavesᵏ (filters cs) ls = map (cs ++_) ls
leavesᵏ maps         ls = if null ls then [] else [] ∷ []
leavesᵏ repeats      ls = []

loopsᵏ : ∀ {Γ Δ} → Kind Γ Δ → (loops fills : Bool) → List (List (Expr Δ bool)) → Bool
loopsᵏ (filters _) l f ls = l
loopsᵏ maps        l f ls = l ∨ not (pairwise ls)
loopsᵏ repeats     l f ls = f

-- For each leaf outside a repeating generator that fills `h`, the cuts above
-- it, with `a` placed at channel path `p`.
leaves : String → String → Analysis Γ → List (List (Expr Γ bool))
leaves h p empty     = []
leaves h p (a ∥ b)   = leaves h p a ++ leaves h p b
leaves h p (leaf l)  = map (λ _ → []) (filterᵇ (λ q → sameHist q h) (pathsˡ p l))
leaves h p (act g a) = leavesᵏ (kindᵍ g) (leaves h (belowᵍ p g) a)

-- Does something fill `h` any number of times, as under an `each`?
loops : String → String → Analysis Γ → Bool
loops h p empty     = false
loops h p (a ∥ b)   = loops h p a ∨ loops h p b
loops h p (leaf l)  = false
loops h p (act g a) =
  loopsᵏ (kindᵍ g) (loops h (belowᵍ p g) a) (fills h (belowᵍ p g) a)
         (leaves h (belowᵍ p g) a)

-- The histogram `h` is filled at most once by each event.
fillsOnceAt : String → Analysis Γ → Bool
fillsOnceAt h a = not (loops h "" a) ∧ pairwise (leaves h "" a)

private
  module Paths = HEP.DSL.PathFold (++-commutativeMonoid {A = String}) pathsˡ

-- The histogram paths of `a`, one for each leaf.
paths : String → Analysis Γ → List String
paths p a = Paths.fold a p

paths-≈ᵗ : {a b : Analysis Γ} → a ≈ᵗ b → ∀ p → paths p a ↭ paths p b
paths-≈ᵗ = Paths.fold-≈ᵗ

-- The histograms some event may fill twice.
refilled : Analysis Γ → List String
refilled a =
  deduplicateᵇ sameHist (filterᵇ (λ h → not (fillsOnceAt h a)) (paths "" a))

-- No histogram is.
fillsOnce : Analysis Γ → Bool
fillsOnce a = null (refilled a)

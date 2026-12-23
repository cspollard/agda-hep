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
open import Data.Maybe.Base using (Maybe; just; nothing; is-just)
open import Data.Product.Base using (Σ; _,_)
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Dependence using (sameHist; fills)
open import HEP.DSL.Equality using (_≟ᴱ_)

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

-- For each `hist1D` leaf outside `each` that fills `h`, the cuts above it, with
-- `a` placed at channel path `p`.
leaves : String → String → Analysis Γ → List (List (Expr Γ bool))
leaves h p empty          = []
leaves h p (a ∥ b)        = leaves h p a ++ leaves h p b
leaves h p (channel s a)  = leaves h (joinPath p s) a
leaves h p (guard c a)    = map (c ∷_) (leaves h p a)
leaves h p (tally n c)    = []
leaves h p (withSF k w a) = leaves h p a
leaves h p (hist1D n x e) with sameHist (joinPath p n) h
... | true  = [] ∷ []
... | false = []
leaves h p (each c es a)  = []
-- The cuts under a `bind` are in another schema, so they do not leave it: a
-- body that fills counts as one leaf with no cuts, and `loops` asks that its
-- own leaves exclude each other.
leaves h p (bind es a)    = if null (leaves h p a) then [] else [] ∷ []
-- The same under an arrow.
leaves h p (along f a)    = if null (leaves h p a) then [] else [] ∷ []

-- Does an `each` fill `h`? Its body may run any number of times.
loops : String → String → Analysis Γ → Bool
loops h p empty          = false
loops h p (a ∥ b)        = loops h p a ∨ loops h p b
loops h p (channel s a)  = loops h (joinPath p s) a
loops h p (guard c a)    = loops h p a
loops h p (tally n c)    = false
loops h p (withSF k w a) = loops h p a
loops h p (hist1D n x e) = false
loops h p (each c es a)  = fills h p a
loops h p (bind es a)    = loops h p a ∨ not (pairwise (leaves h p a))
loops h p (along f a)    = loops h p a ∨ not (pairwise (leaves h p a))

-- The histogram `h` is filled at most once by each event.
fillsOnceAt : String → Analysis Γ → Bool
fillsOnceAt h a = not (loops h "" a) ∧ pairwise (leaves h "" a)

-- The histogram paths of `a`, one for each leaf.
paths : String → Analysis Γ → List String
paths p empty          = []
paths p (a ∥ b)        = paths p a ++ paths p b
paths p (channel s a)  = paths (joinPath p s) a
paths p (guard c a)    = paths p a
paths p (tally n c)    = []
paths p (withSF k w a) = paths p a
paths p (hist1D n x e) = joinPath p n ∷ []
paths p (each c es a)  = paths p a
paths p (bind es a)    = paths p a
paths p (along f a)    = paths p a

-- The histograms some event may fill twice.
refilled : Analysis Γ → List String
refilled a =
  deduplicateᵇ sameHist (filterᵇ (λ h → not (fillsOnceAt h a)) (paths "" a))

-- No histogram is.
fillsOnce : Analysis Γ → Bool
fillsOnce a = null (refilled a)

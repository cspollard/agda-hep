{-# OPTIONS --without-K --safe #-}

-- Analyses of events of a column `Schema`. An analysis is an observation of an
-- event. It is a term of the free presheaf of commutative monoids
-- (`HEP.Category.FreePresheaf`) on the leaves and over the steps of
-- `HEP.DSL.Generators`: a leaf, `empty`, a sum `∥`, or a step's action on an
-- analysis. The names below are notation for these terms: pattern synonyms, so
-- they build and match them. Those for `empty`, `∥` and the generators also
-- build steps, which may pass rows on (`HEP.DSL.Step`).
--
--   * No host closures: every expression and branch is data.
--   * `∥` runs both analyses on the same events.
--   * Scale factors have slots, and variations are named in expressions, so
--     backends can collect both without running an event.
--   * A backend is a fold over this syntax (`HEP.DSL.Algebra`).
module HEP.DSL.Analysis where

open import Data.Bool.Base using (T)
open import Data.List.Base using ([]) renaming (_++_ to _++ˡ_)
open import Data.Maybe.Base using (is-just)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.String.Base using (String)

open import HEP.Category.FreePresheaf using (module Free)
open import HEP.DSL.Types
open import HEP.DSL.Generators
open import HEP.DSL.Expr using (showExpr)
open import HEP.DSL.Arrow using (_⇒_)
open import HEP.DSL.Param public using (Param; param)
open import HEP.DSL.Point public using (Point; nominal; up; down; _at_)
open import HEP.DSL.Expr public
  using (Expr; Exprs; col; lit; litB; add; mul; ge; eqN; andB; orB; notB; ite;
         varied; varied±; fold; done; _≔_⨾_; litN; #_; #*_)

module FreeAnalyses = Free Gens Leaf
open FreeAnalyses public using () renaming (Term to Analysis)

-- The constructors at any leaves: `HEP.DSL.Step` has other terms, with the
-- same generators, so the notation below builds and matches those too.
private
  open module Generic {L : Schema → Set} = Free Gens L using (leaf; act)
open module Sums {L : Schema → Set} = Free Gens L public
  using () renaming (none to empty; _⊕_ to _∥_)

-- Named channel scoping (corresponds to `channelWithLabel`).
pattern channel s a = act (withinᵍ s) a
-- A silent cut: nothing is counted. `when` is the counted one.
pattern guard c a = act (keepᵍ c) a
-- One cutflow row: its name, and how many pass the condition and how many fail
-- it, under the enclosing cuts and weights. It fills no histogram. A row is
-- identified by its channel path and name, so `HEP.Backend.Check` refuses a name
-- repeated in a channel. No rewrite or renaming touches the name.
pattern tally n c = leaf (tallyᵍ n c)
-- A scale factor: the name of its slot, and the weight.
pattern withSF k w a = act (weighᵍ k w) a
-- A 1D histogram fill: name, axis, observable.
pattern hist1D n x e = leaf (histᵍ n x e)
-- Keep the values `es` under the name `n`, for the output `o`
-- (`HEP.DSL.Output`, which has `foldᵒ` and the syntax). Its content on events is
-- `HEP.Semantics.Specification.observed`; kernels cannot compute a written one
-- yet, so `compile` refuses it.
pattern keepAs n o es = leaf (observeᵍ n o es)
-- Run the body once per object of a collection. It is an ordinary analysis, so
-- cuts, scale factors and histograms work per object. It reads the object's
-- fields, the event's scalars, and the named values, which are computed once
-- per event (and so can use folds). It cannot nest.
pattern each {fs} {vs} c es a = act (eachᵍ {fs} {vs} c es) a
-- New scalar columns, computed once per event, in front of the schema. A new
-- name hides an old one.
pattern bind {vs} es a = act (bindᵍ {vs} es) a

-- The analysis after an arrow between schemas: it reads the columns that the
-- arrow makes (`HEP.DSL.Arrow`).
pattern along f a = act (arrᵍ f) a

-- A cut that is counted in the cutflow, in a row called `name`.
whenAs : ∀ {Γ} → String → Expr Γ bool → Analysis Γ → Analysis Γ
whenAs name c a = tally name c ∥ guard c a

-- The same, with the row named by the printed cut.
when : ∀ {Γ} → Expr Γ bool → Analysis Γ → Analysis Γ
when c = whenAs (showExpr c) c

-- Two complementary cuts with one cutflow row (pass is the first arm).
branchAs : ∀ {Γ} → String → Expr Γ bool → Analysis Γ → Analysis Γ → Analysis Γ
branchAs name c t f = tally name c ∥ (guard c t ∥ guard (notB c) f)

branch : ∀ {Γ} → Expr Γ bool → Analysis Γ → Analysis Γ → Analysis Γ
branch c = branchAs (showExpr c) c

-- `each` by name: `forEach "jets" (hist1D "pt" axis (# "pt"))`, or, to read
-- event values inside, `forEachWith "jets" ("ht" ≔ … ⨾ done) (…)`.
forEachWith : ∀ {Γ vs} (name : String) {p : T (is-just (findColl name Γ))}
              (values : Exprs Γ vs)
            → Analysis (inner (fields (fromIsJust (findColl name Γ) p)) (vars vs ++ˡ Γ))
            → Analysis Γ
forEachWith {Γ} name {p} values body =
  each (collRef (fromIsJust (findColl name Γ) p)) values body

forEach : ∀ {Γ} (name : String) {p : T (is-just (findColl name Γ))}
        → Analysis (inner (fields (fromIsJust (findColl name Γ) p)) Γ) → Analysis Γ
forEach name {p} body = forEachWith name {p} done body

-- Convenience combinator matching `channelsWithLabels` in haskell-atlas.
channelWithCut : ∀ {Γ} → String → Expr Γ bool → Analysis Γ → Analysis Γ
channelWithCut label pred body = channel label (when pred body)

-- The same, with a name for the cutflow row.
channelWithCutAs : ∀ {Γ} → String → String → Expr Γ bool → Analysis Γ → Analysis Γ
channelWithCutAs label name pred body = channel label (whenAs name pred body)

-- Convenience combinator for conditional scale factors (e.g. barrel vs. endcap).
condSFAs : ∀ {Γ} → String → Expr Γ bool → String → Expr Γ num → Expr Γ num
         → Analysis Γ → Analysis Γ
condSFAs name cond slot thenW elseW body =
  branchAs name cond
    (withSF slot thenW body)
    (withSF slot elseW body)

condSF : ∀ {Γ} → Expr Γ bool → String → Expr Γ num → Expr Γ num → Analysis Γ → Analysis Γ
condSF cond = condSFAs (showExpr cond) cond

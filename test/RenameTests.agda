{-# OPTIONS --without-K --safe #-}

-- Renamings (`HEP.DSL.Rename`): an analysis written on a small schema, with a
-- collection, folds and an `each` with a bound value, runs on a larger one with
-- another column order and other names. Also that cutflow rows keep their names, what
-- the by-name construction refuses, and why renamed analyses can be equivalent
-- when the originals are not.
module RenameTests where

open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties
  using (↭-singleton-inv)
open import Data.Maybe.Base using (just; nothing)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ)
open import Data.String.Base using (String)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Relation.Nullary.Negation.Core using (¬_)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Rename
open import HEP.DSL.Arrow
open import HEP.DSL.Notation using (_*_; _+_; _≥_; _∧_)
open import HEP.DSL.Fold using (sumOver)
open import HEP.Backend.Eval
open import HEP.Backend.Cutflow
open import HEP.Examples.Jets
open import HEP.Semantics hiding (at)  -- `_at_` makes points
open import HEP.Semantics.Core using (rows)
open import HEP.Semantics.Rename
open import HEP.Semantics.Arrow
open import HEP.Core.Reducer using (mkCounts)
open import HEP.MLIR.Compile

private
  q : ℕ → ℚ
  q = fromℕℚ

------------------------------------------------------------------------
-- An analysis on the schema it needs
------------------------------------------------------------------------

  Small Large : Schema
  Small = "pt" ∶ num ∷ "jets" ∶* JetFields atMost 20 ∷ "trig" ∶ bool ∷ []
  Large = "run" ∶ num ∷ "AntiKt4" ∶* JetFields atMost 10 ∷ "HLT" ∶ bool
        ∷ "muons" ∶* (("pt" , num) ∷ []) atMost 4 ∷ "pt" ∶ num ∷ []

  -- The fold items and the body of the `each` read event columns, so the
  -- renaming has to go under both.
  small : Analysis Small
  small =
    channel "sel"
      (when (# "trig" ∧ # "pt" ≥ litN 20)
        ( hist1D "ht" htAxis (sumOver "jets" (ite (# "trig") (# "pt") (litN 0)))
        ∥ forEachWith "jets" ("ht" ≔ sumOver "jets" (# "pt") ⨾ done)
            (when (# "trig" ∧ # "pt" + # "pt" ≥ varied jes up (# "ht") (# "ht" * litN 2))
              (hist1D "lead" htAxis (# "pt")))))

  ρ : Ren Large Small
  ρ = byNameWith (("jets" , "AntiKt4") ∷ ("trig" , "HLT") ∷ [])

  large : Analysis Large
  large = renameᵃ ρ small

  smallEvents : List (Event Small)
  smallEvents =
      truncate (mkRaw (q 2) (q 30 ∷ (jet 60 true ∷ jet 20 false ∷ []) ∷ true ∷ []))
    ∷ truncate (mkRaw (q 1) (q 10 ∷ (jet 50 false ∷ []) ∷ true ∷ []))
    ∷ []

  largeEvents : List (Event Large)
  largeEvents =
      truncate (mkRaw (q 2) (q 7 ∷ (jet 60 true ∷ jet 20 false ∷ []) ∷ true
                     ∷ ((q 99 ∷ []) ∷ []) ∷ q 30 ∷ []))
    ∷ truncate (mkRaw (q 1) (q 8 ∷ (jet 50 false ∷ []) ∷ true ∷ [] ∷ q 10 ∷ []))
    ∷ []

  _ : map (readEvent ρ) largeEvents ≡ smallEvents
  _ = refl

  fills : List FillRecord
  fills =
      mkFill "sel/ht" nominal htAxis (q 80) (q 2)
    ∷ mkFill "sel/lead" nominal htAxis (q 60) (q 2)
    ∷ mkFill "sel/ht" (jes at up) htAxis (q 80) (q 2)
    ∷ []

  _ : evalStream small smallEvents ≡ fills
  _ = refl

  _ : evalStream large largeEvents ≡ fills
  _ = refl

  -- One event cut, one passed, and one of its two jets passes the inner cut.
  _ : cutflowStream large largeEvents ≡ cutflowStream small smallEvents
  _ = rename-cutflowStream ρ small largeEvents

  _ : rows (cutflowStream small smallEvents)
      ≡ mkCounts 1 1 (q 2) (q 1) ∷ mkCounts 1 1 (q 2) (q 2)
      ∷ mkCounts 1 1 (q 2) (q 1) ∷ mkCounts 0 2 (q 0) (q 4) ∷ []
  _ = refl

  -- A row keeps the name it was given where it was written.
  _ : map cutName (cutflowStream large largeEvents)
      ≡ "(trig && (pt >= 20.0))" ∷ "(trig && ((pt + pt) >= vary[jes = 1](ht -> (ht * 2.0))))"
      ∷ "(trig && (pt >= 20.0))" ∷ "(trig && ((pt + pt) >= vary[jes = 1](ht -> (ht * 2.0))))"
      ∷ []
  _ = refl

------------------------------------------------------------------------
-- It compiles
------------------------------------------------------------------------

  accepted : ∀ {A B : Set} → A ⊎ B → Bool
  accepted (inj₁ _) = false
  accepted (inj₂ _) = true

  _ : accepted (compile "renamed" large) ≡ true
  _ = refl

------------------------------------------------------------------------
-- Projection
------------------------------------------------------------------------

  Wider : Schema
  Wider = "trig" ∶ bool ∷ "met" ∶ num ∷ "jets" ∶* JetFields atMost 20 ∷ "pt" ∶ num ∷ []

  π : Ren Wider Small
  π = byName

  widerEvents : List (Event Wider)
  widerEvents =
      truncate (mkRaw (q 2) (true ∷ q 5 ∷ (jet 60 true ∷ jet 20 false ∷ []) ∷ q 30 ∷ []))
    ∷ []

  _ : cutflowStream (renameᵃ π small) widerEvents
      ≡ cutflowStream small (map (readEvent π) widerEvents)
  _ = rename-cutflowStream π small widerEvents

  -- The jets example, moved to a schema with more columns, one of them renamed.
  Recorded : Schema
  Recorded = "run" ∶ num ∷ "jets" ∶* JetFields atMost 20 ∷ "HLT" ∶ bool ∷ "met" ∶ num ∷ []

  σ : Ren Recorded Jets
  σ = byNameWith (("pass_trig" , "HLT") ∷ [])

  _ : ∀ es → evalStream (renameᵃ σ jetAnalysis) es
             ≡ evalStream jetAnalysis (map (readEvent σ) es)
  _ = rename-evalStream σ jetAnalysis

  _ : accepted (compile "jets_recorded" (renameᵃ σ jetAnalysis)) ≡ true
  _ = refl

------------------------------------------------------------------------
-- What the construction by name refuses
------------------------------------------------------------------------

  -- A missing column.
  _ : renaming? [] Large Small ≡ nothing
  _ = refl

  -- A column of another type.
  _ : renaming? (("jets" , "muons") ∷ ("trig" , "HLT") ∷ []) Large Small ≡ nothing
  _ = refl

  -- A pair for a column that is not there, and two pairs for one column.
  _ : renaming? (("triger" , "HLT") ∷ []) Wider Small ≡ nothing
  _ = refl

  _ : renaming? (("pt" , "pt") ∷ ("pt" , "met") ∷ []) Wider Small ≡ nothing
  _ = refl

  -- A collection that may have more objects than the analysis allows.
  _ : renaming? [] ("jets" ∶* JetFields atMost 21 ∷ []) ("jets" ∶* JetFields atMost 20 ∷ []) ≡ nothing
  _ = refl

------------------------------------------------------------------------
-- Arrows
------------------------------------------------------------------------

  -- The arrow of the renaming reads the small row off the large one.
  _ : map (λ e → ⟦ fromRen ρ ⟧⇒ nominal (row e)) largeEvents
      ≡ map row smallEvents
  _ = refl

  -- A calibrated column, different with `jes` shifted. `HEP.DSL.Step.along` moves
  -- an analysis along such an arrow (`TransportTests`).
  calibrate : Large ⇒ Small
  calibrate =
       varied jes up (# "pt") (# "pt" * litN 2)
    ∷ᵉ #* "AntiKt4"
    ∷ᶜ # "HLT"
    ∷ᵉ []

  _ : map (λ e → lookupRow (⟦ calibrate ⟧⇒ (jes at up) (row e)) here) largeEvents
      ≡ q 60 ∷ q 20 ∷ []
  _ = refl

------------------------------------------------------------------------
-- Renaming does not reflect equivalence
------------------------------------------------------------------------

  Two One : Schema
  Two = "x" ∶ num ∷ "y" ∶ num ∷ []
  One = "z" ∶ num ∷ []

  both : Ren One Two
  both = byNameWith (("x" , "z") ∷ ("y" , "z") ∷ [])

  hx hy : Analysis Two
  hx = hist1D "h" htAxis (# "x")
  hy = hist1D "h" htAxis (# "y")

  _ : renameᵃ both hx ≡ renameᵃ both hy
  _ = refl

  _ : ¬ (hx ≋ hy)
  _ = λ p → differ (cong (map value)
              (↭-singleton-inv (_≋_.at p (mkCtx (q 1 ∷ q 2 ∷ []) "" (q 1) nominal))))
    where
      differ : ¬ (q 1 ∷ [] ≡ q 2 ∷ [])
      differ ()

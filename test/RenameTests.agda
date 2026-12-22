{-# OPTIONS --without-K --safe #-}

-- Renamings (`HEP.DSL.Rename`): an analysis written on a small schema, with a
-- collection, folds and an `each` with a bound value, runs on a larger one with
-- another column order and other names. Also the names a renaming changes, what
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
open import HEP.DSL.Fold using (sumOver)
open import HEP.Backend.Eval
open import HEP.Backend.Cutflow
open import HEP.Examples.Jets
open import HEP.Semantics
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
  Small = "pt" ∶ num ∷ "jets" ∶* JetFields ∷ "trig" ∶ bool ∷ []
  Large = "run" ∶ num ∷ "AntiKt4" ∶* JetFields ∷ "HLT" ∶ bool
        ∷ "muons" ∶* (("pt" , num) ∷ []) ∷ "pt" ∶ num ∷ []

  -- The fold items and the body of the `each` read event columns, so the
  -- renaming has to go under both.
  small : Analysis Small
  small =
    channel "sel"
      (when (andB (# "trig") (ge (# "pt") (litN 20)))
        ( hist1D "ht" htAxis (sumOver "jets" (ite (# "trig") (# "pt") (litN 0)))
        ∥ forEachWith "jets" ("ht" ≔ sumOver "jets" (# "pt") ⨾ done)
            (when (andB (# "trig")
                        (ge (add (# "pt") (# "pt"))
                            (varied 1 (# "ht") (mul (# "ht") (litN 2)))))
              (hist1D "lead" htAxis (# "pt")))))

  ρ : Ren Large Small
  ρ = byNameWith (("jets" , "AntiKt4") ∷ ("trig" , "HLT") ∷ [])

  large : Analysis Large
  large = renameᵃ ρ small

  smallEvents : List (Event Small)
  smallEvents =
      mkEvent (q 2) (q 30 ∷ (jet 60 true ∷ jet 20 false ∷ []) ∷ true ∷ [])
    ∷ mkEvent (q 1) (q 10 ∷ (jet 50 false ∷ []) ∷ true ∷ [])
    ∷ []

  largeEvents : List (Event Large)
  largeEvents =
      mkEvent (q 2) (q 7 ∷ (jet 60 true ∷ jet 20 false ∷ []) ∷ true
                     ∷ ((q 99 ∷ []) ∷ []) ∷ q 30 ∷ [])
    ∷ mkEvent (q 1) (q 8 ∷ (jet 50 false ∷ []) ∷ true ∷ [] ∷ q 10 ∷ [])
    ∷ []

  _ : map (readEvent ρ) largeEvents ≡ smallEvents
  _ = refl

  fills : List FillRecord
  fills =
      mkFill "sel/ht" nothing htAxis (q 80) (q 2)
    ∷ mkFill "sel/lead" nothing htAxis (q 60) (q 2)
    ∷ mkFill "sel/ht" (just 1) htAxis (q 80) (q 2)
    ∷ []

  _ : evalStream small smallEvents ≡ fills
  _ = refl

  _ : evalStream large largeEvents ≡ fills
  _ = refl

  -- One event cut, one passed, and one of its two jets passes the inner cut.
  _ : rows (cutflowStream large largeEvents)
      ≡ rows (cutflowStream small smallEvents)
  _ = refl

  _ : rows (cutflowStream small smallEvents)
      ≡ mkCounts 1 1 (q 2) (q 1) ∷ mkCounts 1 1 (q 2) (q 2)
      ∷ mkCounts 1 1 (q 2) (q 1) ∷ mkCounts 0 2 (q 0) (q 4) ∷ []
  _ = refl

  -- The printed names of the cuts follow the columns.
  _ : keepsNames ρ ≡ false
  _ = refl

  _ : map cutName (cutflowStream small smallEvents)
      ≡ "(trig && (pt >= 20.0))" ∷ "(trig && ((pt + pt) >= vary[1](ht -> (ht * 2.0))))"
      ∷ "(trig && (pt >= 20.0))" ∷ "(trig && ((pt + pt) >= vary[1](ht -> (ht * 2.0))))"
      ∷ []
  _ = refl

  _ : map cutName (cutflowStream large largeEvents)
      ≡ "(HLT && (pt >= 20.0))" ∷ "(HLT && ((pt + pt) >= vary[1](ht -> (ht * 2.0))))"
      ∷ "(HLT && (pt >= 20.0))" ∷ "(HLT && ((pt + pt) >= vary[1](ht -> (ht * 2.0))))"
      ∷ []
  _ = refl

------------------------------------------------------------------------
-- It compiles
------------------------------------------------------------------------

  accepted : ∀ {A B : Set} → A ⊎ B → Bool
  accepted (inj₁ _) = false
  accepted (inj₂ _) = true

  _ : accepted (compile nothing "renamed" large) ≡ true
  _ = refl

  _ : accepted (compile (just 4) "renamed" large) ≡ true
  _ = refl

------------------------------------------------------------------------
-- Projection keeps names, so whole cutflows
------------------------------------------------------------------------

  Wider : Schema
  Wider = "trig" ∶ bool ∷ "met" ∶ num ∷ "jets" ∶* JetFields ∷ "pt" ∶ num ∷ []

  π : Ren Wider Small
  π = byName

  widerEvents : List (Event Wider)
  widerEvents =
      mkEvent (q 2) (true ∷ q 5 ∷ (jet 60 true ∷ jet 20 false ∷ []) ∷ q 30 ∷ [])
    ∷ []

  _ : cutflowStream (renameᵃ π small) widerEvents
      ≡ cutflowStream small (map (readEvent π) widerEvents)
  _ = rename-cutflowStream π (keeps π _) small widerEvents

  -- The jets example, moved to a schema with more columns, one of them renamed.
  Recorded : Schema
  Recorded = "run" ∶ num ∷ "jets" ∶* JetFields ∷ "HLT" ∶ bool ∷ "met" ∶ num ∷ []

  σ : Ren Recorded Jets
  σ = byNameWith (("pass_trig" , "HLT") ∷ [])

  _ : ∀ es → evalStream (renameᵃ σ jetAnalysis) es
             ≡ evalStream jetAnalysis (map (readEvent σ) es)
  _ = rename-evalStream σ jetAnalysis

  _ : accepted (compile nothing "jets_recorded" (renameᵃ σ jetAnalysis)) ≡ true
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

------------------------------------------------------------------------
-- Arrows
------------------------------------------------------------------------

  -- The arrow of the renaming reads the small row off the large one.
  _ : map (λ e → ⟦ fromRen ρ ⟧⇒ nothing (row e)) largeEvents
      ≡ map row smallEvents
  _ = refl

  -- A calibrated column, different in variation 1. `HEP.DSL.Step.along` moves
  -- an analysis along such an arrow (`TransportTests`).
  calibrate : Large ⇒ Small
  calibrate =
       varied 1 (# "pt") (mul (# "pt") (litN 2))
    ∷ᵉ there here
    ∷ᶜ # "HLT"
    ∷ᵉ []

  _ : map (λ e → lookupRow (⟦ calibrate ⟧⇒ (just 1) (row e)) here) largeEvents
      ≡ q 60 ∷ q 20 ∷ []
  _ = refl

------------------------------------------------------------------------
-- Renaming does not reflect equivalence
------------------------------------------------------------------------

  Two One : Schema
  Two = "x" ∶ num ∷ "y" ∶ num ∷ []
  One = "z" ∶ num ∷ []

  both : Ren One Two
  both = here ∷ here ∷ []

  hx hy : Analysis Two
  hx = hist1D "h" htAxis (# "x")
  hy = hist1D "h" htAxis (# "y")

  _ : renameᵃ both hx ≡ renameᵃ both hy
  _ = refl

  _ : ¬ (hx ≋ hy)
  _ = λ p → differ (cong (map value)
              (↭-singleton-inv (at p (mkCtx (q 1 ∷ q 2 ∷ []) "" (q 1) nothing))))
    where
      differ : ¬ (q 1 ∷ [] ≡ q 2 ∷ [])
      differ ()

{-# OPTIONS --without-K --safe #-}

-- The operators of `HEP.DSL.Notation` are the constructors of `Expr`, bind as
-- written, and compare correctly. Collections by name (`#*_`) are references.
module NotationTests where

open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Maybe.Base using (nothing)
open import Data.Product.Base using (_,_)
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Arrow
open import HEP.DSL.Notation
open import HEP.DSL.Show using (showExpr)
open import HEP.Examples.Jets using (Jets)
open import HEP.Examples.Toy using (Toy; jes; ptAxis)
open import HEP.Semantics.Expr using (evalExpr)

------------------------------------------------------------------------
-- Each operator, for any expressions
------------------------------------------------------------------------

module _ {Γ : Schema} (a b c d : Expr Γ num) (p q r : Expr Γ bool) where

  _ : a + b ≡ add a b
  _ = refl
  _ : a * b ≡ mul a b
  _ = refl
  _ : (a ≥ b) ≡ ge a b
  _ = refl
  _ : (a ≤ b) ≡ ge b a
  _ = refl
  _ : (a > b) ≡ notB (ge b a)
  _ = refl
  _ : (a < b) ≡ notB (ge a b)
  _ = refl
  _ : (a == b) ≡ eqN a b
  _ = refl
  _ : (¬ p) ≡ notB p
  _ = refl
  _ : (p ∧ q) ≡ andB p q
  _ = refl
  _ : (p ∨ q) ≡ orB p q
  _ = refl

  ----------------------------------------------------------------------
  -- Precedence
  ----------------------------------------------------------------------

  _ : a + b * c + d ≡ add (add a (mul b c)) d
  _ = refl

  _ : a + b ≥ c * d ≡ ge (add a b) (mul c d)
  _ = refl

  _ : ¬ a ≥ b ∧ ¬ ¬ q ≡ andB (notB (ge a b)) (notB (notB q))
  _ = refl

  _ : p ∧ q ∨ ¬ r ∧ a == b ≡ orB (andB p q) (andB (notB r) (eqN a b))
  _ = refl

  _ : p ∧ q ∧ r ≡ andB p (andB q r)
  _ = refl

  _ : p ∨ q ∨ r ≡ orB p (orB q r)
  _ = refl

------------------------------------------------------------------------
-- Beside the rest of the language
------------------------------------------------------------------------

private
  X : Schema
  X = "x" ∶ num ∷ "ok" ∶ bool ∷ []

  -- In an arrow, beside a name.
  _ : _≡_ {A = Toy ⇒ X}
      (# "pt" + litN 1 ∷ᵉ # "pass_trig" ∨ # "pt" < litN 2 ∷ᵉ [])
      (add (# "pt") (litN 1) ∷ᵉ (orB (# "pass_trig") (notB (ge (# "pt") (litN 2))) ∷ᵉ []))
  _ = refl

  -- In a tuple.
  _ : _≡_ {A = Exprs Toy (("x" , num) ∷ ("ok" , bool) ∷ [])}
      ("x" ≔ # "pt" * litN 2 ⨾ "ok" ≔ # "pass_trig" ∨ # "is_barrel" ⨾ done)
      ("x" ≔ mul (# "pt") (litN 2) ⨾ ("ok" ≔ orB (# "pass_trig") (# "is_barrel") ⨾ done))
  _ = refl

  -- As arguments, and beside `∥`.
  _ : _≡_ {A = Analysis Toy}
      ( guard (# "pass_trig" ∧ # "pt" ≥ litN 25) (hist1D "x" ptAxis (# "pt" + litN 1))
      ∥ hist1D "y" ptAxis (varied jes up (# "pt") (# "pt" * litN 2)))
      ( guard (andB (# "pass_trig") (ge (# "pt") (litN 25)))
              (hist1D "x" ptAxis (add (# "pt") (litN 1)))
      ∥ hist1D "y" ptAxis (varied jes up (# "pt") (mul (# "pt") (litN 2))))
  _ = refl

  -- A printed cut names its cutflow row, so it must not move.
  _ : showExpr {Toy} (# "pass_trig" ∧ # "pt" > litN 25)
      ≡ "(pass_trig && !(25.0 >= pt))"
  _ = refl

  -- They match, too.
  cuts : ∀ {Γ} → Expr Γ bool → List String
  cuts (p ∧ q) = showExpr p ∷ cuts q
  cuts p       = showExpr p ∷ []

  _ : cuts {Toy} (# "pass_trig" ∧ # "is_barrel" ∧ # "pt" ≥ litN 25)
      ≡ "pass_trig" ∷ "is_barrel" ∷ "(pt >= 25.0)" ∷ []
  _ = refl

------------------------------------------------------------------------
-- The comparisons, below, at and above
------------------------------------------------------------------------

private
  at1,2,3 : (∀ {Γ} → Expr Γ num → Expr Γ num → Expr Γ bool) → List Bool
  at1,2,3 _~_ = map (λ n → evalExpr {[]} nominal [] (litN n ~ litN 2)) (1 ∷ 2 ∷ 3 ∷ [])

  _ : at1,2,3 (λ a b → a < b) ≡ true ∷ false ∷ false ∷ []
  _ = refl
  _ : at1,2,3 (λ a b → a ≤ b) ≡ true ∷ true ∷ false ∷ []
  _ = refl
  _ : at1,2,3 (λ a b → a == b) ≡ false ∷ true ∷ false ∷ []
  _ = refl
  _ : at1,2,3 (λ a b → a ≥ b) ≡ false ∷ true ∷ true ∷ []
  _ = refl
  _ : at1,2,3 (λ a b → a > b) ≡ false ∷ false ∷ true ∷ []
  _ = refl

------------------------------------------------------------------------
-- Collections by name
------------------------------------------------------------------------

_ : #*_ {Jets} "jets" ≡ there here
_ = refl

-- No such column, and a column that is not a collection. `#*` refuses both.
_ : findColl "jet" Jets ≡ nothing
_ = refl
_ : findColl "met" Jets ≡ nothing
_ = refl

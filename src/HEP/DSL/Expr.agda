{-# OPTIONS --without-K --safe #-}

-- The expression language: its syntax, the folds over it, and its printer. It
-- is apart from `HEP.DSL.Analysis` because the cutflow combinators there name a
-- row by the printed cut. `HEP.DSL.Analysis` re-exports the syntax,
-- `HEP.DSL.Algebra` the folds and `HEP.DSL.Show` the printer.
module HEP.DSL.Expr where

open import Data.Bool.Base using (Bool; true; false; T)
open import Data.Integer.Base using (ℤ)
import Data.Integer.Show as ℤShow
open import Data.List.Base using ([]; _∷_) renaming (_++_ to _++ˡ_)
open import Data.Maybe.Base using (is-just)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)
open import Data.String.Base using (String; _++_)

open import HEP.DSL.Param using (Param; paramName)
open import HEP.DSL.Point using (up; down)
open import HEP.DSL.Types

-- The one expression language: typed, first-order, reading columns of `Γ`.
data Expr (Γ : Schema) : BTy → Set
data Exprs (Γ : Schema) : Fields → Set

data Expr Γ where
  col   : ∀ {τ} → Ref Γ (val τ) → Expr Γ τ
  lit   : Decimal → Expr Γ num
  litB  : Bool → Expr Γ bool
  add   : Expr Γ num → Expr Γ num → Expr Γ num
  mul   : Expr Γ num → Expr Γ num → Expr Γ num
  ge    : Expr Γ num → Expr Γ num → Expr Γ bool
  eqN   : Expr Γ num → Expr Γ num → Expr Γ bool
  andB  : Expr Γ bool → Expr Γ bool → Expr Γ bool
  orB   : Expr Γ bool → Expr Γ bool → Expr Γ bool
  notB  : Expr Γ bool → Expr Γ bool
  -- Branchless conditional (lowers to MLIR `arith.select`).
  ite   : ∀ {τ} → Expr Γ bool → Expr Γ τ → Expr Γ τ → Expr Γ τ
  -- Systematic variation: `varied p s a b` is `b` while the analysis is run at
  -- a point where parameter `p` is at setting `s ≠ 0`, and `a` otherwise. It may
  -- appear in cuts, weights and observables alike.
  varied : ∀ {τ} → Param → ℤ → Expr Γ τ → Expr Γ τ → Expr Γ τ
  -- The fold over the objects of a collection, in order: an algebra of
  -- `X ↦ 1 + X × item` (`HEP.Core.Algebra`). Each object is mapped to a tuple
  -- of items, which read its fields and the event's scalars, so folds do not
  -- nest. The state, another tuple, starts at `start`; `step` gives the new
  -- state from the old one and the items; `result` reads the final state.
  fold   : ∀ {fs it st τ m} → Ref Γ (objs m fs)
         → (items : Exprs (inner fs Γ) it)
         → (start : Exprs [] st)
         → (step  : Exprs (vars (st ++ˡ it)) st)
         → (result : Expr (vars st) τ)
         → Expr Γ τ

-- A tuple of named expressions: `"n" ≔ e ⨾ "s" ≔ f ⨾ done`.
data Exprs Γ where
  done  : Exprs Γ []
  _≔_⨾_ : ∀ {τ fs} (n : String) → Expr Γ τ → Exprs Γ fs → Exprs Γ ((n , τ) ∷ fs)

infixr 4 _≔_⨾_

-- An up/down pair: `varied± p nom u d` is `u` with `p` at `up`, `d` with `p`
-- at `down`, and `nom` otherwise.
varied± : ∀ {Γ τ} → Param → Expr Γ τ → Expr Γ τ → Expr Γ τ → Expr Γ τ
varied± p nom u d = varied p up (varied p down nom d) u

litN : ∀ {Γ} → ℕ → Expr Γ num
litN n = lit (natD n)

-- Column access by name: `# "pt"`. A missing column or a type mismatch is a
-- type error. The schema must be known from the context.
infix 10 #_ #*_

#_ : ∀ {Γ τ} (name : String) {_ : T (is-just (findRef name (val τ) Γ))} → Expr Γ τ
#_ {Γ} {τ} name {p} = col (fromIsJust (findRef name (val τ) Γ) p)

-- A collection by name, as `_∶*_atMost_` declares it: `#* "jets"`, for the arrows
-- (`_∷ᶜ_`) and `eachᵍ`. A name that is not a collection is a type error.
#*_ : ∀ {Γ} (name : String) {p : T (is-just (findColl name Γ))}
    → let c = fromIsJust (findColl name Γ) p in Ref Γ (objs (most c) (fields c))
#*_ {Γ} name {p} = collRef (fromIsJust (findColl name Γ) p)

-- Algebra over typed expressions: a carrier `F τ` for every value type.
-- The parts of a `fold` live in other schemas, so an algebra is indexed by
-- them. `G` is the carrier for tuples.
record ExprAlg (F : Schema → BTy → Set) (G : Schema → Fields → Set) : Set where
  field
    onCol    : ∀ {Γ τ} → Ref Γ (val τ) → F Γ τ
    onLit    : ∀ {Γ} → Decimal → F Γ num
    onLitB   : ∀ {Γ} → Bool → F Γ bool
    onAdd    : ∀ {Γ} → F Γ num → F Γ num → F Γ num
    onMul    : ∀ {Γ} → F Γ num → F Γ num → F Γ num
    onGe     : ∀ {Γ} → F Γ num → F Γ num → F Γ bool
    onEqN    : ∀ {Γ} → F Γ num → F Γ num → F Γ bool
    onAnd    : ∀ {Γ} → F Γ bool → F Γ bool → F Γ bool
    onOr     : ∀ {Γ} → F Γ bool → F Γ bool → F Γ bool
    onNot    : ∀ {Γ} → F Γ bool → F Γ bool
    onIte    : ∀ {Γ τ} → F Γ bool → F Γ τ → F Γ τ → F Γ τ
    onVaried : ∀ {Γ τ} → Param → ℤ → F Γ τ → F Γ τ → F Γ τ
    onFold   : ∀ {Γ fs it st τ m} → Ref Γ (objs m fs) → G (inner fs Γ) it → G [] st
             → G (vars (st ++ˡ it)) st → F (vars st) τ → F Γ τ
    onDone   : ∀ {Γ} → G Γ []
    onBind   : ∀ {Γ τ fs} (n : String) → F Γ τ → G Γ fs → G Γ ((n , τ) ∷ fs)

module _ {F G} (alg : ExprAlg F G) where
  open ExprAlg alg

  foldExpr  : ∀ {Γ τ} → Expr Γ τ → F Γ τ
  foldExprs : ∀ {Γ fs} → Exprs Γ fs → G Γ fs

  foldExpr (col r)     = onCol r
  foldExpr (lit d)     = onLit d
  foldExpr (litB b)    = onLitB b
  foldExpr (add a b)   = onAdd (foldExpr a) (foldExpr b)
  foldExpr (mul a b)   = onMul (foldExpr a) (foldExpr b)
  foldExpr (ge a b)    = onGe (foldExpr a) (foldExpr b)
  foldExpr (eqN a b)   = onEqN (foldExpr a) (foldExpr b)
  foldExpr (andB a b)  = onAnd (foldExpr a) (foldExpr b)
  foldExpr (orB a b)   = onOr (foldExpr a) (foldExpr b)
  foldExpr (notB a)    = onNot (foldExpr a)
  foldExpr (ite c t f) = onIte (foldExpr c) (foldExpr t) (foldExpr f)
  foldExpr (varied p s a b) = onVaried p s (foldExpr a) (foldExpr b)
  foldExpr (fold c items start step result) =
    onFold c (foldExprs items) (foldExprs start) (foldExprs step) (foldExpr result)

  foldExprs done          = onDone
  foldExprs (n ≔ e ⨾ es)  = onBind n (foldExpr e) (foldExprs es)

showExprAlg : ExprAlg (λ _ _ → String) (λ _ _ → String)
showExprAlg = record
  { onCol  = refName
  ; onLit  = showDec
  ; onLitB = λ { true → "true" ; false → "false" }
  ; onAdd  = λ a b → "(" ++ a ++ " + " ++ b ++ ")"
  ; onMul  = λ a b → "(" ++ a ++ " * " ++ b ++ ")"
  ; onGe   = λ a b → "(" ++ a ++ " >= " ++ b ++ ")"
  ; onEqN  = λ a b → "(" ++ a ++ " == " ++ b ++ ")"
  ; onAnd  = λ a b → "(" ++ a ++ " && " ++ b ++ ")"
  ; onOr   = λ a b → "(" ++ a ++ " || " ++ b ++ ")"
  ; onNot  = λ a → "!" ++ a
  ; onIte  = λ c t f → "(" ++ c ++ " ? " ++ t ++ " : " ++ f ++ ")"
  ; onVaried = λ p s a b →
                 "vary[" ++ paramName p ++ " = " ++ ℤShow.show s ++ "](" ++ a ++ " -> " ++ b ++ ")"
  ; onFold = λ c items start step result →
               "fold(" ++ refName c ++ "; " ++ items ++ "; " ++ start ++ "; " ++ step
                 ++ "; " ++ result ++ ")"
  ; onDone = ""
  ; onBind = λ n a rest → n ++ " = " ++ a ++ ", " ++ rest
  }

showExpr : ∀ {Γ τ} → Expr Γ τ → String
showExpr = foldExpr showExprAlg

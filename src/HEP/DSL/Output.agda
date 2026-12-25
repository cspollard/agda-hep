{-# OPTIONS --without-K --safe #-}

-- A syntax for some outputs `(N , φ)` (`HEP.Semantics.Run`), on values with
-- fields `ys`. `φ` is a homomorphism `Bag(ℚ × Y) → (cells → ℚᵏ)`, followed in
-- each cell by a function `ℚᵏ → ℚᵐ` that sends 0 to 0; `N` is `cells → ℚᵐ`,
-- added cell by cell. What it means is in `HEP.Semantics.Written`.
--
-- The syntax of the two parts:
--
--   * `cells`, `each`: the homomorphism. A value of weight `w` adds `each` to
--     the cell it is in. `each` reads the column "w" and the value.
--   * `end`: the function in each cell. It reads the sums.
--   * Both read `inputs`, numbers that are the same for every event, such as the
--     weights of a network.
--
-- That `end` sends 0 to 0, whatever the inputs, is checked on the syntax
-- (`wellFormed`; soundness is `HEP.Semantics.Written.end-zero`). The check is
-- conservative. So an untouched cell needs no case of its own.
module HEP.DSL.Output where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; T)
open import Data.List.Base using (List; []; _∷_; _++_; map; length; null)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<ᵇ_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (0ℚ)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
open import Relation.Nullary.Decidable.Core using (does)

open import HEP.DSL.Types
open import HEP.DSL.Expr
open import HEP.DSL.Uses using (exprVars; exprsVars)

-- Named numbers.
nums : List String → Fields
nums = map (_, num)

-- Where a value goes: one cell, the bins of an axis, or both of two.
data Cells (ys : Fields) : Set where
  inOne  : Cells ys
  inBins : Axis → Expr (vars ys) num → Cells ys
  _×ᶜ_   : Cells ys → Cells ys → Cells ys

------------------------------------------------------------------------
-- The check
------------------------------------------------------------------------

refIndex : ∀ {Γ c} → Ref Γ c → ℕ
refIndex here      = 0
refIndex (there r) = suc (refIndex r)

-- Is a number zero when the first `n` columns are? "No" if in doubt.
vanishes : ∀ {Γ τ} → ℕ → Expr Γ τ → Bool
vanishes n (col r)          = refIndex r <ᵇ n
vanishes n (lit d)          = does (toℚ d ℚP.≟ 0ℚ)
vanishes n (add a b)        = vanishes n a ∧ vanishes n b
vanishes n (mul a b)        = vanishes n a ∨ vanishes n b
vanishes n (ite _ a b)      = vanishes n a ∧ vanishes n b
vanishes n (varied _ _ a b) = vanishes n a ∧ vanishes n b
vanishes n _                = false

allVanish : ∀ {Γ fs} → ℕ → Exprs Γ fs → Bool
allVanish n done         = true
allVanish n (_ ≔ e ⨾ es) = vanishes n e ∧ allVanish n es

cellsVars : ∀ {ys} → Cells ys → Bool
cellsVars inOne        = true
cellsVars (inBins _ e) = null (exprVars e)
cellsVars (c ×ᶜ d)     = cellsVars c ∧ cellsVars d

-- The output's own expressions name no variation (a variation belongs in the
-- values kept), and `end` sends zero sums to zero.
wellFormed : ∀ {ys Γ Δ fs gs} → ℕ → Cells ys → Exprs Γ fs → Exprs Δ gs → Bool
wellFormed n cells each end =
  cellsVars cells ∧ null (exprsVars each) ∧ null (exprsVars end) ∧ allVanish n end

------------------------------------------------------------------------
-- A written output
------------------------------------------------------------------------

record Written (ys : Fields) : Set where
  constructor written
  field
    {inputs}     : Fields
    {sums keeps} : List String
    cells        : Cells ys
    each         : Exprs (vars (("w" , num) ∷ ys) ++ vars inputs) (nums sums)
    end          : Exprs (vars (nums sums) ++ vars inputs) (nums keeps)
    {ok}         : T (wellFormed (length sums) cells each end)

open Written public

------------------------------------------------------------------------
-- The outputs a leaf may name
------------------------------------------------------------------------

-- The values of a histogram, and of a cutflow row.
Observable Condition : Fields
Observable = ("x" , num) ∷ []
Condition  = ("passed" , bool) ∷ []

-- The named ones are those the kernels know (`HEP.Core.Elaborate`).
data Outputˢ : Fields → Set where
  histᵒ  : Axis → Outputˢ Observable
  tallyᵒ : Outputˢ Condition
  foldᵒ  : ∀ {ys} → Written ys → Outputˢ ys

-- A bin of a histogram: `(Σw, (Σw)², Σwx)` of what one event puts in it.
histʷ : Axis → Written Observable
histʷ ax = written {inputs = []} {sums = "y" ∷ "m" ∷ []} {keeps = "sumw" ∷ "sumw2" ∷ "sumwx" ∷ []}
  (inBins ax (col here))
  ("y" ≔ col here ⨾ "m" ≔ mul (col here) (col (there here)) ⨾ done)
  ("sumw" ≔ col here ⨾ "sumw2" ≔ mul (col here) (col here) ⨾ "sumwx" ≔ col (there here) ⨾ done)

-- A cutflow row: passed and failed, raw and weighted.
tallyʷ : Written Condition
tallyʷ = written {inputs = []} {sums = ks} {keeps = ks} inOne
  (  "nPass" ≔ ite c (litN 1) (litN 0) ⨾ "nFail" ≔ ite c (litN 0) (litN 1)
   ⨾ "wPass" ≔ ite c w (litN 0)        ⨾ "wFail" ≔ ite c (litN 0) w ⨾ done)
  (  "nPass" ≔ col here ⨾ "nFail" ≔ col (there here)
   ⨾ "wPass" ≔ col (there (there here)) ⨾ "wFail" ≔ col (there (there (there here))) ⨾ done)
  where
    ks = "nPass" ∷ "nFail" ∷ "wPass" ∷ "wFail" ∷ []
    w  = col here
    c  = col (there here)

-- Each names one of the written outputs.
asWritten : ∀ {ys} → Outputˢ ys → Written ys
asWritten (histᵒ ax) = histʷ ax
asWritten tallyᵒ     = tallyʷ
asWritten (foldᵒ W)  = W

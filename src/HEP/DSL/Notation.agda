{-# OPTIONS --without-K --safe #-}

-- Infix operators for expressions: `# "pass_trig" ∧ ptScaled ≥ litN 25` is
-- `andB (# "pass_trig") (ge ptScaled (litN 25))`. They are pattern synonyms, so
-- they build and match the constructors of `Expr`, and nothing else changes.
--
-- To open beside `HEP.DSL.Analysis`. `HEP` does not export it, as the names are
-- also the standard library's: a file that needs both sets takes the ones it
-- uses (`using`), or renames them.
--
-- From tightest to loosest: `#`, `*`, `+`, comparisons, `¬`, `∧`, `∨`. All bind
-- tighter than what goes around expressions: `_≔_⨾_`, `_∷ᵉ_`, `_∥_`, `_≡_`.
module HEP.DSL.Notation where

open import HEP.DSL.Expr using (add; mul; ge; eqN; andB; orB; notB)

infixl 9   _*_
infixl 8   _+_
infix  7   _≥_ _≤_ _>_ _<_ _==_
infixr 6.5 ¬_
infixr 6   _∧_
infixr 5.5 _∨_

pattern _*_ a b = mul a b
pattern _+_ a b = add a b

pattern _≥_ a b  = ge a b
pattern _≤_ a b  = ge b a
pattern _==_ a b = eqN a b
-- Right over ℚ. In a kernel `ge` is false if either side is NaN, so these two
-- are then true.
pattern _>_ a b  = notB (ge b a)
pattern _<_ a b  = notB (ge a b)

pattern ¬_ a    = notB a
pattern _∧_ a b = andB a b
pattern _∨_ a b = orB a b

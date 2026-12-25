{-# OPTIONS --without-K --safe #-}

-- Outputs `(N , φ)` of small analyses on concrete events: a loss and its
-- gradient, two entries of one event in a bin, two axes, the cutflow row as a
-- written output, and what the syntax and `compile` refuse. (`meaning` is
-- opaque, so a run is computed after unfolding it.)
module OutputTests where

open import Data.Bool.Base using (true; false)
open import Data.List.Base using (List; []; _∷_; concatMap; head)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.Maybe.Base using (just; nothing)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; _*_; _-_)
open import Data.String.Base using (String)
open import Data.Sum.Base using (inj₁)
open import Data.Vec.Base using (Vec; []; _∷_) renaming (head to headᵛ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import HEP.Category.Fold using (mkMoments)
open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Output
open import HEP.DSL.Sites using (cutSites)
open import HEP.DSL.Expr using (showExpr)
open import HEP.DSL.Notation using (_∧_; _≥_)
open import HEP.Examples.Toy
open import HEP.Backend.Check
open import HEP.MLIR.Compile
open import HEP.Semantics.Run
open import HEP.Semantics.Written
open import HEP.Semantics.Specification
open import HEP.Semantics.Meaning using (meaning)
open import HEP.Semantics.Meaning.Output

private
  q : ℕ → ℚ
  q = fromℕℚ

  -- Two events of weights 2 and 3, one from each sample ("is_barrel" says
  -- which).
  some : List (Event Toy)
  some = toyEvent 2 1 3 true true ∷ toyEvent 3 2 4 true false ∷ []

------------------------------------------------------------------------
-- A loss and its gradient, in one run
------------------------------------------------------------------------

-- The loss `∫ s² dq − 2 ∫ s dp` of a guess `s x = a + b·x` at the density of
-- `p` against `q`, and its derivatives in `a` and `b`. `isP` says which sample
-- an event is from, and `(a , b)` are inputs of the run.
Values : Fields
Values = ("x" , num) ∷ ("isP" , bool) ∷ []

lossʷ : Written Values
lossʷ = written {inputs = ("a" , num) ∷ ("b" , num) ∷ []} {sums = ks} {keeps = ks} inOne
  (  "loss" ≔ mul w (ite isP (mul (lit (negD 2 0)) s) (mul s s))
   ⨾ "da"   ≔ mul w (ite isP (lit (negD 2 0)) (mul (litN 2) s))
   ⨾ "db"   ≔ mul w (mul x (ite isP (lit (negD 2 0)) (mul (litN 2) s))) ⨾ done)
  ("loss" ≔ col here ⨾ "da" ≔ col (there here) ⨾ "db" ≔ col (there (there here)) ⨾ done)
  where
    ks  = "loss" ∷ "da" ∷ "db" ∷ []
    w   = col here
    x   = col (there here)
    isP = col (there (there here))
    a   = col (there (there (there here)))
    b   = col (there (there (there (there here))))
    s   = add a (mul b x)

-- After a cut.
fit : Analysis Toy
fit = guard (# "pass_trig")
        (keepAs "loss" (foldᵒ lossʷ) ("x" ≔ # "pt" ⨾ "isP" ≔ # "is_barrel" ⨾ done))

private
  lossAt : ℕ → ℕ → Vec ℚ 3
  lossAt a b = observed nominal fit "loss" lossʷ (q a ∷ q b ∷ []) some 0

opaque
  unfolding meaning

  -- s = 1 + x: −2·2·2 + 3·3², −2·2·2 + 3·2·3 for `a`, and with `x` for `b`.
  _ : lossAt 1 1 ≡ q 19 ∷ q 14 ∷ q 32 ∷ []
  _ = refl

  -- The loss is quadratic in (a , b), so a central difference is the gradient.
  _ : headᵛ (lossAt 2 1) - headᵛ (lossAt 0 1) ≡ q 2 * q 14
  _ = refl

  _ : headᵛ (lossAt 1 2) - headᵛ (lossAt 1 0) ≡ q 2 * q 32
  _ = refl

------------------------------------------------------------------------
-- Two entries of one event in a bin
------------------------------------------------------------------------

private
  twice : Analysis Toy
  twice = ptH ∥ ptH

  one-event : List (Event Toy)
  one-event = toyEvent 3 2 4 true false ∷ []

opaque
  unfolding meaning

  -- They are added before they are squared: (3 + 3)², not 3² + 3².
  _ : binContent nominal twice "pt" 0 one-event ≡ mkMoments (q 6) (q 36) (q 12)
  _ = refl

  _ : run (output (histʷ ptAxis) [])
        (λ e → concatMap (valuesAt "pt") (meaningEvent nominal twice e)) one-event 0
      ≡ q 6 ∷ q 36 ∷ q 12 ∷ []
  _ = histogram-written "pt" ptAxis 0 nominal twice one-event
        (((λ _ → refl) ∷ (λ _ → refl) ∷ []) ∷ [])

  -- The same output, written by a user: values under one name pool.
  _ : observed nominal
        (keepAs "v" (foldᵒ (histʷ ptAxis)) ("x" ≔ # "pt" ⨾ done)
          ∥ keepAs "v" (foldᵒ (histʷ ptAxis)) ("x" ≔ # "pt" ⨾ done))
        "v" (histʷ ptAxis) [] one-event 0
      ≡ q 6 ∷ q 36 ∷ q 12 ∷ []
  _ = refl

------------------------------------------------------------------------
-- Two axes
------------------------------------------------------------------------

private
  Point2 : Fields
  Point2 = ("x" , num) ∷ ("z" , num) ∷ []

  planeʷ : Written Point2
  planeʷ = written {inputs = []} {sums = "y" ∷ []} {keeps = "sumw" ∷ "sumw2" ∷ []}
    (inBins ptAxis (col here) ×ᶜ inBins nJetsAxis (col (there here)))
    ("y" ≔ col here ⨾ done)
    ("sumw" ≔ col here ⨾ "sumw2" ≔ mul (col here) (col here) ⨾ done)

  plane : Analysis Toy
  plane = keepAs "xy" (foldᵒ planeʷ) ("x" ≔ # "pt" ⨾ "z" ≔ # "njets" ⨾ done)

opaque
  unfolding meaning

  -- Cell (0 , 4) of 30 × 10.
  _ : observed nominal plane "xy" planeʷ [] some 4 ≡ q 3 ∷ q 9 ∷ []
  _ = refl

------------------------------------------------------------------------
-- A cutflow row
------------------------------------------------------------------------

private
  signal : Key
  signal = "signal" , showExpr (# "pass_trig" ∧ ptScaled ≥ litN 25)

opaque
  unfolding meaning

  _ : run (output tallyʷ [])
        (λ e → concatMap (tickedAt signal) (meaningEvent nominal demoAnalysis e)) demoEvents 0
      ≡ quad (rowContent nominal demoAnalysis signal demoEvents)
  _ = tally-written signal nominal demoAnalysis demoEvents

  _ : quad (rowContent nominal demoAnalysis signal demoEvents) ≡ q 4 ∷ q 4 ∷ q 4 ∷ q 4 ∷ []
  _ = refl

------------------------------------------------------------------------
-- What is refused
------------------------------------------------------------------------

-- Kernels cannot compute a written output yet.
_ : compile nothing "k" fit ≡ inj₁ (notLowered "loss" ∷ [])
_ = refl

-- `end` must send zero sums to zero, for every input: not a constant added, and
-- not an input alone.
_ : wellFormed {ys = Values} 1 inOne
      ("n" ≔ litN {Γ = []} 1 ⨾ done)
      ("n" ≔ add (col (here {n = "n"} {c = val num} {Γ = []})) (litN 1) ⨾ done)
    ≡ false
_ = refl

_ : wellFormed {ys = Values} 1 inOne
      ("n" ≔ litN {Γ = []} 1 ⨾ done)
      ("n" ≔ col (there {d = "n" ∶ num} (here {n = "a"} {c = val num} {Γ = []})) ⨾ done)
    ≡ false
_ = refl

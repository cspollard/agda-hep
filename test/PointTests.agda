{-# OPTIONS --without-K --safe #-}

-- Points of parameter space: up and down on one parameter, two parameters at
-- once, agreement on the parameters mentioned, and setting 0.
module PointTests where

open import Data.Bool.Base using (true; false)
open import Data.Integer.Base using (0ℤ; +_)
open import Data.List.Base using ([]; _∷_; _++_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import HEP
open import HEP.DSL.Point using (agree) renaming (value to setting)
open import HEP.Semantics.Unused using (evalExpr-agree)

jer : Param
jer = param "jer"

e40 : Event Toy
e40 = toyEvent 1 40 2 true true

------------------------------------------------------------------------
-- Points
------------------------------------------------------------------------

both : Point
both = jes at up ++ jer at up

_ : setting nominal jes ≡ 0ℤ
_ = refl

_ : setting both jer ≡ up
_ = refl

-- The first entry wins.
_ : setting (jes at down ++ jes at up) jes ≡ down
_ = refl

------------------------------------------------------------------------
-- Up and down on one parameter
------------------------------------------------------------------------

updown : Expr Toy num
updown = varied± jes (# "pt") (mul (# "pt") (litN 2)) (mul (# "pt") (lit (dec 5 1)))

_ : evalExpr nominal (row e40) updown ≡ fromℕℚ 40
_ = refl

_ : evalExpr (jes at up) (row e40) updown ≡ fromℕℚ 80
_ = refl

_ : evalExpr (jes at down) (row e40) updown ≡ fromℕℚ 20
_ = refl

-- A setting that no `varied` handles is nominal.
_ : evalExpr (jes at + 2) (row e40) updown ≡ fromℕℚ 40
_ = refl

udHist : Analysis Toy
udHist = hist1D "x" ptAxis updown

_ : defaultPoints udHist ≡ (jes at up) ∷ (jes at down) ∷ []
_ = refl

_ : nVarSlots (planOf udHist) ≡ 3
_ = refl

_ : showExpr (varied jes down (#_ {Toy} "pt") (litN 0)) ≡ "vary[jes = -1](pt -> 0.0)"
_ = refl

------------------------------------------------------------------------
-- A point that shifts two parameters: both apply
------------------------------------------------------------------------

two : Analysis Toy
two = hist1D "x" ptAxis
  (mul (varied jes up (# "pt") (mul (# "pt") (litN 2)))
       (varied jer up (litN 1) (litN 3)))

_ : evalUnder (both ∷ []) two e40
  ≡ mkFill "x" nominal ptAxis (fromℕℚ 40) (fromℕℚ 1)
  ∷ mkFill "x" both ptAxis (fromℕℚ 240) (fromℕℚ 1)
  ∷ []
_ = refl

-- By default each is shifted alone.
_ : evalEvent two e40
  ≡ mkFill "x" nominal ptAxis (fromℕℚ 40) (fromℕℚ 1)
  ∷ mkFill "x" (jes at up) ptAxis (fromℕℚ 80) (fromℕℚ 1)
  ∷ mkFill "x" (jer at up) ptAxis (fromℕℚ 120) (fromℕℚ 1)
  ∷ []
_ = refl

------------------------------------------------------------------------
-- Points that agree on the parameters mentioned
------------------------------------------------------------------------

-- `ptScaled` mentions only `jes`, so `jer` does not matter, whatever the event.
_ : ∀ r → evalExpr (jes at up) r ptScaled ≡ evalExpr both r ptScaled
_ = λ r → evalExpr-agree (jes at up) both r ptScaled (agree λ { (here refl) → refl })

------------------------------------------------------------------------
-- Setting 0 is never a shift
------------------------------------------------------------------------

zeroed : Expr Toy num
zeroed = varied jes 0ℤ (# "pt") (litN 0)

_ : evalExpr nominal (row e40) zeroed ≡ fromℕℚ 40
_ = refl

_ : evalExpr (jes at 0ℤ) (row e40) zeroed ≡ fromℕℚ 40
_ = refl

_ : evalExpr (jes at up) (row e40) zeroed ≡ fromℕℚ 40
_ = refl

_ : variations (hist1D "x" ptAxis zeroed) ≡ []
_ = refl

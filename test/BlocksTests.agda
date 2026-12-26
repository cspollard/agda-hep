{-# OPTIONS --without-K --safe #-}

-- Declarations of integrals and their covariances (`HEP.DSL.Blocks`) on concrete
-- events: the statistics that a run keeps for them.
module BlocksTests where

open import Data.Bool.Base using (true)
open import Data.List.Base using (List; []; _∷_; [_]; map)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import HEP.Category.Fold using (sumw; sumw2)
open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Blocks
open import HEP.DSL.Expr using (col)
open import HEP.DSL.Output using (inOne; inBins; Observable)
open import HEP.Backend.Declared
open import HEP.Examples.Toy
open import HEP.Semantics.Blocks
open import HEP.Semantics.Meaning using (meaning)
open import HEP.Semantics.Run using (run)
open import HEP.Semantics.Specification using (binContent)
open import HEP.Stats.Finite using (finite)
open import HEP.Stats.Measures using (module Measures)
open import HEP.Stats.Approximation finite using (statistics; output; ℚ^)
open import HEP.Stats.Blocks finite

private
  module 𝔽 = Measures finite

  -- There is no Gaussian on finite measures. Only the statistics are looked at.
  ⟦_⟧ = families (λ n x C → 𝔽.ret x) (λ n x C → 𝔽.∫-ret x _)

  kept-by-run : ∀ {Γ inputs} → Analysis Γ → (D : Declaration Family inputs) → ORow inputs
              → List (Event Γ) → _
  kept-by-run a D θ = run (output (declared θ D) (approximation ⟦_⟧ D)) (kept a D)

  q : ℕ → ℚ
  q = fromℕℚ

  two : Axis
  two = axis 2 0 100

  -- `jes` moves the first event, of weight 2, from the first bin to the second.
  a : Analysis Toy
  a = hist1D "pt" two ptScaled

  events : List (Event Toy)
  events = toyEvent 2 45 1 true true ∷ toyEvent 3 60 1 true true ∷ []

  shifted : Integrals []
  shifted = bins (jes at up) "pt" two

  nom : Integrals []
  nom = bins nominal "pt" two

opaque
  unfolding meaning

  -- One block: the four yields, and their full covariance. The bins at nominal
  -- are correlated with those at the shift, as they share events.
  _ : kept-by-run a [ correlated (nom ∷ shifted ∷ []) ] [] events
    ≡ ((2 , (q 2 ∷ q 3 ∷ q 0 ∷ q 5 ∷ [])
          , (q 4 ∷ q 0 ∷ q 0 ∷ q 4  ∷ [])
          ∷ (q 0 ∷ q 9 ∷ q 0 ∷ q 9  ∷ [])
          ∷ (q 0 ∷ q 0 ∷ q 0 ∷ q 0  ∷ [])
          ∷ (q 4 ∷ q 9 ∷ q 0 ∷ q 13 ∷ []) ∷ [])
      , [])
  _ = refl

  -- A block for each point: the elements between them are not there.
  _ : kept-by-run a (correlated [ nom ] ∷ correlated [ shifted ] ∷ []) [] events
    ≡ ( (2 , (q 2 ∷ q 3 ∷ []) , ((q 4 ∷ q 0 ∷ []) ∷ (q 0 ∷ q 9  ∷ []) ∷ []))
      , (2 , (q 0 ∷ q 5 ∷ []) , ((q 0 ∷ q 0 ∷ []) ∷ (q 0 ∷ q 13 ∷ []) ∷ []))
      , [])
  _ = refl

  -- Four Gaussians on the line, which is what is meant without a declaration.
  _ : kept-by-run a (standard a) [] events
    ≡ ( ( (2 , (q 2 ∷ []) , (q 4  ∷ []) ∷ [])
        , (2 , (q 3 ∷ []) , (q 9  ∷ []) ∷ [])
        , (2 , (q 0 ∷ []) , (q 0  ∷ []) ∷ [])
        , (2 , (q 5 ∷ []) , (q 13 ∷ []) ∷ []) , [])
      , [])
  _ = refl

  -- They are the bins of the specification.
  _ : map (λ (u , b) → let m = binContent u a "pt" b events in sumw m , sumw2 m)
        ((nominal , 0) ∷ (nominal , 1) ∷ (jes at up , 0) ∷ (jes at up , 1) ∷ [])
    ≡ (q 2 , q 4) ∷ (q 3 , q 9) ∷ (q 0 , q 0) ∷ (q 5 , q 13) ∷ []
  _ = refl

  -- Estimates alone, and beside them the total yield with its variance.
  _ : kept-by-run a
        (exact [ nom ] ∷ correlated
          [ record { pt = nominal ; name = "pt" ; ys = Observable ; cells = inOne
                   ; integrand = "all" ≔ litN 1 ⨾ done } ] ∷ []) [] events
    ≡ ((q 2 ∷ q 3 ∷ []) , (2 , (q 5 ∷ []) , (q 13 ∷ []) ∷ []) , [])
  _ = refl

-- A name that no leaf keeps, and an axis without bins.
_ : declarationProblems a [ correlated (nom ∷ shifted ∷ []) ] ≡ []
_ = refl

_ : declarationProblems a
      (correlated [ nom ] ∷ exact (bins {[]} nominal "eta" two ∷ bins nominal "pt" (axis 0 0 1) ∷ []) ∷ [])
    ≡ notKept "eta" ∷ noCells "pt" ∷ []
_ = refl

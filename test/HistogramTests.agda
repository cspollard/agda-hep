{-# OPTIONS --without-K --safe #-}

-- A histogram of several bins, filled from either arm of a branch under a cut:
-- each event fills it at most once, so on data its contents are counts
-- (`HEP.Stats.Histogram`).
module HistogramTests where

open import Data.Bool.Base using (true; false; not; if_then_else_)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.List.Base using (List; []; _∷_; _++_; map; mapMaybe; concatMap; head)
open import Data.Maybe.Base using (just; nothing; maybe′)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 1ℚ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; cong₂)

open import HEP.Backend.FillsOnce using (fillsOnceAt)
open import HEP.Category.Fold using (sumw)
open import HEP.DSL.Analysis
open import HEP.DSL.Types
open import HEP.Examples.Toy using (Toy; ptAxis)
open import HEP.Semantics.Dependence using (fillsAt)
open import HEP.Semantics.Expr using (evalExpr)
open import HEP.Semantics.Meaning
open import HEP.Semantics.Meaning.Integrand using (integrand; binΣw)
open import HEP.Semantics.Meaning.Lands
open import HEP.Semantics.Output using (Record; filled; ticked; fills; FillRecord)
open import HEP.Semantics.Specification using (binContent)
open import HEP.Stats.Measures using (Measures)
open import HEP.Stats.Poisson using (Processes; module Poisson)
import HEP.Stats.Histogram as Histogram

private
  cut : Expr Toy bool
  cut = ge (# "pt") (litN 25)

  barrel endcap a : Analysis Toy
  barrel = hist1D "pt" ptAxis (# "pt")
  endcap = hist1D "pt" ptAxis (mul (# "pt") (lit (dec 125 2)))
  a      = guard cut (branch (# "is_barrel") barrel endcap)

  once : fillsOnceAt "pt" a ≡ true
  once = refl

  -- No scale factors: whichever arm is taken, the fill has weight 1.
  unweighted : ∀ r → fillWeight nothing a "pt" r ≡ 1ℚ
  unweighted r@(_ ∷ _ ∷ _ ∷ br ∷ []) =
    trans (cong weigh (trans (meaning-keep nothing cut _ w r)
             (cong (when′ cut)
               (trans (meaning-∥ nothing _ _ w r)
                 (cong₂ _++_ (meaning-leaf nothing _ w r)
                   (trans (meaning-∥ nothing _ _ w r)
                     (cong₂ _++_ (arm (# "is_barrel") (meaning-leaf nothing _ w r))
                                 (arm (notB (# "is_barrel")) (meaning-leaf nothing _ w r)))))))))
          (cases (evalExpr nothing r cut) br _ _ _)
    where
      w = [] , 1ℚ
      when′ : Expr Toy bool → List Record → List Record
      when′ c ρs = if evalExpr nothing r c then ρs else []
      weigh : List Record → ℚ
      weigh ρs = maybe′ FillRecord.fillWgt 1ℚ
                   (head (fillsAt "pt" (concatMap (fills nothing) ρs)))
      arm : ∀ c {b ρs} → meaning nothing b w r ≡ ρs
          → meaning nothing (guard c b) w r ≡ when′ c ρs
      arm c q = trans (meaning-keep nothing c _ w r) (cong (when′ c) q)
      fill : ℚ → Record
      fill v = filled [] "pt" ptAxis v 1ℚ
      -- The cutflow tick of the branch, then the fill of one arm.
      cases : ∀ c y n v v′
            → weigh (if c then ticked [] n y 1ℚ
                               ∷ (if y then fill v ∷ [] else [])
                               ++ (if not y then fill v′ ∷ [] else [])
                          else []) ≡ 1ℚ
      cases false _     _ _ _ = refl
      cases true  true  _ _ _ = refl
      cases true  false _ _ _ = refl

  -- Where a barrel and an endcap event of the same `pt` land, out of 30 bins.
  at35 : (br : _) → Row Toy
  at35 br = fromℕℚ 35 ∷ fromℕℚ 2 ∷ true ∷ br ∷ []

  opaque
    unfolding meaning

    _ : landing nothing a "pt" 30 (at35 true) ≡ just (suc (suc (suc zero)))
    _ = refl

    _ : landing nothing a "pt" 30 (at35 false) ≡ just (suc (suc (suc (suc zero))))
    _ = refl

    _ : integrand (binΣw "pt" 4) nothing a (at35 false) ≡ 1ℚ
    _ = refl

-- On data, every bin of this histogram is a count.
module _ {ℓ} (𝕄 : Measures ℓ) (ℙ : Processes 𝕄) where
  open Histogram 𝕄 ℙ using (data-counts)
  open Poisson 𝕄 ℙ using (count)

  _ : ∀ (b : Fin 30) rs
    → sumw (binContent nothing a "pt" (toℕ b) (map (mkEvent 1ℚ) rs))
      ≡ fromℕℚ (count b (mapMaybe (landing nothing a "pt" 30) rs))
  _ = data-counts a "pt" once nothing unweighted

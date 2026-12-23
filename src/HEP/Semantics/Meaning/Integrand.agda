{-# OPTIONS --without-K --safe #-}

-- A bin's `Σw` and `Σwx` are sums over events of weight times an integrand, for
-- every analysis: one run of the DSL is a sum over the sample, so on a weighted
-- sample it estimates that integrand's integral.
module HEP.Semantics.Meaning.Integrand where

open import Data.List.Base using (List; []; _∷_; [_])
open import Data.Nat.Base using (ℕ)
open import Data.Rational.Base using (ℚ; 1ℚ; _+_; _*_)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)

open import HEP.Category.Fold using (BinMoments; sumw; sumwx)
open import HEP.Core.Reducer using (Reducer; momentsR; sumℚ; endBin; module Reduce)
open import HEP.Core.Elaborate using (elaborate)
open import HEP.Core.Program using (module Moments)
open import HEP.DSL.Types
open import HEP.DSL.Analysis using (Analysis)
open import HEP.DSL.Variations using (Universe)
open import HEP.Semantics.Specification using (binContent; binTotal; meaningEvent)
open import HEP.Category.CMon using (⟦_⟧ʰ)
open import HEP.Semantics.Meaning.Core using (binState-content)
open import HEP.Semantics.PerEvent using (reweight; binState-reweight)

open Reduce sumℚ public using () renaming (reduce to total)

private
  variable
    Γ : Schema

  -- The bin of one event of weight 1.
  unit : Universe → Analysis Γ → String → ℕ → Row Γ → BinMoments ℚ
  unit u a h b r = binContent u a h b [ mkEvent 1ℚ r ]

  -- The bin of one event is its weight acting on that of weight 1.
  one-event : ∀ u (a : Analysis Γ) h b (e : Event Γ)
            → binContent u a h b [ e ]
              ≡ Reducer.act momentsR (weight e) (unit u a h b (row e))
  one-event u a h b e =
    trans (cong (λ w → binContent u a h b [ mkEvent w (row e) ])
                (sym (ℚP.*-identityʳ (weight e))))
      (trans (sym (binState-content a u h b (reweight (weight e) one ∷ [])))
        (trans (binState-reweight h b u (elaborate a) (weight e) (one ∷ []))
               (cong (Reducer.act momentsR (weight e))
                     (binState-content a u h b (one ∷ [])))))
    where one = mkEvent 1ℚ (row e)

  -- The bin of a sample is that of its first event and that of the rest.
  cons : ∀ u (a : Analysis Γ) h b e es
       → binContent u a h b (e ∷ es)
         ≡ Reducer._∙_ momentsR (binContent u a h b [ e ]) (binContent u a h b es)
  cons u a h b e es =
    cong (λ x → Reducer._∙_ momentsR x (binContent u a h b es))
         (sym (Moments.identityʳ
                (endBin (⟦ binTotal h b ⟧ʰ (meaningEvent u a e)))))

  -- For a moment `m` that is linear in the weight.
  moment-sum
    : (m : BinMoments ℚ → ℚ)
    → (∀ x y → m (Reducer._∙_ momentsR x y) ≡ m x + m y)
    → m (Reducer.ε momentsR) ≡ Reducer.ε sumℚ
    → (∀ v x → m (Reducer.act momentsR v x) ≡ v * m x)
    → ∀ u (a : Analysis Γ) h b es
    → m (binContent u a h b es)
      ≡ total (λ e → weight e * m (unit u a h b (row e))) es
  moment-sum m m-∙ m-ε m-act u a h b []       = m-ε
  moment-sum m m-∙ m-ε m-act u a h b (e ∷ es) =
    trans (cong m (cons u a h b e es))
      (trans (m-∙ (binContent u a h b [ e ]) (binContent u a h b es))
        (cong₂ _+_
          (trans (cong m (one-event u a h b e))
                 (m-act (weight e) (unit u a h b (row e))))
          (moment-sum m m-∙ m-ε m-act u a h b es)))

-- What one event of weight 1 puts in the bin.
integrand : Universe → Analysis Γ → String → ℕ → Row Γ → ℚ
integrand u a h b r = sumw (unit u a h b r)

binContent-sum
  : ∀ u (a : Analysis Γ) h b es
  → sumw (binContent u a h b es)
    ≡ total (λ e → weight e * integrand u a h b (row e)) es
binContent-sum = moment-sum sumw (λ _ _ → refl) refl (λ _ _ → refl)

binContent-sumwx
  : ∀ u (a : Analysis Γ) h b es
  → sumwx (binContent u a h b es)
    ≡ total (λ e → weight e * sumwx (binContent u a h b [ mkEvent 1ℚ (row e) ])) es
binContent-sumwx = moment-sum sumwx (λ _ _ → refl) refl (λ _ _ → refl)

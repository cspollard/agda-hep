{-# OPTIONS --without-K --safe #-}

-- Where an event lands in a histogram. If it fills the histogram at most once
-- (`fillsOnceAt`), it gives at most one bin, and what it adds to a bin is the
-- weight of that fill or nothing. This is what a Poisson likelihood asks of an
-- analysis (`HEP.Stats.Histogram`).
module HEP.Semantics.Meaning.Lands where

open import Data.Bool.Base using (true; false; if_then_else_)
open import Data.Fin.Base using (Fin; toℕ; fromℕ<)
open import Data.Fin.Properties using (_≟_; toℕ<n; toℕ-fromℕ<; toℕ-injective)
open import Data.List.Base using (List; []; _∷_; concatMap; head; length)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′; _>>=_)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; s≤s; _≡ᵇ_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_,_)
open import Data.Empty using (⊥-elim)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable.Core using (does; yes; no)

open import HEP.Backend.FillsOnce using (fillsOnceAt)
open import HEP.DSL.Analysis using (Analysis)
open import HEP.DSL.Dependence using (sameHist)
open import HEP.DSL.Types
open import HEP.DSL.Variations using (Universe)
open import HEP.Semantics.Dependence using (fillsAt)
open import HEP.Semantics.Meaning using (meaning)
open import HEP.Semantics.Meaning.Eval using (embeds)
open import HEP.Semantics.Meaning.Integrand using (total; integrand; binΣw)
open import HEP.Semantics.Output using (Record; filled; ticked; FillRecord; mkFill; fills; binOf; at)
open import HEP.Semantics.PerEvent using (fillsOnceAt-once)
open FillRecord using (fillAxis; value; fillWgt)

private variable
  Γ : Schema

-- The fills of the histogram at path `h` by an event of weight 1.
hits : Universe → Analysis Γ → String → Row Γ → List FillRecord
hits u a h r = fillsAt h (concatMap (fills u) (meaning u a ([] , 1ℚ) r))

within : ∀ n → ℕ → Maybe (Fin n)
within n i with i ℕP.<? n
... | yes i<n = just (fromℕ< i<n)
... | no  _   = nothing

-- The bin of the first fill, among the first `n` bins.
landing : Universe → Analysis Γ → String → ∀ n → Row Γ → Maybe (Fin n)
landing u a h n r = head (hits u a h r) >>= λ f → within n (binOf (fillAxis f) (value f))

-- Its weight: the product of the scale factors on the way to it.
fillWeight : Universe → Analysis Γ → String → Row Γ → ℚ
fillWeight u a h r = maybe′ fillWgt 1ℚ (head (hits u a h r))

isAt : ∀ {n} → Fin n → Maybe (Fin n) → ℚ
isAt b nothing  = 0ℚ
isAt b (just i) = if does (b ≟ i) then 1ℚ else 0ℚ

private
  eqb-refl : ∀ m → (m ≡ᵇ m) ≡ true
  eqb-refl zero    = refl
  eqb-refl (suc m) = eqb-refl m

  eqb-≢ : ∀ m n → m ≢ n → (m ≡ᵇ n) ≡ false
  eqb-≢ zero    zero    q = ⊥-elim (q refl)
  eqb-≢ zero    (suc n) _ = refl
  eqb-≢ (suc m) zero    _ = refl
  eqb-≢ (suc m) (suc n) q = eqb-≢ m n (λ e → q (cong suc e))

  -- What a fill in bin `k` with weight `w` adds to bin `b`.
  adds : ℕ → ℕ → ℚ → ℚ
  adds b k w = if k ≡ᵇ b then w * 1ℚ else 0ℚ

  share : ℕ → FillRecord → ℚ
  share b f = adds b (binOf (fillAxis f) (value f)) (fillWgt f)

  -- A bin's total over records is a total over the fills of its histogram.
  over-fills : ∀ u h b (ρs : List Record)
             → total (binΣw h b) ρs
               ≡ total (share b) (fillsAt h (concatMap (fills u) ρs))
  over-fills u h b []                        = refl
  over-fills u h b (ticked _ _ _ _ ∷ ρs)     =
    trans (ℚP.+-identityˡ _) (over-fills u h b ρs)
  over-fills u h b (filled p n x v w ∷ ρs) with sameHist (joinPath (at p) n) h
  ... | false = trans (ℚP.+-identityˡ _) (over-fills u h b ρs)
  ... | true with binOf x v ≡ᵇ b
  ...   | true  = cong (w * 1ℚ +_) (over-fills u h b ρs)
  ...   | false = cong (0ℚ +_) (over-fills u h b ρs)

  one-fill : ∀ {n} (b : Fin n) k w
           → adds (toℕ b) k w + 0ℚ ≡ w * isAt b (within n k)
  one-fill {n} b k w with k ℕP.<? n
  ... | no k≮n =
    trans (cong (λ c → (if c then w * 1ℚ else 0ℚ) + 0ℚ)
                (eqb-≢ k (toℕ b) (λ e → k≮n (subst (λ m → suc m ≤ n) (sym e) (toℕ<n b)))))
          (sym (ℚP.*-zeroʳ w))
  ... | yes k<n with b ≟ fromℕ< k<n
  ...   | yes refl =
    trans (ℚP.+-identityʳ _)
      (cong (λ c → if c then w * 1ℚ else 0ℚ)
            (trans (cong (k ≡ᵇ_) (toℕ-fromℕ< k<n)) (eqb-refl k)))
  ...   | no b≢ =
    trans (cong (λ c → (if c then w * 1ℚ else 0ℚ) + 0ℚ)
                (eqb-≢ k (toℕ b) (λ e → b≢ (toℕ-injective
                  (trans (sym e) (sym (toℕ-fromℕ< k<n)))))))
          (sym (ℚP.*-zeroʳ w))

  at-most-one : ∀ {n} (b : Fin n) (fs : List FillRecord) → length fs ≤ 1
              → total (share (toℕ b)) fs
                ≡ maybe′ fillWgt 1ℚ (head fs)
                  * isAt b (head fs >>= λ f → within n (binOf (fillAxis f) (value f)))
  at-most-one b []           _       = refl
  at-most-one b (f ∷ [])     _       =
    one-fill b (binOf (fillAxis f) (value f)) (fillWgt f)
  at-most-one b (_ ∷ _ ∷ _)  (s≤s ())

integrand-lands
  : ∀ (a : Analysis Γ) h → fillsOnceAt h a ≡ true → ∀ u {n} (b : Fin n) r
  → integrand (binΣw h (toℕ b)) u a r
    ≡ fillWeight u a h r * isAt b (landing u a h n r)
integrand-lands a h once u b r =
  trans (over-fills u h (toℕ b) (meaning u a ([] , 1ℚ) r))
    (at-most-one b (hits u a h r)
      (subst (λ fs → length (fillsAt h fs) ≤ 1) (embeds a u [] 1ℚ r)
             (fillsOnceAt-once h a once u (mkEvent 1ℚ r))))

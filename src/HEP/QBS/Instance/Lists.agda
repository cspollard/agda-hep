{-# OPTIONS --without-K --safe --lossy-unification #-}

-- Sequences. `Exp μ` of `Processes` is on lists, those of `qbs` are `ListQ`: `seqH` reads a sequence of entries
-- `Maybe X` as a list, and gives `nothing` if one entry does. With it:
--   * `seq-prod`: the product of a test over a sequence is its product over the list, and 0 at `nothing`;
--   * `seq-select`: dropping entries by `part` after `mapL` of `split k` is `mapMaybe k` on the list.
open import QBS.Classical using (LEM₁; lemOf)

module HEP.QBS.Instance.Lists (lem₁ : LEM₁) where

open import Level using (Lift; lift; lower) renaming (suc to lsuc; zero to lzero)
open import Data.List.Base using (List; []; _∷_; mapMaybe)
open import Data.Maybe.Base as Maybe using (Maybe; just; nothing; maybe′; zipWith)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Polymorphic.Base using (tt)
open import Function.Bundles using (_⟨$⟩_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; trans) renaming (sym to ≡-sym)

open import QBS.Core
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Category
open import QBS.Limits using (_×Q_; 1Q)
open import QBS.Colimits using (_+Q_)
open import QBS.Complete using (copairΣ)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.FinProd using (module FinProd)
open import QBS.Continuous.ListQ using (module ListQ)
open import QBS.Continuous.ListSplit using (module ListSplit)

open import HEP.Stats.Measures using (Measures)
open import HEP.QBS.Instance.Discrete
open import HEP.QBS.Instance.Integral lem₁ hiding (refl; sym; trans)
open import HEP.QBS.Instance.Measures lem₁ using (measures)

open Weights (lemOf lem₁) using (WQ)
open OmegaSemiring (Lebesgue.A (lemOf lem₁)) using () renaming (refl to ≈-refl; trans to ≈-trans)
open FinProd lem₁ using (prodT)
open ListQ lem₁ using (Pow; ListQ; mapL; prodL)
open ListSplit lem₁ using (LL; part; consS; partⁿ)
open Measures measures using (∏)
open QBS
open Hom

private variable
  X Y : Set

------------------------------------------------------------------------
-- Reading a sequence
------------------------------------------------------------------------

cons? : Maybe X → Maybe (List X) → Maybe (List X)
cons? = zipWith _∷_

powSeq : ∀ n → Hom S (Pow (Ω X) n) (Ω (List X))
powSeq {X} zero = record
  { map = constₛ (lift (just []))
  ; map-random = λ _ → const-random (Ω (List X)) (lift (just [])) }
powSeq {X} (suc n) = mor₂ {A = Maybe X} {B = Pow (Ω X) n} {Y = Ω (List X)} λ mx →
  _∘H_ S {Pow (Ω X) n} {Ω (List X)} {Ω (List X)}
    (mor {A = Maybe (List X)} {Y = Ω (List X)} (λ l → lift (cons? mx l))) (powSeq n)

seqH : Hom S (ListQ (Ω X)) (Ω (List X))
seqH {X} = copairΣ S (λ n → Pow (Ω X) (lower n)) (λ n → powSeq {X} (lower n))

seqⁿ : ∀ n → ∣ Pow (Ω X) n ∣ → Maybe (List X)
seqⁿ n p = lower (map (powSeq n) ⟨$⟩ p)

seq : ∣ ListQ (Ω X) ∣ → Maybe (List X)
seq xs = lower (map seqH ⟨$⟩ xs)

------------------------------------------------------------------------
-- Products over a sequence
------------------------------------------------------------------------

private
  cons-prod : ∀ (g : X → W) mx ml v → v ≈ ext (∏ g) ml → ext g mx * v ≈ ext (∏ g) (cons? mx ml)
  cons-prod g nothing  ml       v e = zeroˡ v
  cons-prod g (just x) nothing  v e = ≈-trans (*-cong ≈-refl e) (zeroʳ (g x))
  cons-prod g (just x) (just l) v e = *-cong ≈-refl e

seq-prod : ∀ (g : X → W) (xs : ∣ ListQ (Ω X) ∣) → map (prodL {Ω X} (T g)) ⟨$⟩ xs ≈ ext (∏ g) (seq xs)
seq-prod {X} g (n , p) = go (lower n) p
  where
    go : ∀ n (p : ∣ Pow (Ω X) n ∣)
       → map (prodT n (λ _ → Ω X) (λ _ → T g)) ⟨$⟩ p ≈ ext (∏ g) (seqⁿ n p)
    go zero    p       = ≈-refl
    go (suc n) (x , p) = cons-prod g (lower x) (seqⁿ n p) _ (go n p)

------------------------------------------------------------------------
-- Selection
------------------------------------------------------------------------

-- to the left with what `k` makes of it, or to the right if it makes nothing
branch : Maybe Y → ∣ _+Q_ S (Ω Y) (1Q S) ∣
branch (just y) = inj₁ (lift (just y))
branch nothing  = inj₂ tt

split : (X → Maybe Y) → Maybe X → ∣ _+Q_ S (Ω Y) (1Q S) ∣
split k nothing  = inj₁ (lift nothing)
split k (just x) = branch (k x)

splitH : (X → Maybe Y) → Hom S (Ω X) (_+Q_ S (Ω Y) (1Q S))
splitH {X} {Y} k = mor {A = Maybe X} {Y = _+Q_ S (Ω Y) (1Q S)} (split k)

private
  pick : Maybe Y → List Y → List Y
  pick (just y) l = y ∷ l
  pick nothing  l = l

  mapMaybe-pick : ∀ (k : X → Maybe Y) x l → mapMaybe k (x ∷ l) ≡ pick (k x) (mapMaybe k l)
  mapMaybe-pick k x l with k x
  ... | just y  = refl
  ... | nothing = refl

  left : ∀ (z : ∣ _+Q_ S (Ω Y) (1Q S) ∣) (ps : ∣ LL (Ω Y) (1Q S) ∣) → Maybe (List Y)
  left z ps = seq (proj₁ (map (consS {Ω _} {1Q S}) ⟨$⟩ (z , ps)))

  branch-left : ∀ (r : Maybe Y) ps (ml : Maybe (List Y)) → seq (proj₁ ps) ≡ ml
              → left (branch r) ps ≡ Maybe.map (pick r) ml
  branch-left (just y) ps nothing  e = cong (cons? (just y)) e
  branch-left (just y) ps (just l) e = cong (cons? (just y)) e
  branch-left nothing  ps nothing  e = e
  branch-left nothing  ps (just l) e = e

  step : ∀ (k : X → Maybe Y) mx ml ps → seq (proj₁ ps) ≡ Maybe.map (mapMaybe k) ml
       → left (split k mx) ps ≡ Maybe.map (mapMaybe k) (cons? mx ml)
  step k nothing  ml       ps e = refl
  step k (just x) nothing  ps e = branch-left (k x) ps nothing e
  step k (just x) (just l) ps e =
    trans (branch-left (k x) ps (just (mapMaybe k l)) e) (cong just (≡-sym (mapMaybe-pick k x l)))

seq-select : ∀ (k : X → Maybe Y) (xs : ∣ ListQ (Ω X) ∣)
           → seq (proj₁ (map (part {Ω Y} {1Q S}) ⟨$⟩ (map (mapL (splitH k)) ⟨$⟩ xs)))
             ≡ Maybe.map (mapMaybe k) (seq xs)
seq-select {X} {Y} k (n , p) = go (lower n) p
  where
    go : ∀ n (p : ∣ Pow (Ω X) n ∣)
       → seq (proj₁ (map (part {Ω Y} {1Q S}) ⟨$⟩ (map (mapL (splitH k)) ⟨$⟩ (lift n , p))))
         ≡ Maybe.map (mapMaybe k) (seqⁿ n p)
    go zero    p       = refl
    go (suc n) (x , p) = step k (lower x) (seqⁿ n p) _ (go n p)

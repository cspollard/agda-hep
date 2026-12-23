{-# OPTIONS --without-K --safe --lossy-unification #-}

-- Plain sets as discrete quasi-Borel spaces, over the source of `qbs`: every function out of one is a morphism,
-- also with one more variable. (Belongs upstream, beside `DiscQ`.)
module HEP.QBS.Instance.Discrete where

open import Level using (Level; Lift; lift; lower) renaming (suc to lsuc; zero to lzero)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Product.Function.NonDependent.Setoid using (proj₁ₛ; proj₂ₛ)
open import Function.Bundles using (Func; _⟨$⟩_)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; cong)
import Relation.Binary.PropositionalEquality.Properties as ≡P

open import QBS.Core
open import QBS.Category
open import QBS.Limits using (_×Q_)
open import QBS.Category.Concrete using (DiscQ)
open import QBS.Continuous.Sample using (S)

open QBS
open Hom

private variable
  A : Set

Disc : Set → QBS S
Disc A = DiscQ S (≡P.setoid (Lift (lsuc lzero) A))

mor : ∀ {Y : QBS S} → (A → ∣ Y ∣) → Hom S (Disc A) Y
mor {A} {Y} f = record
  { map = record
      { to = λ x → f (lower x)
      ; cong = λ e → Setoid.reflexive (Carrier Y) (cong (λ z → f (lower z)) e) }
  ; map-random = λ (j , ij , a , h) →
      random-resp Y (λ r → Setoid.reflexive (Carrier Y) (cong (λ z → f (lower z)) (sym (h r))))
        (glue-random Y {j} ij (λ n → constₛ (f (lower (a n)))) (λ n → const-random Y _))
  }

mor₂ : ∀ {B Y : QBS S} → (A → Hom S B Y) → Hom S (_×Q_ S (Disc A) B) Y
mor₂ {A} {B} {Y} F = record
  { map = record
      { to = λ p → map (F (lower (proj₁ p))) ⟨$⟩ proj₂ p
      ; cong = λ {p} {q} (e , d) → Setoid.trans (Carrier Y)
          (Func.cong (map (F (lower (proj₁ p)))) d)
          (Setoid.reflexive (Carrier Y) (cong (λ z → map (F (lower z)) ⟨$⟩ proj₂ q) e)) }
  ; map-random = λ {γ} (m₁ , m₂) → let (j , ij , a , h) = m₁ in
      random-resp Y
        (λ r → Setoid.reflexive (Carrier Y)
                 (cong (λ z → map (F (lower z)) ⟨$⟩ proj₂ (γ ⟨$⟩ r)) (sym (h r))))
        (glue-random Y {j} ij (λ n → map (F (lower (a n))) ∘ₛ (proj₂ₛ ∘ₛ γ))
          (λ n → map-random (F (lower (a n))) m₂))
  }

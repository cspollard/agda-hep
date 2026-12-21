{-# OPTIONS --without-K --safe #-}

-- Direct bridge from `agda-reals`'s `OrderedHeytingField` (`deps/agda-reals`)
-- to `agda-jet`'s `Algebra.OrderedHeytingField` (`deps/agda-jet`).
--
-- Eliminates the structural gap between Pillar 2 (`agda-reals`) and
-- Pillar 3 (`agda-jet`), letting `Jet.Theorems` (`EE-Kt-isIRCSafe`,
-- `GenKt-isIRCSafe`) run directly over ANY `agda-reals` constructive field!
module HEP.Jet.FromReals where

open import Data.Product.Base using (proj₁)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Base using (case_of_)
open import Function.Bundles using (module Equivalence)
open import Relation.Binary.Core using (Rel)
open import Relation.Nullary.Negation.Core using (¬_)

import Data.Real.Abstract.Field.Bundles as R
import Algebra.OrderedHeytingField as J

toJetOHF
  : ∀ {c ℓ₁ ℓ₂ ℓ₃}
  → (F : R.OrderedHeytingField c ℓ₁ ℓ₂ ℓ₃)
  → J.OrderedHeytingField c ℓ₁ ℓ₂ ℓ₃ ℓ₃
toJetOHF F = record
  { heytingField          = heytingField
  ; _<_                   = _<_
  ; _≤_                   = _≤′_
  ; isOrderedHeytingField = record
      { isStrictPartialOrder = record
          { isEquivalence = isEquivalence
          ; irrefl        = irrefl
          ; trans         = <-trans
          ; <-resp-≈      = <-resp-≈
          }
      ; isPartialOrder = record
          { isPreorder = record
              { isEquivalence = isEquivalence
              ; reflexive     = λ x≈y y<x → irrefl (sym x≈y) y<x
              ; trans         = λ x≤y y≤z z<x →
                  case cotrans z<x _ of λ where
                    (inj₁ z<y) → y≤z z<y
                    (inj₂ y<x) → x≤y y<x
              }
          ; antisym = λ {i} {j} x≤y y≤x → proj₁ (#-tight i j) (λ x#y →
              case Equivalence.to #⇔<⊎> x#y of λ where
                (inj₁ x<y) → y≤x x<y
                (inj₂ y<x) → x≤y y<x)
          }
      ; <-cotrans  = cotrans
      ; #⇒<⊎>      = Equivalence.to #⇔<⊎>
      ; <⊎>⇒#      = Equivalence.from #⇔<⊎>
      ; ≤⇒≯        = λ p → p
      ; ≯⇒≤        = λ p → p
      ; +-monoˡ-<  = λ z x<y →
          <-respˡ-≈ (+-comm _ z) (<-respʳ-≈ (+-comm _ z) (+-mono-< z x<y))
      ; *-pos-<    = *-pos
      }
  }
  where
    open R.OrderedHeytingField F

    _≤′_ : Rel Carrier _
    x ≤′ y = ¬ (y < x)

{-# OPTIONS --without-K --safe #-}

-- Direct bridge from `agda-reals`'s `OrderedHeytingField` (`deps/agda-reals`)
-- to `agda-jet`'s `Algebra.OrderedHeytingField` (`deps/agda-jet`).
--
-- Eliminates the structural gap between Pillar 2 (`agda-reals`) and
-- Pillar 3 (`agda-jet`), letting `Jet.Theorems` (`EE-Kt-isIRCSafe`,
-- `GenKt-isIRCSafe`) run directly over ANY `agda-reals` constructive field!
module HEP.Jet.FromReals where

open import Algebra.Core using (Op₂)
open import Data.Product.Base using (proj₁)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Base using (case_of_)
open import Function.Bundles using (module Equivalence)
open import Relation.Binary.Core using (Rel)
open import Relation.Nullary.Negation.Core using (¬_)

import Data.Real.Abstract.Field.Bundles as R
import Data.Real.Abstract.Lattice.Structures as RL
import Data.Real.Abstract.Lattice.Properties as RLP
import Algebra.OrderedHeytingField as J
import Algebra.OrderedHeytingField.Min as JMin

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

-- Bridge an `agda-reals` pseudo-ordered lattice into `agda-jet`'s `HasMin`
-- record over `toJetOHF F`, enabling `Jet.Theorems` (`EE-Kt-isIRCSafe`,
-- `GenKt-isIRCSafe`) to run over any constructive real field with `min`.
toJetHasMin
  : ∀ {c ℓ₁ ℓ₂ ℓ₃}
  → (F : R.OrderedHeytingField c ℓ₁ ℓ₂ ℓ₃)
  → let open R.OrderedHeytingField F in
    ∀ {_⊔_ _⊓_ : Op₂ Carrier}
  → (L : RL.IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_)
  → JMin.HasMin (toJetOHF F)
toJetHasMin F {_⊔_} {_⊓_} L = record
  { min       = _⊓_
  ; min-cong  = ⊓-cong
  ; min≤ˡ     = x⊓y≤x
  ; min≤ʳ     = x⊓y≤y
  ; min-glb   = λ {z} {x} {y} → ⊓-glb {x} {y} {z}
  ; min-<-glb = λ {z} {x} {y} → ⊓-glb-< {x} {y} {z}
  }
  where
    open RL.IsPseudoOrderedLattice L
    open RLP L using (⊓-glb; ⊓-glb-<)

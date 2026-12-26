{-# OPTIONS --without-K --safe #-}

-- Disjointness and bounds of the slices allocated by `HEP.MLIR.Trial.Lower.Layout`:
--   * output buffer slices `[from o + v * span o, from o + v * span o + slotOutSize o)`
--     across all points `v < nVarSlots` and all slots `o ∈ allSlots`;
--   * `carried` tuple slices `[sums₀ o, sums₀ o + length (sums (what o)))`;
--   * `paired` buffer slices `[pairs₀ o, pairs₀ o + capOf a o)` and counters.
module HEP.MLIR.Trial.LayoutProps where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; length; foldr)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _⊔_; _<_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃)
open import Data.String.Base using (String)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂)

open import HEP.DSL.Types using (Axis; nBins; joinPath)
open import HEP.DSL.Analysis using (Analysis)
open import HEP.DSL.Output using (Written; inputs; sums; keeps; cells; histʷ; tallyʷ)
open import HEP.Backend.Accumulation using (Kindᵒ; binsᵏ; rowᵏ; foldᵏ; Way; carried; paired; way; valuesAtMost; counted)
open import HEP.Backend.Plan using (planOf; planHists; nVarSlots; nHistSlots; nBinSlots)
open import HEP.DSL.Sites using (cutSites)
open import HEP.Semantics.Written using (size)
open import HEP.MLIR.Trial.Lower using (Slot; Sizes; path; module Layout; module Kernel)

open Slot
open Sizes

------------------------------------------------------------------------
-- Disjoint intervals `[a, a+m)`
------------------------------------------------------------------------

Disjoint : (a m b n : ℕ) → Set
Disjoint a m b n = (a + m ≤ b) ⊎ (b + n ≤ a)

disjoint-sym : ∀ {a m b n} → Disjoint a m b n → Disjoint b n a m
disjoint-sym (inj₁ p) = inj₂ p
disjoint-sym (inj₂ p) = inj₁ p

disjoint-≢ : ∀ {a m b n k} → Disjoint a m b n → a ≤ k → k < a + m → b ≤ k → k < b + n → ⊥
disjoint-≢ (inj₁ p) _   k<am b≤k _    = ℕP.<-irrefl refl (ℕP.<-≤-trans k<am (ℕP.≤-trans p b≤k))
disjoint-≢ (inj₂ p) a≤k _    _   k<bn = ℕP.<-irrefl refl (ℕP.<-≤-trans k<bn (ℕP.≤-trans p a≤k))

private
  by-point : ∀ {b span v₁ v₂ r₁ m₁ r₂ m₂}
           → r₁ + m₁ ≤ span → r₂ + m₂ ≤ span → v₁ ≢ v₂
           → Disjoint (b + v₁ * span + r₁) m₁ (b + v₂ * span + r₂) m₂
  by-point {b} {span} {v₁} {v₂} {r₁} {m₁} {r₂} {m₂} le₁ le₂ ne with ℕP.<-cmp v₁ v₂
  ... | tri< lt _ _ = inj₁ (step lt)
    where
      step : v₁ < v₂ → b + v₁ * span + r₁ + m₁ ≤ b + v₂ * span + r₂
      step lt =
        ℕP.≤-trans (ℕP.≤-reflexive (ℕP.+-assoc (b + v₁ * span) r₁ m₁))
          (ℕP.≤-trans (ℕP.+-monoʳ-≤ (b + v₁ * span) le₁)
            (ℕP.≤-trans (ℕP.≤-reflexive (ℕP.+-assoc b (v₁ * span) span))
              (ℕP.≤-trans (ℕP.+-monoʳ-≤ b (subst (_≤ v₂ * span) (ℕP.+-comm span (v₁ * span)) (ℕP.*-monoˡ-≤ span lt)))
                          (ℕP.m≤m+n (b + v₂ * span) r₂))))
  ... | tri≈ _ eq _ = ⊥-elim (ne eq)
  ... | tri> _ _ gt = inj₂ (step gt)
    where
      step : v₂ < v₁ → b + v₂ * span + r₂ + m₂ ≤ b + v₁ * span + r₁
      step gt =
        ℕP.≤-trans (ℕP.≤-reflexive (ℕP.+-assoc (b + v₂ * span) r₂ m₂))
          (ℕP.≤-trans (ℕP.+-monoʳ-≤ (b + v₂ * span) le₂)
            (ℕP.≤-trans (ℕP.≤-reflexive (ℕP.+-assoc b (v₂ * span) span))
              (ℕP.≤-trans (ℕP.+-monoʳ-≤ b (subst (_≤ v₁ * span) (ℕP.+-comm span (v₂ * span)) (ℕP.*-monoˡ-≤ span gt)))
                          (ℕP.m≤m+n (b + v₁ * span) r₁))))

  shift-disjoint : ∀ k {a m b n} → Disjoint a m b n → Disjoint (k + a) m (k + b) n
  shift-disjoint k {a} {m} {b} {n} (inj₁ p) = inj₁ (subst (_≤ k + b) (sym (ℕP.+-assoc k a m)) (ℕP.+-monoʳ-≤ k p))
  shift-disjoint k {a} {m} {b} {n} (inj₂ p) = inj₂ (subst (_≤ k + a) (sym (ℕP.+-assoc k b n)) (ℕP.+-monoʳ-≤ k p))

  block-disjoint : ∀ {a m b n A} → a + m ≤ A → A ≤ b → Disjoint a m b n
  block-disjoint p q = inj₁ (ℕP.≤-trans p q)

  idx-disjoint : ∀ {i₁ i₂ m₁ m₂ S} → m₁ ≤ S → m₂ ≤ S → i₁ < i₂
               → i₁ * S + m₁ ≤ i₂ * S
  idx-disjoint {i₁} {i₂} {m₁} {m₂} {S} le₁ _ lt =
    ℕP.≤-trans (ℕP.+-monoʳ-≤ (i₁ * S) le₁)
      (subst (_≤ i₂ * S) (ℕP.+-comm S (i₁ * S)) (ℕP.*-monoˡ-≤ S lt))

  same-block-disj : ∀ {base span v₁ v₂ r₁ m₁ r₂ m₂}
                  → r₁ + m₁ ≤ span → r₂ + m₂ ≤ span
                  → (v₁ ≢ v₂) ⊎ Disjoint r₁ m₁ r₂ m₂
                  → Disjoint (base + r₁ + v₁ * span) m₁ (base + r₂ + v₂ * span) m₂
  same-block-disj {base} {span} {v₁} {v₂} {r₁} {m₁} {r₂} {m₂} le₁ le₂ d =
    subst₂ (λ x y → Disjoint x m₁ y m₂)
      (trans (ℕP.+-assoc base (v₁ * span) r₁)
             (trans (cong (base +_) (ℕP.+-comm (v₁ * span) r₁)) (sym (ℕP.+-assoc base r₁ (v₁ * span)))))
      (trans (ℕP.+-assoc base (v₂ * span) r₂)
             (trans (cong (base +_) (ℕP.+-comm (v₂ * span) r₂)) (sym (ℕP.+-assoc base r₂ (v₂ * span)))))
      (go d)
    where
      go : (v₁ ≢ v₂) ⊎ Disjoint r₁ m₁ r₂ m₂
         → Disjoint (base + v₁ * span + r₁) m₁ (base + v₂ * span + r₂) m₂
      go (inj₁ ne) = by-point {b = base} {span = span} {r₁ = r₁} {m₁ = m₁} {r₂ = r₂} {m₂ = m₂} le₁ le₂ ne
      go (inj₂ dj) with ℕP.<-cmp v₁ v₂
      ... | tri< lt _ _ = by-point {b = base} {span = span} {r₁ = r₁} {m₁ = m₁} {r₂ = r₂} {m₂ = m₂} le₁ le₂ (λ eq → ℕP.<-irrefl eq lt)
      ... | tri> _ _ gt = by-point {b = base} {span = span} {r₁ = r₁} {m₁ = m₁} {r₂ = r₂} {m₂ = m₂} le₁ le₂ (λ eq → ℕP.<-irrefl (sym eq) gt)
      ... | tri≈ _ eq _ rewrite eq = shift-disjoint (base + v₂ * span) dj

  bin-≤-fold : ∀ (xs : List (String × Axis)) {n x} → (n , x) ∈ xs
             → nBins x ≤ foldr (λ h k → nBins (proj₂ h) ⊔ k) 1 xs
  bin-≤-fold ((_ , x) ∷ xs) (here refl) = ℕP.m≤m⊔n (nBins x) _
  bin-≤-fold (_ ∷ xs)       (there p)    = ℕP.≤-trans (bin-≤-fold xs p) (ℕP.m≤n⊔m _ _)

  hist-≤-length : ∀ {A : Set} (xs : List A) → length xs ≤ 1 ⊔ length xs
  hist-≤-length xs = ℕP.m≤n⊔m 1 (length xs)

  suc-le : ∀ {i k n} → i + suc k ≤ n → i < n × suc i + k ≤ n
  suc-le {i} {k} {n} le =
    subst (_≤ n) (ℕP.+-comm i 1) (ℕP.≤-trans (ℕP.+-monoʳ-≤ i (s≤s z≤n)) le)
    , subst (_≤ n) (ℕP.+-suc i k) le

  bin-≤-all : ∀ (xs ys : List (String × Axis)) → (∀ {n x} → (n , x) ∈ xs → (n , x) ∈ ys) → Set
  bin-≤-all xs ys _ = ∀ {n x} → (n , x) ∈ xs → nBins x ≤ foldr (λ h k → nBins (proj₂ h) ⊔ k) 1 ys

------------------------------------------------------------------------
-- Slot size, capacity, and placement invariants
------------------------------------------------------------------------

slotOutSize : Slot → ℕ
slotOutSize o = size (cells (what o)) * length (keeps (what o))

capOf : ∀ {Γ} → Analysis Γ → Slot → ℕ
capOf a o = valuesAtMost (path o) "" (counted (kind o) a)

record Placed {Γ} (a : Analysis Γ) (z : Sizes) (os : List Slot) : Set where
  field
    carryBound   : ∀ {o} → o ∈ os → how o ≡ carried → sums₀ o + length (sums (what o)) ≤ carries z
    pairBound    : ∀ {o} → o ∈ os → how o ≡ paired  → pairs₀ o + capOf a o ≤ pairs z
    counterBound : ∀ {o} → o ∈ os → how o ≡ paired  → counter₀ o < counters z
    carryDisj    : ∀ {o₁ o₂} → o₁ ∈ os → o₂ ∈ os → how o₁ ≡ carried → how o₂ ≡ carried
                 → o₁ ≢ o₂ → Disjoint (sums₀ o₁) (length (sums (what o₁))) (sums₀ o₂) (length (sums (what o₂)))
    pairDisj     : ∀ {o₁ o₂} → o₁ ∈ os → o₂ ∈ os → how o₁ ≡ paired → how o₂ ≡ paired
                 → o₁ ≢ o₂ → Disjoint (pairs₀ o₁) (capOf a o₁) (pairs₀ o₂) (capOf a o₂)
    counterDisj  : ∀ {o₁ o₂} → o₁ ∈ os → o₂ ∈ os → how o₁ ≡ paired → how o₂ ≡ paired
                 → o₁ ≢ o₂ → counter₀ o₁ ≢ counter₀ o₂

open Placed public

private
  place′-placed : ∀ {Γ ys} (a : Analysis Γ) (k : Kindᵒ) (q n : String) (W : Written ys)
                    (f s θ : ℕ) (z : Sizes) (os : List Slot)
                → Placed a z os
                → Placed a (proj₁ (Layout.place′ a k q n W f s θ (z , os)))
                           (proj₂ (Layout.place′ a k q n W f s θ (z , os)))
  place′-placed a k q n W f s θ z os P = record
    { carryBound   = λ { (here refl) h → cB-new h ; (there p) h → ℕP.≤-trans (carryBound P p h) (ℕP.m≤m+n (carries z) _) }
    ; pairBound    = λ { (here refl) h → pB-new h ; (there p) h → ℕP.≤-trans (pairBound  P p h) (ℕP.m≤m+n (pairs z) _) }
    ; counterBound = λ { (here refl) h → nB-new h ; (there p) h → ℕP.<-≤-trans (counterBound P p h) (ℕP.m≤m+n (counters z) _) }
    ; carryDisj = λ { (here refl) (here refl) _ _ ne → ⊥-elim (ne refl)
                    ; (here refl) (there p)   _ h₂ _ → inj₂ (carryBound P p h₂)
                    ; (there p)   (here refl) h₁ _ _ → inj₁ (carryBound P p h₁)
                    ; (there p₁)  (there p₂)  h₁ h₂ ne → carryDisj P p₁ p₂ h₁ h₂ ne }
    ; pairDisj  = λ { (here refl) (here refl) _ _ ne → ⊥-elim (ne refl)
                    ; (here refl) (there p)   _ h₂ _ → inj₂ (pairBound P p h₂)
                    ; (there p)   (here refl) h₁ _ _ → inj₁ (pairBound P p h₁)
                    ; (there p₁)  (there p₂)  h₁ h₂ ne → pairDisj P p₁ p₂ h₁ h₂ ne }
    ; counterDisj = λ { (here refl) (here refl) _ _ ne → ⊥-elim (ne refl)
                      ; (here refl) (there p)   _ h₂ _ eq → ℕP.<-irrefl (sym eq) (counterBound P p h₂)
                      ; (there p)   (here refl) h₁ _ _ eq → ℕP.<-irrefl eq (counterBound P p h₁)
                      ; (there p₁)  (there p₂)  h₁ h₂ ne → counterDisj P p₁ p₂ h₁ h₂ ne } }
    where
      res = Layout.place′ a k q n W f s θ (z , os)
      z′  = proj₁ res
      w   = way k (joinPath q n) (size (cells W)) a

      cB-new : w ≡ carried → carries z + length (sums W) ≤ carries z′
      cB-new h rewrite h = ℕP.≤-refl
      pB-new : w ≡ paired → pairs z + valuesAtMost (joinPath q n) "" (counted k a) ≤ pairs z′
      pB-new h rewrite h = ℕP.≤-refl
      nB-new : w ≡ paired → counters z < counters z′
      nB-new h rewrite h = subst (counters z <_) (ℕP.+-comm 1 (counters z)) (ℕP.n<1+n _)

------------------------------------------------------------------------
-- Output buffer layout
------------------------------------------------------------------------

record OutLayout {Γ} (a : Analysis Γ) (os : List Slot) : Set where
  field
    inOuts   : ∀ {o v} → o ∈ os → v < nVarSlots (planOf a)
             → from o + v * span o + slotOutSize o ≤ Sizes.outs (Kernel.sizes a)
    selfDisj : ∀ {o v₁ v₂} → o ∈ os → v₁ < nVarSlots (planOf a) → v₂ < nVarSlots (planOf a) → v₁ ≢ v₂
             → Disjoint (from o + v₁ * span o) (slotOutSize o)
                        (from o + v₂ * span o) (slotOutSize o)
    diffDisj : ∀ {o₁ o₂ v₁ v₂} → o₁ ∈ os → o₂ ∈ os → o₁ ≢ o₂
             → v₁ < nVarSlots (planOf a) → v₂ < nVarSlots (planOf a)
             → Disjoint (from o₁ + v₁ * span o₁) (slotOutSize o₁)
                        (from o₂ + v₂ * span o₂) (slotOutSize o₂)

open OutLayout public

-- A slot's region tag: histograms in `[0, HB)`, rows in `[HB, HB + RC)`, folds in `[HB + RC, outs)`.
module _ {Γ} (a : Analysis Γ) where
  private
    p = planOf a
    V = nVarSlots p ; H = nHistSlots p ; B = nBinSlots p ; C = length (cutSites "" a)
    W = Layout.Σcells a (Layout.written′ a)
    HB = V * (H * (B * 3)) ; RC = V * (C * 4) ; Base = HB + RC

    data Tag (o : Slot) : Set where
      tHist : ∀ i → i < H → from o ≡ i * (B * 3) → span o ≡ H * (B * 3) → slotOutSize o ≤ B * 3 → Tag o
      tRow  : ∀ i → i < C → from o ≡ HB + i * 4 → span o ≡ C * 4 → slotOutSize o ≡ 4 → Tag o
      tFold : ∀ off → off + slotOutSize o ≤ W → from o ≡ Base + off → span o ≡ W → Tag o

    hist-inner : ∀ {i m} → i < H → m ≤ B * 3 → i * (B * 3) + m ≤ H * (B * 3)
    hist-inner {i} {m} lt le =
      ℕP.≤-trans (ℕP.+-monoʳ-≤ (i * (B * 3)) le)
        (subst (_≤ H * (B * 3)) (ℕP.+-comm (B * 3) (i * (B * 3))) (ℕP.*-monoˡ-≤ (B * 3) lt))

    row-inner : ∀ {i} → i < C → i * 4 + 4 ≤ C * 4
    row-inner {i} lt = subst (_≤ C * 4) (ℕP.+-comm 4 (i * 4)) (ℕP.*-monoˡ-≤ 4 lt)

    ws′ = Layout.ws a
    rs′ = Layout.rs a
    hs′ = Layout.hs a

    z₀ : Sizes
    z₀ = record { outs = Layout.outsᶠ a ; carries = 0 ; pairs = 0 ; counters = 0 }

    slots-eq : Layout.slots a ≡ hs′ 0 (planHists p) (rs′ 0 (cutSites "" a) (ws′ 0 0 (Layout.written′ a) (z₀ , [])))
    slots-eq = refl

    outs-eq : Sizes.outs (Kernel.sizes a) ≡ HB + RC + V * W
    outs-eq = trans (hs-outs 0 (planHists p) _)
                (trans (rs-outs 0 (cutSites "" a) _) (ws-outs 0 0 (Layout.written′ a) _))
      where
        ws-outs : ∀ i θ xs z → outs (proj₁ (ws′ i θ xs z)) ≡ outs (proj₁ z)
        ws-outs i θ []       z = refl
        ws-outs i θ (x ∷ xs) z = ws-outs _ _ xs z
        rs-outs : ∀ i xs z → outs (proj₁ (rs′ i xs z)) ≡ outs (proj₁ z)
        rs-outs i []       z = refl
        rs-outs i (_ ∷ xs) z = rs-outs (suc i) xs z
        hs-outs : ∀ i xs z → outs (proj₁ (hs′ i xs z)) ≡ outs (proj₁ z)
        hs-outs i []       z = refl
        hs-outs i (_ ∷ xs) z = hs-outs (suc i) xs z

    tag-bounds : ∀ {o v} → v < V → Tag o
               → (from o + v * span o + slotOutSize o ≤ Sizes.outs (Kernel.sizes a))
               × ((from o + v * span o + slotOutSize o ≤ HB)
                 ⊎ (HB ≤ from o + v * span o × from o + v * span o + slotOutSize o ≤ Base)
                 ⊎ (Base ≤ from o + v * span o))
    tag-bounds {o} {v} v<V (tHist i lt ef es sz) =
      subst (_ ≤_) (sym outs-eq)
        (ℕP.≤-trans hi (ℕP.≤-trans (ℕP.m≤m+n HB RC) (ℕP.m≤m+n Base (V * W))))
      , inj₁ hi
      where
        S = H * (B * 3)
        eq : from o + v * span o + slotOutSize o ≡ v * S + (i * (B * 3) + slotOutSize o)
        eq rewrite ef | es =
          trans (cong (_+ slotOutSize o) (ℕP.+-comm (i * (B * 3)) (v * S)))
                (ℕP.+-assoc (v * S) (i * (B * 3)) (slotOutSize o))
        hi = subst (_≤ HB) (sym eq)
               (ℕP.≤-trans (ℕP.+-monoʳ-≤ (v * S) (hist-inner lt sz))
                 (subst (_≤ V * S) (ℕP.+-comm S (v * S)) (ℕP.*-monoˡ-≤ S v<V)))
    tag-bounds {o} {v} v<V (tRow i lt ef es sz) =
      subst (_ ≤_) (sym outs-eq) (ℕP.≤-trans hi (ℕP.m≤m+n Base (V * W)))
      , inj₂ (inj₁ (lo , hi))
      where
        S = C * 4
        lo : HB ≤ from o + v * span o
        lo rewrite ef | es = ℕP.≤-trans (ℕP.m≤m+n HB (i * 4)) (ℕP.m≤m+n (HB + i * 4) (v * S))
        eq : from o + v * span o + slotOutSize o ≡ HB + (v * S + (i * 4 + 4))
        eq rewrite ef | es | sz =
          trans (cong (_+ 4) (ℕP.+-assoc HB (i * 4) (v * S)))
            (trans (cong (λ t → HB + t + 4) (ℕP.+-comm (i * 4) (v * S)))
              (trans (ℕP.+-assoc HB (v * S + i * 4) 4)
                     (cong (HB +_) (ℕP.+-assoc (v * S) (i * 4) 4))))
        hi = subst (_≤ Base) (sym eq)
               (ℕP.+-monoʳ-≤ HB
                 (ℕP.≤-trans (ℕP.+-monoʳ-≤ (v * S) (row-inner lt))
                   (subst (_≤ V * S) (ℕP.+-comm S (v * S)) (ℕP.*-monoˡ-≤ S v<V))))
    tag-bounds {o} {v} v<V (tFold off le ef es) =
      subst (_ ≤_) (sym outs-eq) hi , inj₂ (inj₂ lo)
      where
        lo : Base ≤ from o + v * span o
        lo rewrite ef = ℕP.≤-trans (ℕP.m≤m+n Base off) (ℕP.m≤m+n (Base + off) _)
        eq : from o + v * span o + slotOutSize o ≡ Base + (v * W + (off + slotOutSize o))
        eq rewrite ef | es =
          trans (cong (_+ slotOutSize o) (ℕP.+-assoc Base off (v * W)))
            (trans (cong (λ t → Base + t + slotOutSize o) (ℕP.+-comm off (v * W)))
              (trans (ℕP.+-assoc Base (v * W + off) (slotOutSize o))
                     (cong (Base +_) (ℕP.+-assoc (v * W) off (slotOutSize o)))))
        hi = subst (_≤ Base + V * W) (sym eq)
               (ℕP.+-monoʳ-≤ Base
                 (ℕP.≤-trans (ℕP.+-monoʳ-≤ (v * W) le)
                   (subst (_≤ V * W) (ℕP.+-comm W (v * W)) (ℕP.*-monoˡ-≤ W v<V))))

    tag-self-disj : ∀ {o v₁ v₂} → v₁ < V → v₂ < V → v₁ ≢ v₂ → Tag o
                  → Disjoint (from o + v₁ * span o) (slotOutSize o)
                             (from o + v₂ * span o) (slotOutSize o)
    tag-self-disj {o} {v₁} {v₂} _ _ ne (tHist i lt ef es sz) =
      subst₂ (λ x y → Disjoint x (slotOutSize o) y (slotOutSize o))
        (cong₂ _+_ (sym ef) (cong (v₁ *_) (sym es)))
        (cong₂ _+_ (sym ef) (cong (v₂ *_) (sym es)))
        (same-block-disj {base = 0} {span = H * (B * 3)} {v₁ = v₁} {v₂ = v₂}
                         {r₁ = i * (B * 3)} {m₁ = slotOutSize o} {r₂ = i * (B * 3)} {m₂ = slotOutSize o}
                         (hist-inner lt sz) (hist-inner lt sz) (inj₁ ne))
    tag-self-disj {o} {v₁} {v₂} _ _ ne (tRow i lt ef es sz) =
      subst₂ (λ x y → Disjoint x (slotOutSize o) y (slotOutSize o))
        (cong₂ _+_ (sym ef) (cong (v₁ *_) (sym es)))
        (cong₂ _+_ (sym ef) (cong (v₂ *_) (sym es)))
        (same-block-disj {base = HB} {span = C * 4} {v₁ = v₁} {v₂ = v₂}
                         {r₁ = i * 4} {m₁ = slotOutSize o} {r₂ = i * 4} {m₂ = slotOutSize o}
                         (subst (λ k → i * 4 + k ≤ C * 4) (sym sz) (row-inner lt))
                         (subst (λ k → i * 4 + k ≤ C * 4) (sym sz) (row-inner lt)) (inj₁ ne))
    tag-self-disj {o} {v₁} {v₂} _ _ ne (tFold off le ef es) =
      subst₂ (λ x y → Disjoint x (slotOutSize o) y (slotOutSize o))
        (cong₂ _+_ (sym ef) (cong (v₁ *_) (sym es)))
        (cong₂ _+_ (sym ef) (cong (v₂ *_) (sym es)))
        (same-block-disj {base = Base} {span = W} {v₁ = v₁} {v₂ = v₂}
                         {r₁ = off} {m₁ = slotOutSize o} {r₂ = off} {m₂ = slotOutSize o}
                         le le (inj₁ ne))

    -- Strict ordering on tags: `t₁ ≺ t₂` means `t₁` is strictly before `t₂`.
    _≺_ : ∀ {o₁ o₂} → Tag o₁ → Tag o₂ → Set
    tHist i₁ _ _ _ _ ≺ tHist i₂ _ _ _ _ = i₁ < i₂
    tHist _  _ _ _ _ ≺ tRow  _  _ _ _ _ = ⊥
    tHist _  _ _ _ _ ≺ tFold _  _ _ _   = ⊥
    tRow  i₁ _ _ _ _ ≺ tRow  i₂ _ _ _ _ = i₁ < i₂
    tRow  _  _ _ _ _ ≺ tHist _  _ _ _ _ = ⊥
    tRow  _  _ _ _ _ ≺ tFold _  _ _ _   = ⊥
    tFold _  _ _ _   ≺ tFold _  _ _ _   = ⊥
    tFold _  _ _ _   ≺ tHist _  _ _ _ _ = ⊥
    tFold _  _ _ _   ≺ tRow  _  _ _ _ _ = ⊥

    -- `Before o₁ o₂`: for any `v₁, v₂ < V`, `o₁` at `v₁` is disjoint from `o₂` at `v₂`.
    PairDisj : Slot → Slot → Set
    PairDisj o₁ o₂ = ∀ {v₁ v₂} → v₁ < V → v₂ < V
                   → Disjoint (from o₁ + v₁ * span o₁) (slotOutSize o₁)
                              (from o₂ + v₂ * span o₂) (slotOutSize o₂)

    hist-lt-disj : ∀ {o₁ o₂ i₁ i₂} → i₁ < i₂ → i₁ < H → i₂ < H
                 → from o₁ ≡ i₁ * (B * 3) → span o₁ ≡ H * (B * 3) → slotOutSize o₁ ≤ B * 3
                 → from o₂ ≡ i₂ * (B * 3) → span o₂ ≡ H * (B * 3) → slotOutSize o₂ ≤ B * 3
                 → PairDisj o₁ o₂
    hist-lt-disj {o₁} {o₂} {i₁} {i₂} i₁<i₂ lt₁ lt₂ ef₁ es₁ sz₁ ef₂ es₂ sz₂ {v₁} {v₂} _ _ =
      subst₂ (λ x y → Disjoint x (slotOutSize o₁) y (slotOutSize o₂))
        (cong₂ _+_ (sym ef₁) (cong (v₁ *_) (sym es₁)))
        (cong₂ _+_ (sym ef₂) (cong (v₂ *_) (sym es₂)))
        (same-block-disj {base = 0} {span = H * (B * 3)} {v₁ = v₁} {v₂ = v₂}
                         {r₁ = i₁ * (B * 3)} {m₁ = slotOutSize o₁} {r₂ = i₂ * (B * 3)} {m₂ = slotOutSize o₂}
                         (hist-inner lt₁ sz₁) (hist-inner lt₂ sz₂)
                         (inj₂ (inj₁ (idx-disjoint sz₁ sz₂ i₁<i₂))))

    row-lt-disj : ∀ {o₁ o₂ i₁ i₂} → i₁ < i₂ → i₁ < C → i₂ < C
                → from o₁ ≡ HB + i₁ * 4 → span o₁ ≡ C * 4 → slotOutSize o₁ ≡ 4
                → from o₂ ≡ HB + i₂ * 4 → span o₂ ≡ C * 4 → slotOutSize o₂ ≡ 4
                → PairDisj o₁ o₂
    row-lt-disj {o₁} {o₂} {i₁} {i₂} i₁<i₂ lt₁ lt₂ ef₁ es₁ sz₁ ef₂ es₂ sz₂ {v₁} {v₂} _ _ =
      subst₂ (λ x y → Disjoint x (slotOutSize o₁) y (slotOutSize o₂))
        (cong₂ _+_ (sym ef₁) (cong (v₁ *_) (sym es₁)))
        (cong₂ _+_ (sym ef₂) (cong (v₂ *_) (sym es₂)))
        (same-block-disj {base = HB} {span = C * 4} {v₁ = v₁} {v₂ = v₂}
                         {r₁ = i₁ * 4} {m₁ = slotOutSize o₁} {r₂ = i₂ * 4} {m₂ = slotOutSize o₂}
                         (subst (λ k → i₁ * 4 + k ≤ C * 4) (sym sz₁) (row-inner lt₁))
                         (subst (λ k → i₂ * 4 + k ≤ C * 4) (sym sz₂) (row-inner lt₂))
                         (inj₂ (inj₁ (idx-disjoint (subst (_≤ 4) (sym sz₁) ℕP.≤-refl)
                                                   (subst (_≤ 4) (sym sz₂) ℕP.≤-refl) i₁<i₂))))

    fold-le-disj : ∀ {o₁ o₂ off₁ off₂} → off₁ + slotOutSize o₁ ≤ off₂
                 → off₁ + slotOutSize o₁ ≤ W → off₂ + slotOutSize o₂ ≤ W
                 → from o₁ ≡ Base + off₁ → span o₁ ≡ W
                 → from o₂ ≡ Base + off₂ → span o₂ ≡ W
                 → PairDisj o₁ o₂
    fold-le-disj {o₁} {o₂} {off₁} {off₂} le le₁ le₂ ef₁ es₁ ef₂ es₂ {v₁} {v₂} _ _ =
      subst₂ (λ x y → Disjoint x (slotOutSize o₁) y (slotOutSize o₂))
        (cong₂ _+_ (sym ef₁) (cong (v₁ *_) (sym es₁)))
        (cong₂ _+_ (sym ef₂) (cong (v₂ *_) (sym es₂)))
        (same-block-disj {base = Base} {span = W} {v₁ = v₁} {v₂ = v₂}
                         {r₁ = off₁} {m₁ = slotOutSize o₁} {r₂ = off₂} {m₂ = slotOutSize o₂}
                         le₁ le₂ (inj₂ (inj₁ le)))

    pair-sym : ∀ {o₁ o₂} → PairDisj o₁ o₂ → PairDisj o₂ o₁
    pair-sym d v₂< v₁< = disjoint-sym (d v₁< v₂<)

    -- Placed invariants.
    ws-placed : ∀ i θ xs z os → Placed a z os → Placed a (proj₁ (ws′ i θ xs (z , os))) (proj₂ (ws′ i θ xs (z , os)))
    ws-placed i θ []       z os P = P
    ws-placed i θ (x ∷ xs) z os P = place′-placed a _ _ _ _ _ _ _ _ _ (ws-placed _ _ xs z os P)

    rs-placed : ∀ i xs z os → Placed a z os → Placed a (proj₁ (rs′ i xs (z , os))) (proj₂ (rs′ i xs (z , os)))
    rs-placed i []       z os P = P
    rs-placed i (_ ∷ xs) z os P = place′-placed a _ _ _ _ _ _ _ _ _ (rs-placed (suc i) xs z os P)

    hs-placed : ∀ i xs z os → Placed a z os → Placed a (proj₁ (hs′ i xs (z , os))) (proj₂ (hs′ i xs (z , os)))
    hs-placed i []       z os P = P
    hs-placed i (_ ∷ xs) z os P = place′-placed a _ _ _ _ _ _ _ _ _ (hs-placed (suc i) xs z os P)

    empty-placed : Placed a z₀ []
    empty-placed = record
      { carryBound = λ () ; pairBound = λ () ; counterBound = λ ()
      ; carryDisj = λ () ; pairDisj = λ () ; counterDisj = λ () }

    -- Output invariants for each phase: list of slots with `Tag` and pairwise disjointness.
    record Good (os : List Slot) : Set where
      field
        tagOf  : ∀ {o} → o ∈ os → Tag o
        pairOf : ∀ {o₁ o₂} → o₁ ∈ os → o₂ ∈ os → o₁ ≢ o₂ → PairDisj o₁ o₂

    open Good

    good-to-out : ∀ {os} → Good os → OutLayout a os
    good-to-out G = record
      { inOuts   = λ m v< → proj₁ (tag-bounds v< (tagOf G m))
      ; selfDisj = λ m v₁< v₂< ne → tag-self-disj v₁< v₂< ne (tagOf G m)
      ; diffDisj = λ m₁ m₂ ne v₁< v₂< → pairOf G m₁ m₂ ne v₁< v₂< }

    -- Phase 1: `ws′`
    ws-good : ∀ i θ xs z → i + Layout.Σcells a xs ≤ W
            → (∀ {o} → o ∈ proj₂ (ws′ i θ xs (z , []))
               → ∃ λ off → i ≤ off × off + slotOutSize o ≤ W × from o ≡ Base + off × span o ≡ W)
            × Good (proj₂ (ws′ i θ xs (z , [])))
    ws-good i θ [] z _ = (λ ()) , record { tagOf = λ () ; pairOf = λ () }
    ws-good i θ (x@(Layout.found q W′) ∷ xs) z le
      with ws′ (i + Layout.cellsOf a x) (θ + length (inputs W′)) xs (z , [])
         | ws-good (i + Layout.cellsOf a x) (θ + length (inputs W′)) xs z
             (subst (_≤ W) (sym (ℕP.+-assoc i (Layout.cellsOf a x) (Layout.Σcells a xs))) le)
    ... | z′ , os | mem , G = mem′ , G′
      where
        sz = Layout.cellsOf a x
        i≤W : i + sz ≤ W
        i≤W = ℕP.≤-trans (ℕP.+-monoʳ-≤ i (ℕP.m≤m+n sz (Layout.Σcells a xs))) le
        mem′ : ∀ {o} → o ∈ proj₂ (Layout.place′ a foldᵏ "" q W′ (Base + i) W θ (z′ , os)) → _
        mem′ (here refl) = i , ℕP.≤-refl , i≤W , refl , refl
        mem′ (there m) = let off , lo , hi , ef , es = mem m
                         in off , ℕP.≤-trans (ℕP.m≤m+n i sz) lo , hi , ef , es
        G′ = record
          { tagOf = λ { (here refl) → tFold i i≤W refl refl ; (there m) → tagOf G m }
          ; pairOf = λ { {o₁} {o₂} (here refl) (here refl) ne → ⊥-elim (ne refl)
                       ; {o₁} {o₂} (here refl) (there m) _ →
                           let off , lo , hi , ef , es = mem m in
                           fold-le-disj {o₁ = o₁} {o₂ = o₂} {off₁ = i} {off₂ = off} lo i≤W hi refl refl ef es
                       ; {o₁} {o₂} (there m) (here refl) _ →
                           let off , lo , hi , ef , es = mem m in
                           pair-sym {o₁ = o₂} {o₂ = o₁}
                             (fold-le-disj {o₁ = o₂} {o₂ = o₁} {off₁ = i} {off₂ = off} lo i≤W hi refl refl ef es)
                       ; (there m₁) (there m₂) ne → pairOf G m₁ m₂ ne } }

    -- Phase 2: `rs′` (prepend rows onto fold slots)
    rs-good : ∀ i xs z os → i + length xs ≤ C → Good os
            → (∀ {o} → o ∈ os → ∃ λ off → off + slotOutSize o ≤ W × from o ≡ Base + off × span o ≡ W)
            → (∀ {o} → o ∈ proj₂ (rs′ i xs (z , os))
               → (∃ λ j → i ≤ j × j < C × from o ≡ HB + j * 4 × span o ≡ C * 4 × slotOutSize o ≡ 4)
               ⊎ (∃ λ off → off + slotOutSize o ≤ W × from o ≡ Base + off × span o ≡ W))
            × Good (proj₂ (rs′ i xs (z , os)))
    rs-good i [] z os _ G onlyF = (λ m → inj₂ (onlyF m)) , G
    rs-good i ((q , n) ∷ xs) z os le G onlyF
      with rs′ (suc i) xs (z , os)
         | rs-good (suc i) xs z os (proj₂ (suc-le le)) G onlyF
    ... | z′ , os′ | mem , G′ = mem′ , G″
      where
        i<C = proj₁ (suc-le le)
        mem′ : ∀ {o} → o ∈ proj₂ (Layout.place′ a rowᵏ q n tallyʷ (HB + i * 4) (C * 4) 0 (z′ , os′)) → _
        mem′ (here refl) = inj₁ (i , ℕP.≤-refl , i<C , refl , refl , refl)
        mem′ (there m) with mem m
        ... | inj₁ (j , lo , lt , ef , es , sz) = inj₁ (j , ℕP.≤-trans (ℕP.n≤1+n i) lo , lt , ef , es , sz)
        ... | inj₂ f = inj₂ f
        row-hi : ∀ {v} → v < V → HB + i * 4 + v * (C * 4) + 4 ≤ Base
        row-hi {v} v<V =
          let S = C * 4
              eq = trans (cong (_+ 4) (ℕP.+-assoc HB (i * 4) (v * S)))
                     (trans (cong (λ t → HB + t + 4) (ℕP.+-comm (i * 4) (v * S)))
                       (trans (ℕP.+-assoc HB (v * S + i * 4) 4)
                              (cong (HB +_) (ℕP.+-assoc (v * S) (i * 4) 4))))
          in subst (_≤ Base) (sym eq)
               (ℕP.+-monoʳ-≤ HB
                 (ℕP.≤-trans (ℕP.+-monoʳ-≤ (v * S) (row-inner i<C))
                   (subst (_≤ V * S) (ℕP.+-comm S (v * S)) (ℕP.*-monoˡ-≤ S v<V))))
        G″ : Good (proj₂ (Layout.place′ a rowᵏ q n tallyʷ (HB + i * 4) (C * 4) 0 (z′ , os′)))
        G″ = record
          { tagOf = λ { (here refl) → tRow i i<C refl refl refl ; (there m) → tagOf G′ m }
          ; pairOf = λ { {o₁} {o₂} (here refl) (here refl) ne → ⊥-elim (ne refl)
                       ; {o₁} {o₂} (here refl) (there m) _ {v₁} {v₂} v₁< v₂< →
                           case mem m of λ
                             { (inj₁ (j , lo , lt , ef , es , sz)) →
                                 row-lt-disj {o₁ = o₁} {o₂ = o₂} lo i<C lt refl refl refl ef es sz v₁< v₂<
                             ; (inj₂ (off , _ , ef , _)) →
                                 block-disjoint (row-hi v₁<)
                                   (subst (λ x → Base ≤ x + _) (sym ef)
                                     (ℕP.≤-trans (ℕP.m≤m+n Base off) (ℕP.m≤m+n (Base + off) _))) }
                       ; {o₁} {o₂} (there m) (here refl) _ {v₁} {v₂} v₁< v₂< →
                           disjoint-sym
                             (case mem m of λ
                               { (inj₁ (j , lo , lt , ef , es , sz)) →
                                   row-lt-disj {o₁ = o₂} {o₂ = o₁} lo i<C lt refl refl refl ef es sz v₂< v₁<
                               ; (inj₂ (off , _ , ef , _)) →
                                   block-disjoint (row-hi v₂<)
                                     (subst (λ x → Base ≤ x + _) (sym ef)
                                       (ℕP.≤-trans (ℕP.m≤m+n Base off) (ℕP.m≤m+n (Base + off) _))) })
                       ; (there m₁) (there m₂) ne → pairOf G′ m₁ m₂ ne } }
          where
            case_of_ : ∀ {A B : Set} → A → (A → B) → B
            case x of f = f x

    -- Phase 3: `hs′` (prepend histograms onto rows and folds)
    hs-good : ∀ i xs z os → i + length xs ≤ H
            → (∀ {n x} → (n , x) ∈ xs → nBins x ≤ B)
            → Good os
            → (∀ {o} → o ∈ os → HB ≤ from o)
            → (∀ {o} → o ∈ proj₂ (hs′ i xs (z , os))
               → (∃ λ j → i ≤ j × j < H × from o ≡ j * (B * 3) × span o ≡ H * (B * 3) × slotOutSize o ≤ B * 3)
               ⊎ (HB ≤ from o))
            × Good (proj₂ (hs′ i xs (z , os)))
    hs-good i [] z os _ _ G lo = (λ m → inj₂ (lo m)) , G
    hs-good i ((n , x) ∷ xs) z os le bins≤ G lo
      with hs′ (suc i) xs (z , os)
         | hs-good (suc i) xs z os (proj₂ (suc-le le)) (λ m → bins≤ (there m)) G lo
    ... | z′ , os′ | mem , G′ = mem′ , G″
      where
        i<H = proj₁ (suc-le le)
        sz≤ : nBins x * 3 ≤ B * 3
        sz≤ = ℕP.*-monoˡ-≤ 3 (bins≤ (here refl))
        mem′ : ∀ {o} → o ∈ proj₂ (Layout.place′ a binsᵏ "" n (histʷ x) (i * (B * 3)) (H * (B * 3)) 0 (z′ , os′)) → _
        mem′ (here refl) = inj₁ (i , ℕP.≤-refl , i<H , refl , refl , sz≤)
        mem′ (there m) with mem m
        ... | inj₁ (j , jlo , lt , ef , es , sz) = inj₁ (j , ℕP.≤-trans (ℕP.n≤1+n i) jlo , lt , ef , es , sz)
        ... | inj₂ h = inj₂ h
        hist-hi : ∀ {v} → v < V → i * (B * 3) + v * (H * (B * 3)) + nBins x * 3 ≤ HB
        hist-hi {v} v<V =
          let S = H * (B * 3)
              eq = trans (cong (_+ nBins x * 3) (ℕP.+-comm (i * (B * 3)) (v * S)))
                         (ℕP.+-assoc (v * S) (i * (B * 3)) (nBins x * 3))
          in subst (_≤ HB) (sym eq)
               (ℕP.≤-trans (ℕP.+-monoʳ-≤ (v * S) (hist-inner i<H sz≤))
                 (subst (_≤ V * S) (ℕP.+-comm S (v * S)) (ℕP.*-monoˡ-≤ S v<V)))
        G″ : Good (proj₂ (Layout.place′ a binsᵏ "" n (histʷ x) (i * (B * 3)) (H * (B * 3)) 0 (z′ , os′)))
        G″ = record
          { tagOf = λ { (here refl) → tHist i i<H refl refl sz≤ ; (there m) → tagOf G′ m }
          ; pairOf = λ { {o₁} {o₂} (here refl) (here refl) ne → ⊥-elim (ne refl)
                       ; {o₁} {o₂} (here refl) (there m) _ {v₁} {v₂} v₁< v₂< →
                           case mem m of λ
                             { (inj₁ (j , jlo , lt , ef , es , sz)) →
                                 hist-lt-disj {o₁ = o₁} {o₂ = o₂} jlo i<H lt refl refl sz≤ ef es sz v₁< v₂<
                             ; (inj₂ hb≤) →
                                 block-disjoint (hist-hi v₁<) (ℕP.≤-trans hb≤ (ℕP.m≤m+n _ _)) }
                       ; {o₁} {o₂} (there m) (here refl) _ {v₁} {v₂} v₁< v₂< →
                           disjoint-sym
                             (case mem m of λ
                               { (inj₁ (j , jlo , lt , ef , es , sz)) →
                                   hist-lt-disj {o₁ = o₂} {o₂ = o₁} jlo i<H lt refl refl sz≤ ef es sz v₂< v₁<
                               ; (inj₂ hb≤) →
                                   block-disjoint (hist-hi v₂<) (ℕP.≤-trans hb≤ (ℕP.m≤m+n _ _)) })
                       ; (there m₁) (there m₂) ne → pairOf G′ m₁ m₂ ne } }
          where
            case_of_ : ∀ {A B : Set} → A → (A → B) → B
            case x of f = f x

  layout-placed : Placed a (Kernel.sizes a) (Kernel.allSlots a)
  layout-placed =
    subst (λ s → Placed a (proj₁ s) (proj₂ s)) (sym slots-eq)
      (hs-placed 0 (planHists p) _ _
        (rs-placed 0 (cutSites "" a) _ _
          (ws-placed 0 0 (Layout.written′ a) z₀ [] empty-placed)))

  layout-out : OutLayout a (Kernel.allSlots a)
  layout-out =
    let wPair = ws-good 0 0 (Layout.written′ a) z₀ ℕP.≤-refl
        rPair = rs-good 0 (cutSites "" a) _ _ ℕP.≤-refl (proj₂ wPair)
                  (λ m → let off , _ , hi , ef , es = proj₁ wPair m in off , hi , ef , es)
        hPair = hs-good 0 (planHists p) _ _ (hist-≤-length (planHists p))
                  (λ m → bin-≤-fold (planHists p) m) (proj₂ rPair)
                  (λ m → let open Data.Sum.Base in
                    case proj₁ rPair m of λ
                      { (inj₁ (j , _ , _ , ef , _ , _)) → subst (HB ≤_) (sym ef) (ℕP.m≤m+n HB (j * 4))
                      ; (inj₂ (off , _ , ef , _)) → subst (HB ≤_) (sym ef)
                          (ℕP.≤-trans (ℕP.m≤m+n HB RC) (ℕP.m≤m+n Base off)) })
    in subst (OutLayout a) (sym (cong proj₂ slots-eq)) (good-to-out (proj₂ hPair))
    where
      case_of_ : ∀ {A B : Set} → A → (A → B) → B
      case x of f = f x

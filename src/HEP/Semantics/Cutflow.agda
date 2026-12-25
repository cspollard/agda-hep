{-# OPTIONS --without-K --safe #-}

-- When two analyses have the same cutflow. `_≋_` (`HEP.Semantics`) is about
-- fills and does not see cutflows.
--
-- `a ≋ᶠ b`: in every context, so at every point, `HEP.Backend.Cutflow` gives
-- the same entries in the same order. A row is identified by its position, so
-- `∥` is commutative only up to the order of the rows (`∥-comm-rows`).
module HEP.Semantics.Cutflow where

open import Data.Bool.Base using (true; false; _∧_)
open import Data.Bool.Properties using (∧-identityʳ; ∧-zeroʳ)
open import Data.List.Base
  using (List; []; _∷_; _++_; map; concatMap; foldl; zipWith)
open import Data.List.Properties using (++-assoc; ++-identityʳ; concatMap-cong; map-cong; map-++)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (map⁺)
open import Data.Product.Base using (_,_; proj₁)
open import Data.Rational.Base using (0ℚ; _*_)
import Data.Rational.Properties as ℚP
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties
  using (++-comm)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Arrow using (_⇒_)
open import HEP.DSL.Algebra using (foldAnalysis)
open import Data.List.Base using () renaming (_++_ to _++ˡ_)
open import HEP.DSL.Variations using (universes)
open import HEP.Backend.Cutflow
open import HEP.DSL.Generators
  using (Gen; withinᵍ; keepᵍ; weighᵍ; arrᵍ; eachᵍ; bindᵍ; pathᵍ; belowᵍ)
open import HEP.Semantics.Constructs using (gen-path; payload-rows; tickNames)
open import HEP.Semantics.Generators using (gen)
open import HEP.Semantics.Expr using (evalExpr; ⟦_⟧⇒)
open import HEP.Semantics.Output using (fillᵖ; tickᵖ; notedᵖ; payloadˡ)

open FreeAnalyses using (leaf; act)

private variable
  Γ : Schema
  a a′ b b′ c : Analysis Γ

cutflow : Analysis Γ → CutCtx Γ → List CutEntry
cutflow a = foldAnalysis cutflowAlg a

infix 3 _≋ᶠ_

record _≋ᶠ_ {Γ} (a b : Analysis Γ) : Set where
  constructor mk≋ᶠ
  field
    rows-at : ∀ ctx → cutflow a ctx ≡ cutflow b ctx

open _≋ᶠ_ public

≋ᶠ-refl : a ≋ᶠ a
≋ᶠ-refl = mk≋ᶠ λ _ → refl

≋ᶠ-sym : a ≋ᶠ b → b ≋ᶠ a
≋ᶠ-sym p = mk≋ᶠ λ ctx → sym (rows-at p ctx)

≋ᶠ-trans : a ≋ᶠ b → b ≋ᶠ c → a ≋ᶠ c
≋ᶠ-trans p q = mk≋ᶠ λ ctx → trans (rows-at p ctx) (rows-at q ctx)

∥-congᶠ : a ≋ᶠ a′ → b ≋ᶠ b′ → (a ∥ b) ≋ᶠ (a′ ∥ b′)
∥-congᶠ p q = mk≋ᶠ λ ctx → cong₂ _++_ (rows-at p ctx) (rows-at q ctx)

private
  -- A row of any schema, to run an analysis on.
  blank : ∀ Γ → Row Γ
  blank []                       = []
  blank (column _ (val num) ∷ Γ) = 0ℚ ∷ blank Γ
  blank (column _ (val bool) ∷ Γ) = false ∷ blank Γ
  blank (column _ (objs _ _) ∷ Γ)  = firsts _ [] ∷ blank Γ

  ticks-unreached : ∀ u p w m
                  → concatMap (tickEntry u p w false) m
                    ≡ zeroRows u (map (p ,_) (tickNames m))
  ticks-unreached u p w []              = refl
  ticks-unreached u p w (fillᵖ _ _ _ ∷ m) = ticks-unreached u p w m
  ticks-unreached u p w (tickᵖ _ _ ∷ m) = cong (_ ∷_) (ticks-unreached u p w m)
  ticks-unreached u p w (notedᵖ _ _ _ ∷ m) = ticks-unreached u p w m

  merge-zeros : ∀ u ks → zipWith mergeCutEntry (zeroRows u ks) (zeroRows u ks)
                         ≡ zeroRows u ks
  merge-zeros u []       = refl
  merge-zeros u (_ ∷ ks) = cong (_ ∷_) (merge-zeros u ks)

  add-zeros : ∀ u ks ts → All (_≡ zeroRows u ks) ts → addRows (zeroRows u ks) ts ≡ zeroRows u ks
  add-zeros u ks []       []         = refl
  add-zeros u ks (_ ∷ ts) (refl ∷ a) = go ts a
    where
      go : ∀ ts → All (_≡ zeroRows u ks) ts
         → foldl (zipWith mergeCutEntry) (zeroRows u ks) ts ≡ zeroRows u ks
      go []       []         = refl
      go (_ ∷ ts) (refl ∷ a) =
        trans (cong (λ z → foldl (zipWith mergeCutEntry) z ts) (merge-zeros u ks)) (go ts a)

-- Where a cut above has failed, every row is there and counts nothing.
cutflow-unreached : (a : Analysis Γ) → ∀ r p w u
                  → cutflow a (mkCutCtx r p w u false) ≡ zeroRows u (cutSites p a)
cutflow-unreached empty     r p w u = refl
cutflow-unreached (a ∥ b)   r p w u =
  trans (cong₂ _++_ (cutflow-unreached a r p w u) (cutflow-unreached b r p w u))
        (sym (map-++ _ (cutSites p a) (cutSites p b)))
cutflow-unreached (leaf l)  r p w u =
  trans (ticks-unreached u p w (payloadˡ u l r))
        (cong (λ ns → zeroRows u (map (p ,_) ns)) (payload-rows u l r))
cutflow-unreached (act g a) r p w u =
  add-zeros u (cutSites (belowᵍ p g) a) _
    (map⁺ (All.map (λ {y} → one y) (gen-path u g r)))
  where
    one : ∀ y → proj₁ (proj₁ y) ≡ pathᵍ g
        → cutflow a (rowCtxᶜ (mkCutCtx r p w u false) y)
          ≡ zeroRows u (cutSites (belowᵍ p g) a)
    one ((q , v) , x) refl = cutflow-unreached a x (belowᵍ p g) (w * v) u

------------------------------------------------------------------------
-- What each generator does to the context
------------------------------------------------------------------------

cut-keep : ∀ (c : Expr Γ bool) a r p w u b
         → cutflow (guard c a) (mkCutCtx r p w u b)
           ≡ cutflow a (mkCutCtx r p w u (b ∧ evalExpr u r c))
cut-keep c a r p w u b with evalExpr u r c
... | true  = cong₂ (λ v b′ → cutflow a (mkCutCtx r p v u b′))
                    (ℚP.*-identityʳ w) (sym (∧-identityʳ b))
... | false = sym (trans (cong (λ b′ → cutflow a (mkCutCtx r p w u b′)) (∧-zeroʳ b))
                         (cutflow-unreached a r p w u))

cut-weigh : ∀ k (v : Expr Γ num) a r p w u b
          → cutflow (withSF k v a) (mkCutCtx r p w u b)
            ≡ cutflow a (mkCutCtx r p (w * evalExpr u r v) u b)
cut-weigh k v a r p w u b = refl

cut-arr : ∀ {Δ} (f : Γ ⇒ Δ) (a : Analysis Δ) r p w u b
        → cutflow (along f a) (mkCutCtx r p w u b)
          ≡ cutflow a (mkCutCtx (⟦ f ⟧⇒ u r) p w u b)
cut-arr f a r p w u b = cong (λ v → cutflow a (mkCutCtx (⟦ f ⟧⇒ u r) p v u b)) (ℚP.*-identityʳ w)

-- Under any generator. The rows declared are part of the cutflow, so equal
-- cutflows declare the same rows.
act-congᶠ : ∀ {Δ} (g : Gen Γ Δ) {a b : Analysis Δ} → a ≋ᶠ b → act g a ≋ᶠ act g b
act-congᶠ g {a} {b} p = mk≋ᶠ λ ctx →
  cong₂ addRows
    (let q  = belowᵍ (cPath ctx) g
         r₀ = blank _
     in trans (sym (cutflow-unreached a r₀ q 0ℚ (cVar ctx)))
          (trans (rows-at p _) (cutflow-unreached b r₀ q 0ℚ (cVar ctx))))
    (map-cong (λ y → rows-at p (rowCtxᶜ ctx y)) (gen (cVar ctx) g (cRow ctx)))

channel-congᶠ : ∀ s → a ≋ᶠ b → channel s a ≋ᶠ channel s b
channel-congᶠ s = act-congᶠ (withinᵍ s)

guard-congᶠ : ∀ (q : Expr Γ bool) → a ≋ᶠ b → guard q a ≋ᶠ guard q b
guard-congᶠ q = act-congᶠ (keepᵍ q)

withSF-congᶠ : ∀ k (w : Expr Γ num) → a ≋ᶠ b → withSF k w a ≋ᶠ withSF k w b
withSF-congᶠ k w = act-congᶠ (weighᵍ k w)

bind-congᶠ : ∀ {vs} (es : Exprs Γ vs) {a b : Analysis (vars vs ++ˡ Γ)}
           → a ≋ᶠ b → bind es a ≋ᶠ bind es b
bind-congᶠ es = act-congᶠ (bindᵍ es)

along-congᶠ : ∀ {Δ} (f : Γ ⇒ Δ) {a b : Analysis Δ} → a ≋ᶠ b → along f a ≋ᶠ along f b
along-congᶠ f = act-congᶠ (arrᵍ f)

∥-assocᶠ : ((a ∥ b) ∥ c) ≋ᶠ (a ∥ (b ∥ c))
∥-assocᶠ {a = a} {b} {c} =
  mk≋ᶠ λ ctx → ++-assoc (cutflow a ctx) (cutflow b ctx) (cutflow c ctx)

∥-identityˡᶠ : (empty ∥ a) ≋ᶠ a
∥-identityˡᶠ = mk≋ᶠ λ _ → refl

∥-identityʳᶠ : (a ∥ empty) ≋ᶠ a
∥-identityʳᶠ {a = a} = mk≋ᶠ λ ctx → ++-identityʳ (cutflow a ctx)

-- Swapping the sides of `∥` reorders the rows.
∥-comm-rows : (a b : Analysis Γ) → ∀ ctx → cutflow (a ∥ b) ctx ↭ cutflow (b ∥ a) ctx
∥-comm-rows a b ctx = ++-comm (cutflow a ctx) (cutflow b ctx)

-- Hence the same cutflow of every event, under any list of variations.
≋ᶠ-cutflowUnder : a ≋ᶠ b → ∀ vs e → cutflowUnder vs a e ≡ cutflowUnder vs b e
≋ᶠ-cutflowUnder p vs e = concatMap-cong (λ u → rows-at p _) (universes vs)

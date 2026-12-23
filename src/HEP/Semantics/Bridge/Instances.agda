{-# OPTIONS --without-K --safe #-}

-- The translation of `HEP.Semantics.Bridge` against today's semantics, at three
-- choices of monoid.
--
--   * Fills (bags of `FillRecord`): `fills`, `fills-failed`, and for events and
--     streams `fills-evalUnder`, `fills-evalStreamUnder`, `fills-observe`.
--   * Cutflow rows by position (`ℕ → Counts`, added pointwise): `cut-row` for
--     one event, reached or not, `cut-table` for all rows at once,
--     `cut-cutflowUnder` and `cut-cutflowStream`.
--   * The weight an event puts in a bin (`ℚ` under addition): yields
--     (`sumw-yield`), and the variance per event against the kernels' `Σw²`,
--     which is taken per fill (`variance-one-fill`): they agree when no event
--     fills a bin twice.
module HEP.Semantics.Bridge.Instances where

open import Algebra.Bundles using (CommutativeMonoid)
open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.List.Base
  using (List; []; _∷_; _++_; map; concatMap; foldr; foldl; zipWith; length; filterᵇ; applyUpTo)
open import Data.List.Properties
  using (concatMap-cong; map-concatMap; length-map; length-applyUpTo)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties
  using (++-commutativeMonoid; ↭-empty-inv)
open import Data.List.Relation.Binary.Permutation.Propositional
  using (↭-reflexive; ↭-refl)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Maybe.Base using (just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≡ᵇ_; _≤_; z≤n; s≤s)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _*_) renaming (_+_ to _+ℚ_)
import Data.Rational.Properties as ℚP
open import Data.Rational.Solver using (module +-*-Solver)
open import Data.String.Base using (String)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; isEquivalence; module ≡-Reasoning)

open import HEP.DSL.Types
open import HEP.DSL.Analysis renaming (bind to letᵃ)
open import HEP.DSL.Algebra using (foldAnalysis)
open import HEP.DSL.Dependence using (sameHist)
open import HEP.DSL.Variations using (Universe; universes; variations)
open import HEP.Backend.Eval
open import HEP.Backend.Cutflow
open import HEP.Semantics using (⟦_⟧; observe)
open import HEP.Semantics.Dependence using (cutflow-sites; cutKey)
open import HEP.Semantics.Core
  using (counts-of; rows; rowAt; core-rows; core-fills; only-fills; fillEmission)
open import HEP.Semantics.Bridge
open import HEP.Semantics.Reads using (pull-reads; rename-eval)
open import HEP.Semantics.Arrow using (run-along)
open import HEP.Core.Reducer
open import HEP.Core.Program using (run; runStream; pickHist; pickCut; histState; cutState;
                                    module Moments; module Cuts; Emission; emission;
                                    moments; counts; entry)
open import HEP.Core.Elaborate using (elaborate; elaborateAt)
open import HEP.Category.Fold using (BinMoments)

private variable
  Γ : Schema

------------------------------------------------------------------------
-- B. Fills
------------------------------------------------------------------------

FillM : CommutativeMonoid 0ℓ 0ℓ
FillM = ++-commutativeMonoid {A = FillRecord}

histFill : ∀ {Γ} → String → Axis → Expr Γ num → Universe → ℚ → Row Γ → List FillRecord
histFill path x e u w r = mkFill path u x (evalExpr u r e) w ∷ []

tallyFill : ∀ {Γ} → ℕ → String → Expr Γ bool → Universe → ℚ → Row Γ → List FillRecord
tallyFill _ _ _ _ _ _ = []

module Fill = Translate FillM histFill tallyFill

-- Its leaves do not see a renaming, so arrows act on it by precomposition.
module FillT = Fill.Transport
  (λ ρ s x e u w r →
     ↭-reflexive (cong (λ v → mkFill s u x v w ∷ []) (rename-eval u ρ r _ (pull-reads ρ r) e)))
  (λ _ _ _ _ _ _ _ → ↭-refl)

fills-failed : (a : Analysis Γ) → ∀ p n m u w → m u ≡ (w , nothing)
             → Fill.see (Fill.translate a) p n m u ≡ []
fills-failed a p n m u w q = ↭-empty-inv (Fill.failed a p n m u w q)

fills : (a : Analysis Γ) → ∀ p n m u w r → m u ≡ (w , just r)
      → Fill.see (Fill.translate a) p n m u ≡ ⟦ a ⟧ (mkCtx r p w u)
fills empty p n m u w r q = refl
fills (a ∥ b) p n m u w r q =
  cong₂ _++_ (fills a p n m u w r q) (fills b p _ m u w r q)
fills (channel s a) p n m u w r q = fills a (joinPath p s) n m u w r q
fills (guard c a) p n m u w r q with evalExpr u r c | where-at c {m} u q
... | true  | at = fills a p n (bind (where′ c) m) u w r at
... | false | at = fills-failed a p n (bind (where′ c) m) u w at
fills (letᵃ es a) p n m u w r q =
  fills a p n (bind (let′ es) m) u w _ (let-at es {m} u q)
fills (along f a) p n m u w r q =
  fills a p n (bind (arrow′ f) m) u w _ (arrow-at f {m} u q)
fills (tally name c) p n m u w r q =
  Fill.local (Fill.translate (tally name c)) p n {m = m} {m′ = point w (just r)} u q
fills (withSF k v a) p n m u w r q =
  fills a p n (bind (weigh′ v) m) u (w * evalExpr u r v) r (weigh-at v {m} u q)
fills (hist1D h x e) p n m u w r q =
  Fill.local (Fill.translate (hist1D h x e)) p n {m = m} {m′ = point w (just r)} u q
fills (each {fs} c es a) p n m u w r q =
  trans (Fill.local (Fill.translate (each c es a)) p n {m = m} {m′ = point w (just r)} u q)
        (over (lookupRow r c))
  where
    input = λ o → innerRow {fs} o (bindRow (evalExprs u r es) r)

    over : ∀ os
         → foldr (λ o s → Fill.see (Fill.translate a) p n (point w (just (input o))) u ++ s) [] os
           ≡ concatMap (λ o → ⟦ a ⟧ (mkCtx (input o) p w u)) os
    over []       = refl
    over (o ∷ os) =
      cong₂ _++_ (fills a p n (point w (just (input o))) u w (input o) refl) (over os)

-- What the translation gives for one event in one universe.
fillsOf : Analysis Γ → Universe → Event Γ → List FillRecord
fillsOf a u e = Fill.see (Fill.translate a) "" 0 (point (weight e) (just (row e))) u

fillsOf-eval : (a : Analysis Γ) → ∀ u e
             → fillsOf a u e ≡ ⟦ a ⟧ (mkCtx (row e) "" (weight e) u)
fillsOf-eval a u e =
  fills a "" 0 (point (weight e) (just (row e))) u (weight e) (row e) refl

fills-evalUnder : (a : Analysis Γ) → ∀ vs e
                → evalUnder vs a e ≡ concatMap (λ u → fillsOf a u e) (universes vs)
fills-evalUnder a vs e = concatMap-cong (λ u → sym (fillsOf-eval a u e)) (universes vs)

fills-evalStreamUnder
  : (a : Analysis Γ) → ∀ vs es
  → evalStreamUnder vs a es
    ≡ concatMap (λ e → concatMap (λ u → fillsOf a u e) (universes vs)) es
fills-evalStreamUnder a vs es = concatMap-cong (fills-evalUnder a vs) es

-- Hence every yield.
fills-observe
  : (a : Analysis Γ) → ∀ vs (f : FillRecord → ℚ) es
  → observe f (evalStreamUnder vs a es)
    ≡ observe f (concatMap (λ e → concatMap (λ u → fillsOf a u e) (universes vs)) es)
fills-observe a vs f es = cong (observe f) (fills-evalStreamUnder a vs es)

------------------------------------------------------------------------
-- C. Cutflow, row by row by position
------------------------------------------------------------------------

private
  0# : Counts
  0# = Reducer.ε countsR

  _⊕_ : Counts → Counts → Counts
  _⊕_ = Reducer._∙_ countsR

-- Row number to counts, added row by row.
Table : Set
Table = ℕ → Counts

εᵗ : Table
εᵗ _ = 0#

infixr 5 _⊕ᵗ_

_⊕ᵗ_ : Table → Table → Table
(f ⊕ᵗ g) k = f k ⊕ g k

TableM : CommutativeMonoid 0ℓ 0ℓ
TableM = record
  { Carrier = Table
  ; _≈_     = λ f g → ∀ k → f k ≡ g k
  ; _∙_     = _⊕ᵗ_
  ; ε       = εᵗ
  ; isCommutativeMonoid = record
    { isMonoid = record
      { isSemigroup = record
        { isMagma = record
          { isEquivalence = record
            { refl  = λ _ → refl
            ; sym   = λ p k → sym (p k)
            ; trans = λ p q k → trans (p k) (q k)
            }
          ; ∙-cong = λ p q k → cong₂ _⊕_ (p k) (q k)
          }
        ; assoc = λ f g h k → Reducer.assoc countsR (f k) (g k) (h k)
        }
      ; identity = (λ f k → Reducer.identityˡ countsR (f k)) , (λ f k → Cuts.identityʳ (f k))
      }
    ; comm = λ f g k → Reducer.comm countsR (f k) (g k)
    }
  }

histCut : ∀ {Γ} → String → Axis → Expr Γ num → Universe → ℚ → Row Γ → Table
histCut _ _ _ _ _ _ = εᵗ

-- A tally puts one pass or one fail, with the weight at this point, in its row.
tallyCut : ∀ {Γ} → ℕ → String → Expr Γ bool → Universe → ℚ → Row Γ → Table
tallyCut n _ c u w r k =
  if n ≡ᵇ k
  then (if evalExpr u r c then mkCounts 1 0 w 0ℚ else mkCounts 0 1 0ℚ w)
  else 0#

module Cut = Translate TableM histCut tallyCut

module CutT = Cut.Transport
  (λ _ _ _ _ _ _ _ _ → refl)
  (λ ρ n p c u w r k →
     cong (λ q → if n ≡ᵇ k then (if q then mkCounts 1 0 w 0ℚ else mkCounts 0 1 0ℚ w) else 0#)
          (rename-eval u ρ r _ (pull-reads ρ r) c))

private
  entry-weighted : ∀ w q → (if q then mkCounts 1 0 w 0ℚ else mkCounts 0 1 0ℚ w)
                           ≡ Reducer.act countsR w (entry counts q)
  entry-weighted w true  =
    cong₂ (mkCounts 1 0) (sym (ℚP.*-identityʳ w)) (sym (ℚP.*-zeroʳ w))
  entry-weighted w false =
    cong₂ (mkCounts 0 1) (sym (ℚP.*-zeroʳ w)) (sym (ℚP.*-identityʳ w))

-- First against the cut emissions of the core.
cut-run : (a : Analysis Γ) → ∀ p n m u w r → m u ≡ (w , just r) → ∀ k
        → Cut.see (Cut.translate a) p n m u k
          ≡ cutState k (run u r w (elaborateAt p n a))
cut-run empty p n m u w r q k = refl
cut-run (a ∥ b) p n m u w r q k =
  trans (cong₂ _⊕_ (cut-run a p n m u w r q k)
          (trans (cut-run b p _ m u w r q k)
                 (cong (λ s → cutState k (run u r w (elaborateAt p (n + s) b)))
                       (Cut.sites-cutSites a p))))
        (sym (Cuts.reduce-++ (pickCut k) (run u r w (elaborateAt p n a)) _))
cut-run (channel s a) p n m u w r q k = cut-run a (joinPath p s) n m u w r q k
cut-run (guard c a) p n m u w r q k with evalExpr u r c | where-at c {m} u q
... | true  | at = cut-run a p n (bind (where′ c) m) u w r at k
... | false | at = Cut.failed a p n (bind (where′ c) m) u w at k
cut-run (tally name c) p n m u w r q k =
  trans (cong (λ t → t k)
          (Cut.local (Cut.translate (tally name c)) p n {m = m} {m′ = point w (just r)} u q))
    (trans (cong (λ z → if n ≡ᵇ k then z else 0#) (entry-weighted w (evalExpr u r c)))
           (sym (Cuts.identityʳ _)))
cut-run (withSF x v a) p n m u w r q k =
  cut-run a p n (bind (weigh′ v) m) u (w * evalExpr u r v) r (weigh-at v {m} u q) k
cut-run (letᵃ es a) p n m u w r q k =
  cut-run a p n (bind (let′ es) m) u w _ (let-at es {m} u q) k
cut-run (along f a) p n m u w r q k =
  trans (cut-run a p n (bind (arrow′ f) m) u w _ (arrow-at f {m} u q) k)
        (sym (cong (cutState k) (run-along f (elaborateAt p n a) u r w)))
cut-run (hist1D h x e) p n m u w r q k =
  trans (cong (λ t → t k)
          (Cut.local (Cut.translate (hist1D h x e)) p n {m = m} {m′ = point w (just r)} u q))
        (sym (Reducer.identityˡ countsR 0#))
cut-run (each {fs} c es a) p n m u w r q k =
  trans (cong (λ t → t k)
          (Cut.local (Cut.translate (each c es a)) p n {m = m} {m′ = point w (just r)} u q))
        (over (lookupRow r c))
  where
    input = λ o → innerRow {fs} o (bindRow (evalExprs u r es) r)
    emit  = λ o → run u (input o) w (elaborateAt p n a)

    over : ∀ os
         → foldr (λ o s → Cut.see (Cut.translate a) p n (point w (just (input o))) u ⊕ᵗ s) εᵗ os k
           ≡ cutState k (concatMap emit os)
    over []       = refl
    over (o ∷ os) =
      trans (cong₂ _⊕_ (cut-run a p n (point w (just (input o))) u w (input o) refl k) (over os))
            (sym (Cuts.reduce-++ (pickCut k) (emit o) (concatMap emit os)))

-- Each row is that row of the reference cutflow, whether the event is there
-- (`q` true) or has failed an earlier cut (`q` false).
cut-row : (a : Analysis Γ) → ∀ p n m u w r q → m u ≡ (w , (if q then just r else nothing))
        → ∀ k → Cut.see (Cut.translate a) p n m u k
                ≡ rowAt n (rows (foldAnalysis cutflowAlg a (mkCutCtx r p w u q))) k
cut-row a p n m u w r true  e k = trans (cut-run a p n m u w r e k) (core-rows a p n r w u k)
cut-row a p n m u w r false e k =
  trans (Cut.failed a p n m u w e k)
        (core-rows (guard (litB false) a) p n r w u k)

private
  tabulated : ∀ (l : List Counts) → l ≡ applyUpTo (rowAt 0 l) (length l)
  tabulated []      = refl
  tabulated (x ∷ l) = cong (x ∷_) (tabulated l)

  upTo-cong : ∀ {f g : Table} → (∀ k → f k ≡ g k) → ∀ n → applyUpTo f n ≡ applyUpTo g n
  upTo-cong p zero    = refl
  upTo-cong p (suc n) = cong₂ _∷_ (p 0) (upTo-cong (λ k → p (suc k)) n)

-- All the rows at once: there are as many as cut sites.
cut-table : (a : Analysis Γ) → ∀ p m u w r q → m u ≡ (w , (if q then just r else nothing))
          → rows (foldAnalysis cutflowAlg a (mkCutCtx r p w u q))
            ≡ applyUpTo (Cut.see (Cut.translate a) p 0 m u) (length (cutSites p a))
cut-table a p m u w r q e =
  trans (tabulated (rows cf))
    (trans (cong (applyUpTo (rowAt 0 (rows cf))) sites)
           (upTo-cong (λ k → sym (cut-row a p 0 m u w r q e k)) (length (cutSites p a))))
  where
    cf = foldAnalysis cutflowAlg a (mkCutCtx r p w u q)

    sites : length (rows cf) ≡ length (cutSites p a)
    sites = trans (length-map counts-of cf)
      (trans (sym (length-map cutKey cf)) (cong length (cutflow-sites a r p w u q)))

-- What the translation gives for one event in one universe.
cutOf : Analysis Γ → Universe → Event Γ → Table
cutOf a u e = Cut.see (Cut.translate a) "" 0 (point (weight e) (just (row e))) u

-- The rows of several universes, one block after another.
blocks : ℕ → List Universe → (Universe → Table) → List Counts
blocks n us f = concatMap (λ u → applyUpTo (f u) n) us

cut-cutflowUnder
  : (a : Analysis Γ) → ∀ vs e
  → rows (cutflowUnder vs a e)
    ≡ blocks (length (cutSites "" a)) (universes vs) (λ u → cutOf a u e)
cut-cutflowUnder a vs e =
  trans (map-concatMap counts-of _ (universes vs))
    (concatMap-cong
      (λ u → cut-table a "" (point (weight e) (just (row e))) u (weight e) (row e) true refl)
      (universes vs))

private
  rows-zip : ∀ t s → rows (zipWith mergeCutEntry t s) ≡ zipWith _⊕_ (rows t) (rows s)
  rows-zip []      s       = refl
  rows-zip (_ ∷ t) []      = refl
  rows-zip (_ ∷ t) (_ ∷ s) = cong (_ ∷_) (rows-zip t s)

  zip-upTo : ∀ n (f g : Table) xs ys
           → zipWith _⊕_ (applyUpTo f n ++ xs) (applyUpTo g n ++ ys)
             ≡ applyUpTo (f ⊕ᵗ g) n ++ zipWith _⊕_ xs ys
  zip-upTo zero    f g xs ys = refl
  zip-upTo (suc n) f g xs ys =
    cong (_ ∷_) (zip-upTo n (λ k → f (suc k)) (λ k → g (suc k)) xs ys)

  zip-blocks : ∀ n us (f g : Universe → Table)
             → zipWith _⊕_ (blocks n us f) (blocks n us g)
               ≡ blocks n us (λ u → f u ⊕ᵗ g u)
  zip-blocks n []       f g = refl
  zip-blocks n (u ∷ us) f g =
    trans (zip-upTo n (f u) (g u) (blocks n us f) (blocks n us g))
          (cong (applyUpTo (f u ⊕ᵗ g u) n ++_) (zip-blocks n us f g))

  blocks-cong : ∀ n us {f g : Universe → Table} → (∀ u k → f u k ≡ g u k)
              → blocks n us f ≡ blocks n us g
  blocks-cong n us p = concatMap-cong (λ u → upTo-cong (p u) n) us

-- Over a stream (of at least one event: with none there are no rows), each row
-- is the sum over the events.
cut-cutflowStream
  : (a : Analysis Γ) → ∀ e es
  → rows (cutflowStream a (e ∷ es))
    ≡ blocks (length (cutSites "" a)) (universes (variations a))
             (λ u → foldr (λ e′ s → cutOf a u e′ ⊕ᵗ s) εᵗ (e ∷ es))
cut-cutflowStream {Γ = Γ} a e es =
  go es (evalCutflow a e) (λ u → cutOf a u e) (cut-cutflowUnder a (variations a) e)
  where
    n  = length (cutSites "" a)
    us = universes (variations a)

    total : List (Event Γ) → Universe → Table
    total es u = foldr (λ e′ s → cutOf a u e′ ⊕ᵗ s) εᵗ es

    go : ∀ es t (f : Universe → Table) → rows t ≡ blocks n us f
       → rows (foldl (λ t e′ → zipWith mergeCutEntry t (evalCutflow a e′)) t es)
         ≡ blocks n us (λ u → f u ⊕ᵗ total es u)
    go []       t f p =
      trans p (blocks-cong n us (λ u k → sym (Cuts.identityʳ (f u k))))
    go (e′ ∷ es) t f p =
      trans (go es (zipWith mergeCutEntry t (evalCutflow a e′)) (λ u → f u ⊕ᵗ cutOf a u e′)
              (trans (rows-zip t (evalCutflow a e′))
                (trans (cong₂ (zipWith _⊕_) p (cut-cutflowUnder a (variations a) e′))
                       (zip-blocks n us f (λ u → cutOf a u e′)))))
            (blocks-cong n us
              (λ u k → Reducer.assoc countsR (f u k) (cutOf a u e′ k) (total es u k)))

------------------------------------------------------------------------
-- E. Yields and variances
------------------------------------------------------------------------

module Sum = Reduce sumℚ

private
  -- If no two terms are both non-zero, the square of the sum is the sum of the
  -- squares.
  one-fill : ∀ {A : Set} (g : A → ℚ) xs → AllPairs (λ a b → g a * g b ≡ 0ℚ) xs
           → Sum.reduce g xs * Sum.reduce g xs ≡ Sum.reduce (λ x → g x * g x) xs
  one-fill g []       []       = refl
  one-fill g (x ∷ xs) (z ∷ zs) = begin
    (g x +ℚ s) * (g x +ℚ s)
      ≡⟨ solve 2 (λ y s → (y :+ s) :* (y :+ s) := y :* y :+ ((y :* s :+ y :* s) :+ s :* s))
               refl (g x) s ⟩
    g x * g x +ℚ ((g x * s +ℚ g x * s) +ℚ s * s)
      ≡⟨ cong₂ (λ a b → g x * g x +ℚ ((a +ℚ a) +ℚ b)) (cross xs z) (one-fill g xs zs) ⟩
    g x * g x +ℚ ((0ℚ +ℚ 0ℚ) +ℚ q)
      ≡⟨ cong (g x * g x +ℚ_)
              (trans (cong (_+ℚ q) (ℚP.+-identityˡ 0ℚ)) (ℚP.+-identityˡ q)) ⟩
    g x * g x +ℚ q ∎
    where
      open ≡-Reasoning
      open +-*-Solver
      s = Sum.reduce g xs
      q = Sum.reduce (λ y → g y * g y) xs

      cross : ∀ ys → All (λ b → g x * g b ≡ 0ℚ) ys → g x * Sum.reduce g ys ≡ 0ℚ
      cross []       []       = ℚP.*-zeroʳ (g x)
      cross (b ∷ bs) (p ∷ ps) =
        trans (ℚP.*-distribˡ-+ (g x) (g b) (Sum.reduce g bs))
          (trans (cong₂ _+ℚ_ p (cross bs ps)) (ℚP.+-identityˡ 0ℚ))

-- A bin is any set of fills: a path, an axis and bin index, a variation.
module Bin (inBin : FillRecord → Bool) where

  -- What a fill puts in the bin.
  weightIn : FillRecord → ℚ
  weightIn f = if inBin f then fillWgt f else 0ℚ

  histWeight : ∀ {Γ} → String → Axis → Expr Γ num → Universe → ℚ → Row Γ → ℚ
  histWeight path x e u w r = weightIn (mkFill path u x (evalExpr u r e) w)

  tallyWeight : ∀ {Γ} → ℕ → String → Expr Γ bool → Universe → ℚ → Row Γ → ℚ
  tallyWeight _ _ _ _ _ _ = 0ℚ

  module Weight = Translate ℚP.+-0-commutativeMonoid histWeight tallyWeight

  module WeightT = Weight.Transport
    (λ ρ s x e u w r →
       cong (λ v → weightIn (mkFill s u x v w)) (rename-eval u ρ r _ (pull-reads ρ r) e))
    (λ _ _ _ _ _ _ _ → refl)

  -- `y`: the weight one event puts in the bin, from the translation.
  yield : Analysis Γ → Universe → Event Γ → ℚ
  yield a u e =
    Weight.see (Weight.translate a) "" 0 (point (weight e) (just (row e))) u

  -- The fills of the reference evaluator, one event and a stream.
  eventFills : Analysis Γ → Universe → Event Γ → List FillRecord
  eventFills a u e = ⟦ a ⟧ (mkCtx (row e) "" (weight e) u)

  streamFills : Analysis Γ → Universe → List (Event Γ) → List FillRecord
  streamFills a u = concatMap (eventFills a u)

  yield-fills : (a : Analysis Γ) → ∀ u e
              → yield a u e ≡ Sum.reduce weightIn (eventFills a u e)
  yield-fills a u e =
    trans (sym (translate-hom FillM ℚP.+-0-commutativeMonoid (Sum.reduce weightIn)
                  refl (Sum.reduce-++ weightIn)
                  histFill tallyFill histWeight tallyWeight
                  (λ s x e u w r → ℚP.+-identityʳ (histWeight s x e u w r))
                  (λ _ _ _ _ _ _ → refl)
                  a "" 0 (point (weight e) (just (row e))) u))
          (cong (Sum.reduce weightIn) (fillsOf-eval a u e))

  -- Variance with the square taken per event, and per fill.
  perEvent : Analysis Γ → Universe → List (Event Γ) → ℚ
  perEvent a u = Sum.reduce (λ e → yield a u e * yield a u e)

  perFill : Analysis Γ → Universe → List (Event Γ) → ℚ
  perFill a u es = Sum.reduce (λ f → weightIn f * weightIn f) (streamFills a u es)

  -- No two fills of the event land in the bin.
  Apart : List FillRecord → Set
  Apart = AllPairs (λ f g → weightIn f * weightIn g ≡ 0ℚ)

  -- At most one does.
  atMostOne-apart : ∀ fs → length (filterᵇ inBin fs) ≤ 1 → Apart fs
  atMostOne-apart []       _ = []
  atMostOne-apart (f ∷ fs) p with inBin f in eq
  ... | false = zero-head fs ∷ atMostOne-apart fs p
    where
      zero-head : ∀ gs → All (λ g → weightIn f * weightIn g ≡ 0ℚ) gs
      zero-head []       = []
      zero-head (g ∷ gs) =
        trans (cong (λ b → (if b then fillWgt f else 0ℚ) * weightIn g) eq)
              (ℚP.*-zeroˡ (weightIn g))
        ∷ zero-head gs
  atMostOne-apart (f ∷ fs) (s≤s p) | true = others fs p ∷ atMostOne-apart fs (up p)
    where
      up : ∀ {n} → n ≤ 0 → n ≤ 1
      up z≤n = z≤n

      others : ∀ gs → length (filterᵇ inBin gs) ≤ 0
             → All (λ g → weightIn f * weightIn g ≡ 0ℚ) gs
      others []       _ = []
      others (g ∷ gs) q with inBin g in eqg
      others (g ∷ gs) () | true
      others (g ∷ gs) q  | false =
        trans (cong (λ b → weightIn f * (if b then fillWgt g else 0ℚ)) eqg)
              (ℚP.*-zeroʳ (weightIn f))
        ∷ others gs q

  variance-apart
    : (a : Analysis Γ) → ∀ u es → All (λ e → Apart (eventFills a u e)) es
    → perEvent a u es ≡ perFill a u es
  variance-apart a u es ps =
    trans (go es ps)
          (sym (Sum.reduce-concatMap (λ f → weightIn f * weightIn f) (eventFills a u) es))
    where
      go : ∀ es → All (λ e → Apart (eventFills a u e)) es
         → perEvent a u es
           ≡ Sum.reduce (λ e → Sum.reduce (λ f → weightIn f * weightIn f) (eventFills a u e)) es
      go []       []       = refl
      go (e ∷ es) (p ∷ ps) =
        cong₂ _+ℚ_
          (trans (cong (λ y → y * y) (yield-fills a u e))
                 (one-fill weightIn (eventFills a u e) p))
          (go es ps)

-- The bins of the core: a path and a bin index. The variation is the universe
-- the program is run in.
inHist : String → ℕ → FillRecord → Bool
inHist h b f = sameHist (histPath f) h ∧ (binOf (fillAxis f) (value f) ≡ᵇ b)

private
  -- A bin of the core after a stream is a sum over the reference fills.
  core-bin : (a : Analysis Γ) → ∀ u h b es
           → histState h b (runStream u (elaborate a) es)
             ≡ Moments.reduce (λ f → pickHist h b (fillEmission f))
                              (Bin.streamFills (inHist h b) a u es)
  core-bin a u h b es =
    trans (Moments.reduce-concatMap (pickHist h b) _ es)
      (trans (Moments.reduce-cong one es)
             (sym (Moments.reduce-concatMap (λ f → pickHist h b (fillEmission f))
                                        (Bin.eventFills (inHist h b) a u) es)))
    where
      one : ∀ e → histState h b (run u (row e) (weight e) (elaborate a))
                ≡ Moments.reduce (λ f → pickHist h b (fillEmission f))
                                 (Bin.eventFills (inHist h b) a u e)
      one e =
        trans (only-fills h b (run u (row e) (weight e) (elaborate a)))
          (trans (cong (histState h b) (core-fills a "" 0 (row e) (weight e) u))
                 (Moments.reduce-map (pickHist h b) fillEmission
                                     (Bin.eventFills (inHist h b) a u e)))

  sumw-fill : ∀ h b f → BinMoments.sumw (pickHist h b (fillEmission f))
                        ≡ Bin.weightIn (inHist h b) f
  sumw-fill h b f with inHist h b f
  ... | true  = ℚP.*-identityʳ (fillWgt f)
  ... | false = refl

  sumw2-fill : ∀ h b f → BinMoments.sumw2 (pickHist h b (fillEmission f))
                         ≡ Bin.weightIn (inHist h b) f * Bin.weightIn (inHist h b) f
  sumw2-fill h b f with inHist h b f
  ... | true  = ℚP.*-identityʳ (fillWgt f * fillWgt f)
  ... | false = refl

-- Yields: the sum over events of `y` is the core's `Σw`.
sumw-yield
  : (a : Analysis Γ) → ∀ u h b es
  → Sum.reduce (Bin.yield (inHist h b) a u) es
    ≡ BinMoments.sumw (histState h b (runStream u (elaborate a) es))
sumw-yield a u h b es = sym
  (trans (cong BinMoments.sumw (core-bin a u h b es))
    (trans (Moments.reduce-hom _+ℚ_ 0ℚ BinMoments.sumw refl (λ _ _ → refl)
                  (λ f → pickHist h b (fillEmission f)) fs)
      (trans (Sum.reduce-cong {f = λ f → BinMoments.sumw (pickHist h b (fillEmission f))}
                              {g = weightIn} (sumw-fill h b) fs)
        (trans (Sum.reduce-concatMap weightIn (eventFills a u) es)
               (Sum.reduce-cong (λ e → sym (yield-fills a u e)) es)))))
  where
    open Bin (inHist h b)
    fs = streamFills a u es

-- The core's `Σw²` is the square per fill.
sumw2-perFill
  : (a : Analysis Γ) → ∀ u h b es
  → BinMoments.sumw2 (histState h b (runStream u (elaborate a) es))
    ≡ Bin.perFill (inHist h b) a u es
sumw2-perFill a u h b es =
  trans (cong BinMoments.sumw2 (core-bin a u h b es))
    (trans (Moments.reduce-hom _+ℚ_ 0ℚ BinMoments.sumw2 refl (λ _ _ → refl)
                  (λ f → pickHist h b (fillEmission f)) fs)
           (Sum.reduce-cong {f = λ f → BinMoments.sumw2 (pickHist h b (fillEmission f))}
                            {g = λ f → Bin.weightIn (inHist h b) f * Bin.weightIn (inHist h b) f}
                            (sumw2-fill h b) fs))
  where fs = Bin.streamFills (inHist h b) a u es

-- So the variance per event is the core's when each event fills the bin at most
-- once.
variance-apart-core
  : (a : Analysis Γ) → ∀ u h b es
  → All (λ e → Bin.Apart (inHist h b) (Bin.eventFills (inHist h b) a u e)) es
  → Bin.perEvent (inHist h b) a u es
    ≡ BinMoments.sumw2 (histState h b (runStream u (elaborate a) es))
variance-apart-core a u h b es p =
  trans (Bin.variance-apart (inHist h b) a u es p) (sym (sumw2-perFill a u h b es))

variance-one-fill
  : (a : Analysis Γ) → ∀ u h b es
  → All (λ e → length (filterᵇ (inHist h b) (Bin.eventFills (inHist h b) a u e)) ≤ 1) es
  → Bin.perEvent (inHist h b) a u es
    ≡ BinMoments.sumw2 (histState h b (runStream u (elaborate a) es))
variance-one-fill a u h b es p = variance-apart-core a u h b es (go es p)
  where
    open Bin (inHist h b)

    go : ∀ es → All (λ e → length (filterᵇ (inHist h b) (eventFills a u e)) ≤ 1) es
       → All (λ e → Apart (eventFills a u e)) es
    go []       []       = []
    go (e ∷ es) (p ∷ ps) = atMostOne-apart (eventFills a u e) p ∷ go es ps

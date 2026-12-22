{-# OPTIONS --without-K --safe #-}

-- Elaboration is correct, and what follows for runs over many events.
--
--   * `core-fills`: the histogram emissions of `elaborate a` are the fills of
--     the reference evaluator, one for one and in order.
--   * `core-rows`: what it adds to cutflow row `k` is line `k` of the reference
--     cutflow.
--   * `stream-++`, `stream-↭`: every output of every program merges across
--     chunks and ignores the order of the events.
--   * `≋-core`: equivalent analyses give the same histogram bins.
module HEP.Semantics.Core where

open import Data.Bool.Base using (Bool; true; false; _∧_; not; if_then_else_; T)
open import Data.List.Base using (List; []; _∷_; _++_; map; concatMap; zipWith; foldl; filterᵇ; length)
open import Data.List.Properties
  using (map-++; filter-++; length-map; ++-identityʳ; map-∘)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties
  using () renaming (map⁺ to ↭-map⁺)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.Maybe.Base using (just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≡ᵇ_)
open import Data.Product.Base using (_,_)
import Data.Nat.Properties as ℕP
open import Data.Rational.Base using (ℚ; 1ℚ; 0ℚ; _*_)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable.Core using (T?)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Algebra using (foldAnalysis)
open import HEP.DSL.Variations using (Universe)
open import HEP.DSL.Dependence using (reaches; selects; sameHist)
open import HEP.Category.Fold using (BinMoments)
open import HEP.DSL.Show using (showExpr)
open import HEP.Backend.Eval
open import HEP.Backend.Cutflow
open import HEP.Semantics using (⟦_⟧; _≋_; at)
open import HEP.Semantics.Dependence
  using (cutflow-sites; cutKey; fillsAt; retag; unreached-is-nominal; cutflow-unselected)
open import HEP.Core.Reducer
open import HEP.Core.Program
open import HEP.Core.Elaborate

private
  variable
    Γ : Schema

------------------------------------------------------------------------
-- Histograms
------------------------------------------------------------------------

isFill : Emission → Bool
isFill (emission moments _ _ _) = true
isFill (emission counts _ _ _)  = false

fillEmission : FillRecord → Emission
fillEmission f =
  emission moments (histPath f , fillAxis f) (binOf (fillAxis f) (value f))
           (Reducer.act momentsR (fillWgt f) (entry moments (value f)))

private
  split : ∀ xs ys → filterᵇ isFill (xs ++ ys) ≡ filterᵇ isFill xs ++ filterᵇ isFill ys
  split = filter-++ (λ e → T? (isFill e))

  merge : ∀ xs ys {fs gs}
        → filterᵇ isFill xs ≡ map fillEmission fs
        → filterᵇ isFill ys ≡ map fillEmission gs
        → filterᵇ isFill (xs ++ ys) ≡ map fillEmission (fs ++ gs)
  merge xs ys {fs} {gs} p q =
    trans (split xs ys) (trans (cong₂ _++_ p q) (sym (map-++ fillEmission fs gs)))

core-fills
  : ∀ (a : Analysis Γ) p n r w u
  → filterᵇ isFill (run u r w (elaborateAt p n a))
    ≡ map fillEmission (⟦ a ⟧ (mkCtx r p w u))
core-fills empty p n r w u = refl
core-fills (a ∥ b) p n r w u =
  merge (run u r w (elaborateAt p n a)) _
        (core-fills a p n r w u) (core-fills b p _ r w u)
core-fills (channel s a) p n r w u = core-fills a (joinPath p s) n r w u
core-fills (when c a) p n r w u with evalExpr u r c
... | true  = core-fills a p (suc n) r w u
... | false = refl
core-fills (branch c t f) p n r w u with evalExpr u r c
... | true  =
  trans (cong (filterᵇ isFill) (++-identityʳ (run u r w (elaborateAt p (suc n) t))))
        (core-fills t p (suc n) r w u)
... | false = core-fills f p _ r w u
core-fills (withSF k v a) p n r w u = core-fills a p n r (w * evalExpr u r v) u
core-fills (hist1D h x e) p n r w u = refl
core-fills (each {fs} c es a) p n r w u = over (lookupRow r c)
  where
    r′ = bindRow (evalExprs u r es) r

    over : ∀ os
         → filterᵇ isFill
             (concatMap (λ o → run u (innerRow {fs} o r′) w (elaborateAt p n a)) os)
           ≡ map fillEmission
               (concatMap (λ o → ⟦ a ⟧ (mkCtx (innerRow {fs} o r′) p w u)) os)
    over []       = refl
    over (o ∷ os) =
      merge (run u (innerRow {fs} o r′) w (elaborateAt p n a)) _
            (core-fills a p n (innerRow {fs} o r′) w u) (over os)

------------------------------------------------------------------------
-- Cutflows
------------------------------------------------------------------------

counts-of : CutEntry → Counts
counts-of c = mkCounts (passN c) (failN c) (passW c) (failW c)

rows : List CutEntry → List Counts
rows = map counts-of

private
  0# : Counts
  0# = Reducer.ε countsR

  _∙_ : Counts → Counts → Counts
  _∙_ = Reducer._∙_ countsR

-- Row `k` of `xs` placed from row `n` onwards, zero elsewhere.
rowAt : ℕ → List Counts → ℕ → Counts
rowAt zero    []       k       = 0#
rowAt zero    (x ∷ xs) zero    = x
rowAt zero    (x ∷ xs) (suc k) = rowAt zero xs k
rowAt (suc n) xs       zero    = 0#
rowAt (suc n) xs       (suc k) = rowAt n xs k

private
  rowAt-[] : ∀ n k → rowAt n [] k ≡ 0#
  rowAt-[] zero    k       = refl
  rowAt-[] (suc n) zero    = refl
  rowAt-[] (suc n) (suc k) = rowAt-[] n k

  rowAt-one : ∀ n x k → rowAt n (x ∷ []) k ≡ (if n ≡ᵇ k then x else 0#)
  rowAt-one zero    x zero    = refl
  rowAt-one zero    x (suc k) = refl
  rowAt-one (suc n) x zero    = refl
  rowAt-one (suc n) x (suc k) = rowAt-one n x k

  rowAt-∷ : ∀ n x xs k → rowAt n (x ∷ xs) k ≡ rowAt n (x ∷ []) k ∙ rowAt (suc n) xs k
  rowAt-∷ zero x xs zero    = sym (Cuts.identityʳ x)
  rowAt-∷ zero x xs (suc k) = sym (Reducer.identityˡ countsR (rowAt zero xs k))
  rowAt-∷ (suc n) x xs zero    = sym (Reducer.identityˡ countsR 0#)
  rowAt-∷ (suc n) x xs (suc k) = rowAt-∷ n x xs k

  rowAt-++ : ∀ n xs ys k
           → rowAt n (xs ++ ys) k ≡ rowAt n xs k ∙ rowAt (n + length xs) ys k
  rowAt-++ n [] ys k rewrite ℕP.+-identityʳ n | rowAt-[] n k =
    sym (Reducer.identityˡ countsR (rowAt n ys k))
  rowAt-++ n (x ∷ xs) ys k rewrite ℕP.+-suc n (length xs) =
    trans (rowAt-∷ n x (xs ++ ys) k)
      (trans (cong (rowAt n (x ∷ []) k ∙_) (rowAt-++ (suc n) xs ys k))
        (trans (sym (Reducer.assoc countsR (rowAt n (x ∷ []) k) _ _))
               (cong (_∙ rowAt (suc (n + length xs)) ys k) (sym (rowAt-∷ n x xs k)))))

  rowAt-zeros : ∀ n {xs} → All (_≡ 0#) xs → ∀ k → rowAt n xs k ≡ 0#
  rowAt-zeros n [] k = rowAt-[] n k
  rowAt-zeros n {x ∷ xs} (refl ∷ z) k =
    trans (rowAt-∷ n 0# xs k)
      (trans (cong₂ _∙_ (trans (rowAt-one n 0# k) (same (n ≡ᵇ k)))
                        (rowAt-zeros (suc n) z k))
             (Reducer.identityˡ countsR 0#))
    where
      same : ∀ b → (if b then 0# else 0#) ≡ 0#
      same true  = refl
      same false = refl

  cutflow : Analysis Γ → CutCtx Γ → List CutEntry
  cutflow = foldAnalysis cutflowAlg

  -- Cutflows of the objects of an `each` are added line by line.
  rows-merge : ∀ t s → rows (zipWith mergeCutEntry t s) ≡ zipWith _∙_ (rows t) (rows s)
  rows-merge []      s       = refl
  rows-merge (_ ∷ t) []      = refl
  rows-merge (_ ∷ t) (_ ∷ s) = cong (_ ∷_) (rows-merge t s)

  zip-zeros : ∀ {xs ys} → All (_≡ 0#) xs → All (_≡ 0#) ys
            → All (_≡ 0#) (zipWith _∙_ xs ys)
  zip-zeros []         _          = []
  zip-zeros (_ ∷ _)    []         = []
  zip-zeros (refl ∷ a) (refl ∷ b) = Reducer.identityˡ countsR 0# ∷ zip-zeros a b

  zip-length : ∀ (xs ys : List Counts) → length xs ≡ length ys
             → length (zipWith _∙_ xs ys) ≡ length xs
  zip-length []       []       _ = refl
  zip-length (_ ∷ xs) (_ ∷ ys) e = cong suc (zip-length xs ys (ℕP.suc-injective e))

  rowAt-zip : ∀ n xs ys k → length xs ≡ length ys
            → rowAt n (zipWith _∙_ xs ys) k ≡ rowAt n xs k ∙ rowAt n ys k
  rowAt-zip zero    []       []       k       _ = sym (Reducer.identityˡ countsR 0#)
  rowAt-zip zero    (_ ∷ _)  (_ ∷ _)  zero    _ = refl
  rowAt-zip zero    (_ ∷ xs) (_ ∷ ys) (suc k) e =
    rowAt-zip zero xs ys k (ℕP.suc-injective e)
  rowAt-zip (suc n) xs ys zero    _ = sym (Reducer.identityˡ countsR 0#)
  rowAt-zip (suc n) xs ys (suc k) e = rowAt-zip n xs ys k e

  -- Behind a failed cut every line is zero.
  unreached : ∀ (a : Analysis Γ) p r w u
            → All (_≡ 0#) (rows (cutflow a (mkCutCtx r p w u false)))
  join : ∀ xs ys → All (_≡ 0#) (rows xs) → All (_≡ 0#) (rows ys)
       → All (_≡ 0#) (rows (xs ++ ys))
  join xs ys a b rewrite map-++ counts-of xs ys = ++⁺ a b

  unreached empty p r w u = []
  unreached (a ∥ b) p r w u =
    join (cutflow a (mkCutCtx r p w u false)) _ (unreached a p r w u) (unreached b p r w u)
  unreached (channel s a) p r w u = unreached a (joinPath p s) r w u
  unreached (when c a) p r w u = refl ∷ unreached a p r w u
  unreached (branch c t f) p r w u =
    refl ∷ join (cutflow t (mkCutCtx r p w u false)) _
                (unreached t p r w u) (unreached f p r w u)
  unreached (withSF k v a) p r w u = unreached a p r (w * evalExpr u r v) u
  unreached (hist1D h x e) p r w u = []
  unreached (each {fs} c es a) p r w u =
    over (lookupRow r c) _ (unreached a p (innerRow {fs} zeroObj r′) w u)
    where
      r′ = bindRow (evalExprs u r es) r

      body : ORow fs → List CutEntry
      body o = cutflow a (mkCutCtx (innerRow {fs} o r′) p w u false)

      over : ∀ os t → All (_≡ 0#) (rows t)
           → All (_≡ 0#) (rows (foldl (λ t o → zipWith mergeCutEntry t (body o)) t os))
      over []       t z = z
      over (o ∷ os) t z =
        over os (zipWith mergeCutEntry t (body o))
          (subst (All (_≡ 0#)) (sym (rows-merge t (body o)))
                 (zip-zeros z (unreached a p (innerRow {fs} o r′) w u)))

  sites-length : ∀ (a : Analysis Γ) p r w u m
               → length (rows (cutflow a (mkCutCtx r p w u m))) ≡ length (cutSites p a)
  sites-length a p r w u m =
    trans (length-map counts-of (cutflow a (mkCutCtx r p w u m)))
      (trans (sym (length-map cutKey (cutflow a (mkCutCtx r p w u m))))
             (cong length (cutflow-sites a r p w u m)))

  -- The emission beside a cut is that cut's line.
  line : ∀ u path name w q
       → Reducer.act countsR w (entry counts q)
         ≡ counts-of (cutEntry u path name w true q)
  line u path name w true  =
    cong₂ (mkCounts 1 0) (ℚP.*-identityʳ w) (ℚP.*-zeroʳ w)
  line u path name w false =
    cong₂ (mkCounts 0 1) (ℚP.*-zeroʳ w) (ℚP.*-identityʳ w)

  at-cut : ∀ n k u path name w q
         → cutState k (emission counts n 0 (Reducer.act countsR w (entry counts q)) ∷ [])
           ≡ rowAt n (counts-of (cutEntry u path name w true q) ∷ []) k
  at-cut n k u path name w q =
    trans (Cuts.identityʳ _)
      (trans (cong (λ x → if n ≡ᵇ k then x else 0#) (line u path name w q))
             (sym (rowAt-one n _ k)))

  split-cuts : ∀ k xs ys → cutState k (xs ++ ys) ≡ cutState k xs ∙ cutState k ys
  split-cuts k = Cuts.reduce-++ (pickCut k)

core-rows
  : ∀ (a : Analysis Γ) p n r w u k
  → cutState k (run u r w (elaborateAt p n a))
    ≡ rowAt n (rows (foldAnalysis cutflowAlg a (mkCutCtx r p w u true))) k
private
  -- Two parts in a row, the second placed after the first one's cuts.
  both : ∀ (a b : Analysis Γ) n r p w u k q q′ xs ys
       → cutState k xs ≡ rowAt n (rows (cutflow a (mkCutCtx r p w u q))) k
       → cutState k ys
         ≡ rowAt (n + length (cutSites p a)) (rows (cutflow b (mkCutCtx r p w u q′))) k
       → cutState k (xs ++ ys)
         ≡ rowAt n (rows (cutflow a (mkCutCtx r p w u q)
                           ++ cutflow b (mkCutCtx r p w u q′))) k
  both a b n r p w u k q q′ xs ys eqa eqb =
    trans (split-cuts k xs ys)
      (trans (cong₂ _∙_ eqa
                (trans eqb (cong (λ l → rowAt (n + l) (rows B) k)
                                 (sym (sites-length a p r w u q)))))
        (trans (sym (rowAt-++ n (rows A) (rows B) k))
               (cong (λ l → rowAt n l k) (sym (map-++ counts-of A B)))))
    where
      A = cutflow a (mkCutCtx r p w u q)
      B = cutflow b (mkCutCtx r p w u q′)

  -- A guarded part: what it would emit if the guard passes, nothing otherwise.
  guarded : ∀ (a : Analysis Γ) p n r w u k (q : Bool)
          → cutState k (run u r w (elaborateAt p n a))
            ≡ rowAt n (rows (cutflow a (mkCutCtx r p w u true))) k
          → cutState k (if q then run u r w (elaborateAt p n a) else [])
            ≡ rowAt n (rows (cutflow a (mkCutCtx r p w u q))) k
  guarded a p n r w u k true  eq = eq
  guarded a p n r w u k false eq = sym (rowAt-zeros n (unreached a p r w u) k)

  -- One cut's line followed by what is below it.
  after : ∀ n k u path name w q xs below
        → cutState k xs ≡ rowAt (suc n) (rows below) k
        → cutState k (emission counts n 0 (Reducer.act countsR w (entry counts q)) ∷ xs)
          ≡ rowAt n (rows (cutEntry u path name w true q ∷ below)) k
  after n k u path name w q xs below eq =
    trans (split-cuts k (emission counts n 0 _ ∷ []) xs)
      (trans (cong₂ _∙_ (at-cut n k u path name w q) eq)
             (sym (rowAt-∷ n _ (rows below) k)))

core-rows empty p n r w u k = sym (rowAt-[] n k)
core-rows (a ∥ b) p n r w u k =
  both a b n r p w u k true true (run u r w (elaborateAt p n a)) _
       (core-rows a p n r w u k) (core-rows b p _ r w u k)
core-rows (channel s a) p n r w u k = core-rows a (joinPath p s) n r w u k
core-rows (when c a) p n r w u k =
  after n k u p (showExpr c) w (evalExpr u r c)
        (if evalExpr u r c then run u r w (elaborateAt p (suc n) a) else [])
        (cutflow a (mkCutCtx r p w u (evalExpr u r c)))
        (guarded a p (suc n) r w u k (evalExpr u r c) (core-rows a p (suc n) r w u k))
core-rows (branch c t f) p n r w u k =
  after n k u p (showExpr c) w q
    ((if q then run u r w (elaborateAt p (suc n) t) else [])
       ++ (if not q then run u r w (elaborateAt p m f) else []))
    (cutflow t (mkCutCtx r p w u q) ++ cutflow f (mkCutCtx r p w u (not q)))
    (both t f (suc n) r p w u k q (not q)
          (if q then run u r w (elaborateAt p (suc n) t) else [])
          (if not q then run u r w (elaborateAt p m f) else [])
          (guarded t p (suc n) r w u k q (core-rows t p (suc n) r w u k))
          (guarded f p m r w u k (not q) (core-rows f p m r w u k)))
  where
    q = evalExpr u r c
    m = suc n + length (cutSites p t)
core-rows (withSF x v a) p n r w u k = core-rows a p n r (w * evalExpr u r v) u k
core-rows (hist1D h x e) p n r w u k = sym (rowAt-[] n k)
core-rows (each {fs} c es a) p n r w u k =
  sym (trans (over (lookupRow r c) start (sites-length a p r₀ w u false))
        (trans (cong (_∙ cutState k (concatMap emit (lookupRow r c)))
                     (rowAt-zeros n (unreached a p r₀ w u) k))
               (Reducer.identityˡ countsR _)))
  where
    r′    = bindRow (evalExprs u r es) r
    r₀    = innerRow {fs} zeroObj r′
    start = cutflow a (mkCutCtx r₀ p w u false)

    body : ORow fs → List CutEntry
    body o = cutflow a (mkCutCtx (innerRow {fs} o r′) p w u true)

    emit : ORow fs → List Emission
    emit o = run u (innerRow {fs} o r′) w (elaborateAt p n a)

    over : ∀ os t → length (rows t) ≡ length (cutSites p a)
         → rowAt n (rows (foldl (λ t o → zipWith mergeCutEntry t (body o)) t os)) k
           ≡ rowAt n (rows t) k ∙ cutState k (concatMap emit os)
    over []       t _ = sym (Cuts.identityʳ _)
    over (o ∷ os) t e =
      trans (over os (zipWith mergeCutEntry t (body o))
                  (trans (cong length (rows-merge t (body o)))
                         (trans (zip-length (rows t) (rows (body o)) same) e)))
        (trans (cong (_∙ rest)
                  (trans (cong (λ l → rowAt n l k) (rows-merge t (body o)))
                    (trans (rowAt-zip n (rows t) (rows (body o)) k same)
                      (cong (rowAt n (rows t) k ∙_)
                            (sym (core-rows a p n (innerRow {fs} o r′) w u k))))))
          (trans (Reducer.assoc countsR (rowAt n (rows t) k) _ _)
                 (cong (rowAt n (rows t) k ∙_)
                       (sym (split-cuts k (emit o) (concatMap emit os))))))
      where
        rest = cutState k (concatMap emit os)
        same : length (rows t) ≡ length (rows (body o))
        same = trans e (sym (sites-length a p (innerRow {fs} o r′) w u true))

------------------------------------------------------------------------
-- Streams of events: facts about every program and every output
------------------------------------------------------------------------

module _ (R : Reducer) (pick : Emission → Reducer.State R) where
  open Reducer R using () renaming (_∙_ to _⊕_)
  open Reduce R

  stream-++ : ∀ u (p : Program Γ) xs ys
            → reduce pick (runStream u p (xs ++ ys))
              ≡ reduce pick (runStream u p xs) ⊕ reduce pick (runStream u p ys)
  stream-++ u p xs ys =
    trans (reduce-concatMap pick _ (xs ++ ys))
      (trans (reduce-++ _ xs ys)
             (sym (cong₂ _⊕_ (reduce-concatMap pick _ xs) (reduce-concatMap pick _ ys))))

  stream-↭ : ∀ u (p : Program Γ) {xs ys} → xs ↭ ys
           → reduce pick (runStream u p xs) ≡ reduce pick (runStream u p ys)
  stream-↭ u p {xs} {ys} q =
    trans (reduce-concatMap pick _ xs)
      (trans (reduce-↭ _ q) (sym (reduce-concatMap pick _ ys)))

-- The cutflow of a stream, row by row.
core-cutflow
  : ∀ (a : Analysis Γ) u k es
  → cutState k (runStream u (elaborate a) es)
    ≡ Cuts.reduce
        (λ e → rowAt 0 (rows (foldAnalysis cutflowAlg a
                                (mkCutCtx (row e) "" (weight e) u true))) k) es
core-cutflow a u k es =
  trans (Cuts.reduce-concatMap (pickCut k) _ es)
        (Cuts.reduce-cong (λ e → core-rows a "" 0 (row e) (weight e) u k) es)

-- Cut emissions never touch a histogram.
only-fills : ∀ h b es → histState h b es ≡ histState h b (filterᵇ isFill es)
only-fills h b = Moments.reduce-filter (pickHist h b) isFill none
  where
    none : ∀ e → isFill e ≡ false → pickHist h b e ≡ Reducer.ε momentsR
    none (emission counts _ _ _) _ = refl

-- Equivalent analyses fill the same bins through the core, event by event.
≋-core : ∀ {a a′ : Analysis Γ} → a ≋ a′ → ∀ u h b es
       → histState h b (runStream u (elaborate a) es)
         ≡ histState h b (runStream u (elaborate a′) es)
≋-core {a = a} {a′} eq u h b es =
  trans (Moments.reduce-concatMap (pickHist h b) _ es)
    (trans (Moments.reduce-cong one es)
           (sym (Moments.reduce-concatMap (pickHist h b) _ es)))
  where
    fills : ∀ x e → histState h b (run u (row e) (weight e) (elaborate x))
          ≡ histState h b (map fillEmission (⟦ x ⟧ (mkCtx (row e) "" (weight e) u)))
    fills x e =
      trans (only-fills h b (run u (row e) (weight e) (elaborate x)))
            (cong (histState h b) (core-fills x "" 0 (row e) (weight e) u))

    one : ∀ e → histState h b (run u (row e) (weight e) (elaborate a))
              ≡ histState h b (run u (row e) (weight e) (elaborate a′))
    one e =
      trans (fills a e)
        (trans (Moments.reduce-↭ (pickHist h b) (↭-map⁺ fillEmission (at eq _)))
               (sym (fills a′ e)))

------------------------------------------------------------------------
-- What a variation cannot reach, it leaves alone
------------------------------------------------------------------------

-- A variation that does not reach a histogram leaves every bin of it nominal.
core-unreached
  : ∀ (a : Analysis Γ) v h → reaches a v h ≡ false → ∀ b es
  → histState h b (runStream (just v) (elaborate a) es)
    ≡ histState h b (runStream nothing (elaborate a) es)
core-unreached a v h q b es =
  trans (Moments.reduce-concatMap (pickHist h b) _ es)
    (trans (Moments.reduce-cong one es)
           (sym (Moments.reduce-concatMap (pickHist h b) _ es)))
  where
    pick : FillRecord → BinMoments ℚ
    pick f = pickHist h b (fillEmission f)

    -- Fills of other histograms add nothing.
    atHist : ∀ fs → Moments.reduce pick fs ≡ Moments.reduce pick (fillsAt h fs)
    atHist = Moments.reduce-filter pick (λ f → sameHist (histPath f) h) elsewhere
      where
        elsewhere : ∀ f → sameHist (histPath f) h ≡ false → pick f ≡ Reducer.ε momentsR
        elsewhere f miss =
          cong (λ s → if s ∧ (binOf (fillAxis f) (value f) ≡ᵇ b)
                      then Reducer.act momentsR (fillWgt f) (entry moments (value f))
                      else Reducer.ε momentsR) miss

    fillsOf : Universe → Event _ → List FillRecord
    fillsOf u e = ⟦ a ⟧ (mkCtx (row e) "" (weight e) u)

    fills : ∀ u e → histState h b (run u (row e) (weight e) (elaborate a))
          ≡ Moments.reduce pick (fillsAt h (⟦ a ⟧ (mkCtx (row e) "" (weight e) u)))
    fills u e =
      trans (only-fills h b (run u (row e) (weight e) (elaborate a)))
        (trans (cong (histState h b) (core-fills a "" 0 (row e) (weight e) u))
          (trans (Moments.reduce-map (pickHist h b) fillEmission (fillsOf u e))
                 (atHist (fillsOf u e))))

    one : ∀ e → histState h b (run (just v) (row e) (weight e) (elaborate a))
              ≡ histState h b (run nothing (row e) (weight e) (elaborate a))
    one e =
      trans (fills (just v) e)
        (trans (cong (Moments.reduce pick) (unreached-is-nominal a v h q e))
          (trans (Moments.reduce-map pick (retag (just v)) (fillsAt h (fillsOf nothing e)))
                 (sym (fills nothing e))))

-- A variation no cut or weight depends on leaves every cutflow row nominal.
core-unselected
  : ∀ (a : Analysis Γ) v → selects v a ≡ false → ∀ k es
  → cutState k (runStream (just v) (elaborate a) es)
    ≡ cutState k (runStream nothing (elaborate a) es)
core-unselected a v q k es =
  trans (core-cutflow a (just v) k es)
    (trans (Cuts.reduce-cong one es) (sym (core-cutflow a nothing k es)))
  where
    one : ∀ (e : Event _)
        → rowAt 0 (rows (foldAnalysis cutflowAlg a
                           (mkCutCtx (row e) "" (weight e) (just v) true))) k
          ≡ rowAt 0 (rows (foldAnalysis cutflowAlg a
                             (mkCutCtx (row e) "" (weight e) nothing true))) k
    one e =
      cong (λ l → rowAt 0 l k)
        (trans (cong rows (cutflow-unselected a v (row e) "" (weight e) true q))
               (sym (map-∘ (foldAnalysis cutflowAlg a
                              (mkCutCtx (row e) "" (weight e) nothing true)))))

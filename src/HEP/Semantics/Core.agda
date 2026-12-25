{-# OPTIONS --without-K --safe #-}

-- Elaboration is correct, and what follows for runs over many events.
--
--   * `core-fills`: the histogram emissions of `elaborate a` are the fills of
--     the evaluator, one for one and in order.
--   * `core-rows`: what it adds to cutflow row `k` is line `k` of the reference
--     cutflow.
--   * `stream-++`, `stream-↭`: every output of every program merges across
--     chunks and ignores the order of the events.
--   * `≋-core`: equivalent analyses give the same histogram bins.
module HEP.Semantics.Core where

open import Data.Bool.Base using (Bool; true; false; _∧_; not; if_then_else_; T)
open import Data.List.Base using (List; []; _∷_; [_]; _++_; map; concatMap; zipWith; foldl; filterᵇ; length)
open import Data.List.Properties
  using (map-++; filter-++; length-map; ++-identityʳ; map-∘)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties
  using () renaming (map⁺ to ↭-map⁺)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≡ᵇ_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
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
open import HEP.DSL.Point using (Point; nominal)
open import HEP.DSL.Dependence using (reaches; selects; sameHist)
import HEP.DSL.Dependence as Dep
open import HEP.Category.Fold using (BinMoments)
open import HEP.Backend.Eval
open import HEP.Backend.Cutflow
open import HEP.Semantics using (⟦_⟧; _≋_; at)
open import HEP.Semantics.Dependence
  using (cutflow-sites; cutKey; fillsAt; retag; unreached-is-nominal; cutflow-unselected)
open import HEP.Core.Reducer
open import HEP.Core.Program
open import HEP.Core.Elaborate
open import HEP.DSL.Generators using (pathᵍ; belowᵍ)
open import HEP.Semantics.Constructs
  using (gen-path; elaborate-gen; elaborate-leaf; emit)
open import HEP.Semantics.Generators using (gen)
open import HEP.Semantics.Output using (fillᵖ; tickᵖ; notedᵖ; payloadˡ; place)
import HEP.Semantics.Output as Out
open import HEP.Semantics.Weighted using (W)

open FreeAnalyses using (leaf; act)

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
core-fills (leaf l) p n r w u =
  trans (cong (filterᵇ isFill) (elaborate-leaf p n l u r w))
        (emitted n (payloadˡ u l r))
  where
    emitted : ∀ n m → filterᵇ isFill (emit p w n m)
                      ≡ map fillEmission (concatMap (Out.fills u) (map (place [ p ] w) m))
    emitted n []                = refl
    emitted n (fillᵖ _ _ _ ∷ m) = cong (_ ∷_) (emitted n m)
    emitted n (tickᵖ _ _ ∷ m)   = emitted (suc n) m
    emitted n (notedᵖ _ _ _ ∷ m) = emitted n m
core-fills (act g a) p n r w u =
  trans (cong (filterᵇ isFill) (elaborate-gen g _ u r w))
    (over (gen u g r) (gen-path u g r))
  where
    over : ∀ ys → All (λ y → proj₁ (proj₁ y) ≡ pathᵍ g) ys
         → filterᵇ isFill (concatMap (λ ((_ , v) , x) →
                 run u x (w * v) (elaborateAt (belowᵍ p g) n a)) ys)
           ≡ map fillEmission
               (concatMap (λ y → ⟦ a ⟧ (rowCtx (mkCtx r p w u) y)) ys)
    over []                 []          = refl
    over (((q , v) , x) ∷ ys) (refl ∷ ps) =
      merge (run u x (w * v) (elaborateAt (belowᵍ p g) n a)) _
            (core-fills a (belowᵍ p g) n x (w * v) u) (over ys ps)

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

  -- Cutflows of the rows a generator gives are added line by line.
  rows-merge : ∀ t s → rows (zipWith mergeCutEntry t s) ≡ zipWith _∙_ (rows t) (rows s)
  rows-merge []      s       = refl
  rows-merge (_ ∷ t) []      = refl
  rows-merge (_ ∷ t) (_ ∷ s) = cong (_ ∷_) (rows-merge t s)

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

  zero-rows : ∀ u ks → All (_≡ 0#) (rows (zeroRows u ks))
  zero-rows u []       = []
  zero-rows u (_ ∷ ks) = refl ∷ zero-rows u ks

  -- A line of the added tables is the sum of that line over them.
  rows-add : ∀ n k {L} u ks ts → All (λ t → length (rows t) ≡ L) ts
           → rowAt n (rows (addRows (zeroRows u ks) ts)) k
             ≡ Cuts.reduce (λ t → rowAt n (rows t) k) ts
  rows-add n k u ks []       []      = rowAt-zeros n (zero-rows u ks) k
  rows-add n k {L} u ks (t ∷ ts) (e ∷ a) = go t ts e a
    where
      go : ∀ t ts → length (rows t) ≡ L → All (λ s → length (rows s) ≡ L) ts
         → rowAt n (rows (foldl (zipWith mergeCutEntry) t ts)) k
           ≡ rowAt n (rows t) k ∙ Cuts.reduce (λ t → rowAt n (rows t) k) ts
      go t []       _ _        = sym (Cuts.identityʳ _)
      go t (s ∷ ss) e (e′ ∷ a) =
        trans (go (zipWith mergeCutEntry t s) ss
                  (trans (cong length (rows-merge t s))
                         (trans (zip-length (rows t) (rows s) (trans e (sym e′))) e))
                  a)
          (trans (cong (_∙ Cuts.reduce (λ t → rowAt n (rows t) k) ss)
                    (trans (cong (λ l → rowAt n l k) (rows-merge t s))
                           (rowAt-zip n (rows t) (rows s) k (trans e (sym e′)))))
                 (Reducer.assoc countsR (rowAt n (rows t) k) _ _))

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

  -- What a leaf emits for its ticks is its lines.
  leaf-rows : ∀ u p w n k m
            → cutState k (emit p w n m)
              ≡ rowAt n (rows (concatMap (tickEntry u p w true) m)) k
  leaf-rows u p w n k []                = sym (rowAt-[] n k)
  leaf-rows u p w n k (fillᵖ _ _ _ ∷ m) =
    trans (Reducer.identityˡ countsR _) (leaf-rows u p w n k m)
  leaf-rows u p w n k (notedᵖ _ _ _ ∷ m) = leaf-rows u p w n k m
  leaf-rows u p w n k (tickᵖ name q ∷ m) =
    trans (cong₂ _∙_
             (trans (cong (λ x → if n ≡ᵇ k then x else 0#) (line u p name w q))
                    (sym (rowAt-one n _ k)))
             (leaf-rows u p w (suc n) k m))
          (sym (rowAt-∷ n _ (rows (concatMap (tickEntry u p w true) m)) k))

core-rows
  : ∀ (a : Analysis Γ) p n r w u k
  → cutState k (run u r w (elaborateAt p n a))
    ≡ rowAt n (rows (foldAnalysis cutflowAlg a (mkCutCtx r p w u true))) k
private
  -- Two parts in a row, the second placed after the first one's cuts.
  both : ∀ (a b : Analysis Γ) n r p w u k xs ys
       → cutState k xs ≡ rowAt n (rows (cutflow a (mkCutCtx r p w u true))) k
       → cutState k ys
         ≡ rowAt (n + length (cutSites p a)) (rows (cutflow b (mkCutCtx r p w u true))) k
       → cutState k (xs ++ ys)
         ≡ rowAt n (rows (cutflow a (mkCutCtx r p w u true)
                           ++ cutflow b (mkCutCtx r p w u true))) k
  both a b n r p w u k xs ys eqa eqb =
    trans (split-cuts k xs ys)
      (trans (cong₂ _∙_ eqa
                (trans eqb (cong (λ l → rowAt (n + l) (rows B) k)
                                 (sym (sites-length a p r w u true)))))
        (trans (sym (rowAt-++ n (rows A) (rows B) k))
               (cong (λ l → rowAt n l k) (sym (map-++ counts-of A B)))))
    where
      A = cutflow a (mkCutCtx r p w u true)
      B = cutflow b (mkCutCtx r p w u true)

core-rows empty p n r w u k = sym (rowAt-[] n k)
core-rows (a ∥ b) p n r w u k =
  both a b n r p w u k (run u r w (elaborateAt p n a)) _
       (core-rows a p n r w u k) (core-rows b p _ r w u k)
core-rows (leaf l) p n r w u k =
  trans (cong (cutState k) (elaborate-leaf p n l u r w))
        (leaf-rows u p w n k (payloadˡ u l r))
core-rows (act g a) p n r w u k =
  trans (cong (cutState k) (elaborate-gen g _ u r w))
    (trans (Cuts.reduce-concatMap (pickCut k) emits ys)
      (trans (over ys (gen-path u g r))
        (trans (sym (Cuts.reduce-map (λ t → rowAt n (rows t) k) body ys))
          (sym (rows-add n k u (cutSites p′ a) (map body ys) (lengths ys (gen-path u g r)))))))
  where
    p′ = belowᵍ p g
    ys = gen u g r

    emits = λ (y : W × _) → run u (proj₂ y) (w * proj₂ (proj₁ y)) (elaborateAt p′ n a)

    body = λ (y : W × _) → cutflow a (rowCtxᶜ (mkCutCtx r p w u true) y)

    over : ∀ ys → All (λ y → proj₁ (proj₁ y) ≡ pathᵍ g) ys
         → Cuts.reduce (λ y → cutState k (emits y)) ys
           ≡ Cuts.reduce (λ y → rowAt n (rows (body y)) k) ys
    over []                   []          = refl
    over (((q , v) , x) ∷ ys) (refl ∷ ps) =
      cong₂ _∙_ (core-rows a p′ n x (w * v) u k) (over ys ps)

    lengths : ∀ ys → All (λ y → proj₁ (proj₁ y) ≡ pathᵍ g) ys
            → All (λ t → length (rows t) ≡ length (cutSites p′ a)) (map body ys)
    lengths []                   []          = []
    lengths (((q , v) , x) ∷ ys) (refl ∷ ps) =
      sites-length a p′ x (w * v) u true ∷ lengths ys ps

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
  : ∀ (a : Analysis Γ) π h → reaches a π h ≡ false → ∀ b es
  → histState h b (runStream π (elaborate a) es)
    ≡ histState h b (runStream nominal (elaborate a) es)
core-unreached a π h q b es =
  trans (Moments.reduce-concatMap (pickHist h b) _ es)
    (trans (Moments.reduce-cong one es)
           (sym (Moments.reduce-concatMap (pickHist h b) _ es)))
  where
    pick : FillRecord → BinMoments ℚ
    pick f = pickHist h b (fillEmission f)

    -- Fills of other histograms add nominal.
    atHist : ∀ fs → Moments.reduce pick fs ≡ Moments.reduce pick (fillsAt h fs)
    atHist = Moments.reduce-filter pick (λ f → sameHist (histPath f) h) elsewhere
      where
        elsewhere : ∀ f → sameHist (histPath f) h ≡ false → pick f ≡ Reducer.ε momentsR
        elsewhere f miss =
          cong (λ s → if s ∧ (binOf (fillAxis f) (value f) ≡ᵇ b)
                      then Reducer.act momentsR (fillWgt f) (entry moments (value f))
                      else Reducer.ε momentsR) miss

    fillsOf : Point → Event _ → List FillRecord
    fillsOf u e = ⟦ a ⟧ (mkCtx (row e) "" (weight e) u)

    fills : ∀ u e → histState h b (run u (row e) (weight e) (elaborate a))
          ≡ Moments.reduce pick (fillsAt h (⟦ a ⟧ (mkCtx (row e) "" (weight e) u)))
    fills u e =
      trans (only-fills h b (run u (row e) (weight e) (elaborate a)))
        (trans (cong (histState h b) (core-fills a "" 0 (row e) (weight e) u))
          (trans (Moments.reduce-map (pickHist h b) fillEmission (fillsOf u e))
                 (atHist (fillsOf u e))))

    one : ∀ e → histState h b (run π (row e) (weight e) (elaborate a))
              ≡ histState h b (run nominal (row e) (weight e) (elaborate a))
    one e =
      trans (fills π e)
        (trans (cong (Moments.reduce pick) (unreached-is-nominal a π h q e))
          (trans (Moments.reduce-map pick (retag π) (fillsAt h (fillsOf nominal e)))
                 (sym (fills nominal e))))

-- A variation no cut or weight depends on leaves every cutflow row nominal.
core-unselected
  : ∀ (a : Analysis Γ) π → selects π a ≡ false → ∀ k es
  → cutState k (runStream π (elaborate a) es)
    ≡ cutState k (runStream nominal (elaborate a) es)
core-unselected a π q k es =
  trans (core-cutflow a π k es)
    (trans (Cuts.reduce-cong one es) (sym (core-cutflow a nominal k es)))
  where
    one : ∀ (e : Event _)
        → rowAt 0 (rows (foldAnalysis cutflowAlg a
                           (mkCutCtx (row e) "" (weight e) π true))) k
          ≡ rowAt 0 (rows (foldAnalysis cutflowAlg a
                             (mkCutCtx (row e) "" (weight e) nominal true))) k
    one e =
      cong (λ l → rowAt 0 l k)
        (trans (cong rows (cutflow-unselected a π (row e) "" (weight e) true q))
               (sym (map-∘ (foldAnalysis cutflowAlg a
                              (mkCutCtx (row e) "" (weight e) nominal true)))))

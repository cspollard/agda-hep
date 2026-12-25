{-# OPTIONS --without-K --safe #-}

-- What a core program emits, and what a histogram bin holds, as images of
-- `meaning`.
--
--   * `core-meaning`: the emissions of `elaborate a` are those of the records of
--     `meaning`, in order: one for each fill and tick, none for a value kept for
--     a written output. The core numbers cutflow rows by
--     position, so a tick goes to the position of its key in `cutSites`; the
--     keys must be distinct.
--   * `binState-meaning`, `binState-content`: a histogram bin of the core holds
--     what the specification says: what `binTotal`, a homomorphism out of bags
--     of records, gives for each event, ended, then added over events. This
--     needs no condition: the end of an event is not a homomorphism.
--   * `cutState-content`: row `j` of the core's cutflow is the specification's
--     count for the key of site `j`, if the keys are distinct.
module HEP.Semantics.Meaning.Core where

open import Data.Bool.Base using (true; false; if_then_else_)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.List.Base
  using (List; []; _∷_; [_]; _++_; map; concatMap; length; takeWhile; lookup)
import Data.List.Properties as LP
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Nat.Base using (ℕ; _+_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; _*_)
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary.Decidable.Core using (does; yes; no; ¬?)
open import Data.Empty using (⊥-elim)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AllP

open import Categories.Category.Core using (Category)

open import HEP.Category.CMon
open import HEP.Category.Fold using (BinMoments)
open import HEP.Core.Reducer
open import HEP.Core.Program
open import HEP.Core.Elaborate
open import HEP.DSL.Types
open import HEP.DSL.Analysis hiding (add)
open import HEP.DSL.Generators using (pathᵍ; belowᵍ)
open import HEP.Semantics.Constructs
  using (gen-path; payload-rows; tickNames; elaborate-gen; elaborate-leaf; emit)
open import HEP.Semantics.Generators using (gen)
open import HEP.Semantics.Output using (fillᵖ; tickᵖ; notedᵖ; payloadˡ; place)
open import HEP.Semantics.Weighted using (_·_)
open import HEP.DSL.Point using (Point)
open import HEP.Backend.Eval
open import HEP.DSL.Sites using (cutSites; _≟ᵏ_)
open import HEP.Semantics.Core using (core-fills; only-fills; fillEmission; core-rows; rows; rowAt)
open import HEP.Semantics.Specification
open import HEP.Semantics.Meaning
open import HEP.Semantics.Meaning.Eval
open import HEP.Semantics.Meaning.Cutflow using (cutflow-meaning)

open FreeAnalyses using (leaf; act)

private variable
  Γ : Schema

------------------------------------------------------------------------
-- Emissions
------------------------------------------------------------------------

-- Where a key is in a list: how many come before it.
position : Key → List Key → ℕ
position K ks = length (takeWhile (λ K′ → ¬? (K ≟ᵏ K′)) ks)

private
  position-here : ∀ pre {K post} → Unique (pre ++ K ∷ post)
                → position K (pre ++ K ∷ post) ≡ length pre
  position-here [] {K} _ with K ≟ᵏ K
  ... | yes _ = refl
  ... | no  n = ⊥-elim (n refl)
  position-here (x ∷ pre) {K} (x∉ ∷ u) with K ≟ᵏ x
  ... | yes refl = ⊥-elim (All.head (AllP.++⁻ʳ pre x∉) refl)
  ... | no  _    = cong ℕ.suc (position-here pre u)

-- What the core emits for a record: one emission for a histogram fill or a
-- tick, and none for a value kept for a written output, which it cannot
-- accumulate. `compile` accepts no analysis with such a value
-- (`HEP.MLIR.CompileProofs.checked-lowered`).
emissionsOf : List Key → Record → List Emission
emissionsOf ks (filled p n x v w) =
  emission moments (joinPath (at p) n , x) (binOf x v)
           (Reducer.act momentsR w (entry moments v)) ∷ []
emissionsOf ks (ticked p n q w) =
  emission counts (position (at p , n) ks) 0 (Reducer.act countsR w (entry counts q)) ∷ []
emissionsOf ks (noted _ _ _ _ _) = []

private
  -- A leaf's records, its ticks among the cuts `ks` after the ones in `pre`.
  leaf-at : ∀ {ks} → Unique ks → ∀ p w m pre post
          → ks ≡ pre ++ map (at p ,_) (tickNames m) ++ post
          → emit (at p) w (length pre) m
            ≡ concatMap (emissionsOf ks) (map (place p w) m)
  leaf-at U p w []                pre post eq = refl
  leaf-at U p w (fillᵖ _ _ _ ∷ m) pre post eq =
    cong (_ ∷_) (leaf-at U p w m pre post eq)
  leaf-at U p w (notedᵖ _ _ _ ∷ m) pre post eq = leaf-at U p w m pre post eq
  leaf-at U p w (tickᵖ n q ∷ m)   pre post refl =
    cong₂ _∷_
      (cong (λ k → emission counts k 0 (Reducer.act countsR w (entry counts q)))
            (sym (position-here pre U)))
      (trans (cong (λ k → emit (at p) w k m)
                   (sym (trans (LP.length-++ pre) (ℕP.+-comm (length pre) 1))))
             (leaf-at U p w m (pre ++ [ at p , n ]) post
                      (sym (LP.++-assoc pre [ at p , n ] _))))

-- `a` among the cuts `ks`, after the ones in `pre`.
private
  core-at : ∀ {ks} → Unique ks → (a : Analysis Γ) → ∀ u p w r pre post
          → ks ≡ pre ++ cutSites (at p) a ++ post
          → run u r w (elaborateAt (at p) (length pre) a)
            ≡ concatMap (emissionsOf ks) (meaning u a (p , w) r)
  core-at {ks = ks} U empty u p w r pre post eq =
    cong (concatMap (emissionsOf ks)) (sym (meaning-none u (p , w) r))
  core-at {ks = ks} U (a ∥ b) u p w r pre post eq =
    trans (cong₂ _++_
             (core-at U a u p w r pre (cutSites (at p) b ++ post)
                (trans eq (cong (pre ++_) (LP.++-assoc as (cutSites (at p) b) post))))
             (trans (cong (λ n → run u r w (elaborateAt (at p) n b)) (sym (LP.length-++ pre)))
                    (core-at U b u p w r (pre ++ as) post
                       (trans eq (trans (cong (pre ++_) (LP.++-assoc as (cutSites (at p) b) post))
                                        (sym (LP.++-assoc pre as _)))))))
          (trans (sym (LP.concatMap-++ (emissionsOf ks) (meaning u a (p , w) r) _))
                 (cong (concatMap (emissionsOf ks)) (sym (meaning-∥ u a b (p , w) r))))
    where as = cutSites (at p) a
  core-at {ks = ks} U (leaf l) u p w r pre post eq =
    trans (elaborate-leaf (at p) (length pre) l u r w)
      (trans (leaf-at U p w (payloadˡ u l r) pre post
                (trans eq (cong (λ ns → pre ++ map (at p ,_) ns ++ post)
                                (sym (payload-rows u l r)))))
             (cong (concatMap (emissionsOf ks)) (sym (meaning-leaf u l (p , w) r))))
  core-at {ks = ks} U (act g a) u p w r pre post eq =
    trans (elaborate-gen g _ u r w)
      (trans (over (gen u g r) (gen-path u g r))
        (trans (sym (concatMap-concatMap (gen u g r)))
               (cong (concatMap (emissionsOf ks)) (sym (meaning-act u g a (p , w) r)))))
    where
      prog = elaborateAt (belowᵍ (at p) g) (length pre) a

      concatMap-concatMap
        : ∀ ys → concatMap (emissionsOf ks)
                   (concatMap (λ (v , x) → meaning u a ((p , w) · v) x) ys)
                 ≡ concatMap (λ (v , x) → concatMap (emissionsOf ks) (meaning u a ((p , w) · v) x)) ys
      concatMap-concatMap []             = refl
      concatMap-concatMap ((v , x) ∷ ys) =
        trans (LP.concatMap-++ (emissionsOf ks) (meaning u a ((p , w) · v) x) _)
              (cong (concatMap (emissionsOf ks) (meaning u a ((p , w) · v) x) ++_)
                    (concatMap-concatMap ys))

      over : ∀ ys → All.All (λ y → proj₁ (proj₁ y) ≡ pathᵍ g) ys
           → concatMap (λ ((_ , v) , x) → run u x (w * v) prog) ys
             ≡ concatMap (λ (v , x) → concatMap (emissionsOf ks) (meaning u a ((p , w) · v) x)) ys
      over []                   All.[]          = refl
      over (((q , v) , x) ∷ ys) (refl All.∷ ps) =
        cong₂ _++_
          (trans (cong (λ s → run u x (w * v) (elaborateAt s (length pre) a))
                       (sym (at-++ p q)))
                 (core-at U a u (p ++ q) (w * v) x pre post
                    (trans eq (cong (λ s → pre ++ cutSites s a ++ post) (sym (at-++ p q))))))
          (over ys ps)

core-meaning
  : (a : Analysis Γ) → Unique (cutSites "" a) → ∀ u w r
  → run u r w (elaborate a)
    ≡ concatMap (emissionsOf (cutSites "" a)) (meaning u a ([] , w) r)
core-meaning a U u w r = core-at U a u [] w r [] [] (sym (LP.++-identityʳ _))

core-meaning-stream
  : (a : Analysis Γ) → Unique (cutSites "" a) → ∀ u es
  → runStream u (elaborate a) es
    ≡ concatMap (emissionsOf (cutSites "" a)) (concatMap (meaningEvent u a) es)
core-meaning-stream a U u es =
  trans (LP.concatMap-cong (λ e → core-meaning a U u (weight e) (row e)) es)
        (sym (flat es))
  where
    f = emissionsOf (cutSites "" a)

    flat : ∀ es → concatMap f (concatMap (meaningEvent u a) es)
                  ≡ concatMap (λ e → concatMap f (meaningEvent u a e)) es
    flat []       = refl
    flat (e ∷ es) = trans (LP.concatMap-++ f (meaningEvent u a e) _)
                          (cong (concatMap f (meaningEvent u a e) ++_) (flat es))

------------------------------------------------------------------------
-- Histogram bins
------------------------------------------------------------------------

private
  -- What a fill adds to a bin, as the core sees it.
  record-bin : ∀ u h b (x : Record)
             → histState h b (map fillEmission (fills u x)) ≡ recordBin h b x
  record-bin u h b (filled p n x v w) = Moments.identityʳ _
  record-bin u h b (ticked _ _ _ _)   = refl
  record-bin u h b (noted _ _ _ _ _)  = refl

  total : (a : Analysis Γ) → ∀ u h b (e : Event Γ)
        → histState h b (run u (row e) (weight e) (elaborate a))
          ≡ ⟦ binTotal h b ⟧ʰ (meaningEvent u a e)
  total a u h b e =
    trans (only-fills h b (run u (row e) (weight e) (elaborate a)))
      (trans (cong (histState h b)
                (trans (core-fills a "" 0 (row e) (weight e) u)
                  (trans (cong (map fillEmission) (embeds a u [] (weight e) (row e)))
                         (LP.map-concatMap fillEmission (fills u) (meaningEvent u a e)))))
        (trans (Moments.reduce-concatMap (pickHist h b) _ (meaningEvent u a e))
               (Moments.reduce-cong (record-bin u h b) (meaningEvent u a e))))

binState-meaning
  : (a : Analysis Γ) → ∀ u h b es
  → binState h b (runEvents u (elaborate a) es)
    ≡ Moments.reduce (λ e → endBin (⟦ binTotal h b ⟧ʰ (meaningEvent u a e))) es
binState-meaning a u h b es =
  trans (Moments.reduce-map (λ ems → endBin (histState h b ems)) _ es)
        (Moments.reduce-cong (λ e → cong endBin (total a u h b e)) es)

-- A bin of the core holds what the specification says, with no condition.
binState-content
  : (a : Analysis Γ) → ∀ u h b es
  → binState h b (runEvents u (elaborate a) es) ≡ binContent u a h b es
binState-content a u h b es =
  trans (binState-meaning a u h b es)
        (sym (Moments.reduce-map (λ m → endBin (⟦ binTotal h b ⟧ʰ m)) (meaningEvent u a) es))

------------------------------------------------------------------------
-- Cutflow rows
------------------------------------------------------------------------

private
  lookup-row : ∀ (f : Key → Counts) ks (j : Fin (length ks))
             → rowAt 0 (map f ks) (toℕ j) ≡ f (lookup ks j)
  lookup-row f (K ∷ ks) zero    = refl
  lookup-row f (K ∷ ks) (suc j) = lookup-row f ks j

  counts-entry : ∀ u K c → rows (entryOf u K c ∷ []) ≡ c ∷ []
  counts-entry u (path , name) (mkCounts _ _ _ _) = refl

  rows-table : ∀ u (f : Key → Counts) ks → rows (map (λ K → entryOf u K (f K)) ks) ≡ map f ks
  rows-table u f []       = refl
  rows-table u f (K ∷ ks) = cong₂ _++_ (counts-entry u K (f K)) (rows-table u f ks)

-- Row `j` of the core's cutflow counts the ticks with the key of site `j`.
cutState-content
  : (a : Analysis Γ) → Unique (cutSites "" a) → ∀ u es (j : Fin (length (cutSites "" a)))
  → cutState (toℕ j) (runStream u (elaborate a) es)
    ≡ rowContent u a (lookup (cutSites "" a) j) es
cutState-content a U u es j =
  trans (Cuts.reduce-concatMap (pickCut (toℕ j)) _ es)
    (trans (Cuts.reduce-cong event es)
           (sym (Cuts.reduce-map (count K) (meaningEvent u a) es)))
  where
    K = lookup (cutSites "" a) j

    event : ∀ e → cutState (toℕ j) (run u (row e) (weight e) (elaborate a))
                  ≡ count K (meaningEvent u a e)
    event e =
      trans (core-rows a "" 0 (row e) (weight e) u (toℕ j))
        (trans (cong (λ t → rowAt 0 (rows t) (toℕ j))
                     (cutflow-meaning a u [] (weight e) (row e) true U))
          (trans (cong (λ t → rowAt 0 t (toℕ j))
                       (rows-table u (λ K → count K (meaningEvent u a e)) (cutSites "" a)))
                 (lookup-row (λ K → count K (meaningEvent u a e)) (cutSites "" a) j)))

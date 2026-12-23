{-# OPTIONS --without-K --safe #-}

-- What a core program emits, and what a histogram bin holds, as images of
-- `meaning`.
--
--   * `core-meaning`: the emissions of `elaborate a` are those of the records of
--     `meaning`, one for one and in order. The core numbers cutflow rows by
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
open import Data.Product.Base using (_,_)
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
open import HEP.DSL.Generators using (histᵍ; tallyᵍ)
open import HEP.DSL.Arrow using (valuesOf; columnsOf)
open import HEP.DSL.Variations using (Universe)
open import HEP.Backend.Eval
open import HEP.DSL.Sites using (cutSites; _≟ᵏ_)
open import HEP.Semantics.Core using (core-fills; only-fills; fillEmission; core-rows; rows; rowAt)
open import HEP.Semantics.Specification
open import HEP.Semantics.Meaning
open import HEP.Semantics.Arrow using (run-along)
open import HEP.Semantics.Meaning.Eval
open import HEP.Semantics.Meaning.Cutflow using (cutflow-meaning)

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

emissionOf : List Key → Record → Emission
emissionOf ks (filled p n x v w) =
  emission moments (joinPath (at p) n , x) (binOf x v)
           (Reducer.act momentsR w (entry moments v))
emissionOf ks (ticked p n q w) =
  emission counts (position (at p , n) ks) 0 (Reducer.act countsR w (entry counts q))

-- `a` among the cuts `ks`, after the ones in `pre`.
private
  core-at : ∀ {ks} → Unique ks → (a : Analysis Γ) → ∀ u p w r pre post
          → ks ≡ pre ++ cutSites (at p) a ++ post
          → run u r w (elaborateAt (at p) (length pre) a)
            ≡ map (emissionOf ks) (meaning u a (p , w) r)
  core-at {ks = ks} U empty u p w r pre post eq =
    cong (map (emissionOf ks)) (sym (meaning-none u (p , w) r))
  core-at {ks = ks} U (a ∥ b) u p w r pre post eq =
    trans (cong₂ _++_
             (core-at U a u p w r pre (cutSites (at p) b ++ post)
                (trans eq (cong (pre ++_) (LP.++-assoc as (cutSites (at p) b) post))))
             (trans (cong (λ n → run u r w (elaborateAt (at p) n b)) (sym (LP.length-++ pre)))
                    (core-at U b u p w r (pre ++ as) post
                       (trans eq (trans (cong (pre ++_) (LP.++-assoc as (cutSites (at p) b) post))
                                        (sym (LP.++-assoc pre as _)))))))
          (trans (sym (LP.map-++ (emissionOf ks) (meaning u a (p , w) r) _))
                 (cong (map (emissionOf ks)) (sym (meaning-∥ u a b (p , w) r))))
    where as = cutSites (at p) a
  core-at {ks = ks} U (channel s a) u p w r pre post eq =
    trans (cong (λ q → run u r w (elaborateAt q (length pre) a)) (sym (at-within p s)))
      (trans (core-at U a u (p ++ [ s ]) w r pre post
                (trans eq (cong (λ q → pre ++ cutSites q a ++ post) (sym (at-within p s)))))
             (cong (map (emissionOf ks)) (sym (meaning-within u s a p w r))))
  core-at {ks = ks} U (guard c a) u p w r pre post eq =
    trans (either (evalExpr u r c))
          (cong (map (emissionOf ks)) (sym (meaning-keep u c a (p , w) r)))
    where
      either : ∀ b → (if b then run u r w (elaborateAt (at p) (length pre) a) else [])
                     ≡ map (emissionOf ks) (if b then meaning u a (p , w) r else [])
      either true  = core-at U a u p w r pre post eq
      either false = refl
  core-at U (tally n c) u p w r pre post refl =
    trans (cong (λ k → emission counts k 0 _ ∷ []) (sym (position-here pre U)))
          (cong (map (emissionOf _)) (sym (meaning-leaf u (tallyᵍ n c) (p , w) r)))
  core-at {ks = ks} U (withSF k v a) u p w r pre post eq =
    trans (core-at U a u p (w * evalExpr u r v) r pre post eq)
          (cong (map (emissionOf ks)) (sym (meaning-weigh u k v a p w r)))
  core-at {ks = ks} U (hist1D h x e) u p w r pre post eq =
    cong (map (emissionOf ks)) (sym (meaning-leaf u (histᵍ h x e) (p , w) r))
  core-at {ks = ks} U (along f a) u p w r pre post eq =
    trans (run-along f (elaborateAt (at p) (length pre) a) u r w)
      (trans (core-at U a u p w _ pre post eq)
             (cong (map (emissionOf ks)) (sym (meaning-arr u f a (p , w) r))))
  core-at {ks = ks} U (bind es a) u p w r pre post eq =
    trans (core-at U a u p w _ pre post eq)
          (cong (map (emissionOf ks)) (sym (meaning-bind u es a (p , w) r)))
  core-at {ks = ks} U (each c es a) u p w r pre post eq =
    trans (LP.concatMap-cong (λ o → core-at U a u p w _ pre post eq) (lookupRow r c))
      (trans (sym (LP.map-concatMap (emissionOf ks) _ (lookupRow r c)))
             (cong (map (emissionOf ks)) (sym (meaning-each u c es a (p , w) r))))

core-meaning
  : (a : Analysis Γ) → Unique (cutSites "" a) → ∀ u w r
  → run u r w (elaborate a)
    ≡ map (emissionOf (cutSites "" a)) (meaning u a ([] , w) r)
core-meaning a U u w r = core-at U a u [] w r [] [] (sym (LP.++-identityʳ _))

core-meaning-stream
  : (a : Analysis Γ) → Unique (cutSites "" a) → ∀ u es
  → runStream u (elaborate a) es
    ≡ map (emissionOf (cutSites "" a)) (concatMap (meaningEvent u a) es)
core-meaning-stream a U u es =
  trans (LP.concatMap-cong (λ e → core-meaning a U u (weight e) (row e)) es)
        (sym (LP.map-concatMap _ (meaningEvent u a) es))

------------------------------------------------------------------------
-- Histogram bins
------------------------------------------------------------------------

private
  -- What a fill adds to a bin, as the core sees it.
  record-bin : ∀ u h b (x : Record)
             → histState h b (map fillEmission (fills u x)) ≡ recordBin h b x
  record-bin u h b (filled p n x v w) = Moments.identityʳ _
  record-bin u h b (ticked _ _ _ _)   = refl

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

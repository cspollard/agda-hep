{-# OPTIONS --without-K --safe #-}

-- The evaluator `HEP.Backend.Cutflow` gives the cutflow of the specification
-- (`HEP.Semantics.Specification`): in every universe, the entry at each site of
-- `cutSites` counts the ticks of `meaning` with that site's key, a channel path
-- and a name. The sites come from the syntax, so a row that no event reaches is
-- there and counts nothing.
--
-- The keys must be distinct, as `compile` requires
-- (`HEP.MLIR.CompileProofs.checked-rows`). Two rows with one key would both get
-- the sum (`test/MeaningTests.agda`).
--
--   * `cutflow-meaning`: in any context, reached or not;
--   * `cutflow-event`, `cutflow-stream`: for events and streams, the empty one
--     included.
--
-- Keys are compared after joining paths, so nothing needs `joinPath` to be
-- injective.
module HEP.Semantics.Meaning.Cutflow where

open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.List.Base
  using (List; []; _∷_; [_]; _++_; map; concatMap; foldl; zipWith)
import Data.List.Properties as LP
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Binary.Disjoint.Propositional using (Disjoint)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _*_)
open import Data.String.Base using (String)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable.Core using (does; yes; no)
open import Relation.Nullary.Decidable using (dec-true; dec-false)

open import Categories.Category.Core using (Category)

open import HEP.Category.CMon
open import HEP.Core.Reducer
open import HEP.DSL.Types
open import HEP.DSL.Analysis hiding (add)
open import HEP.DSL.Generators using (histᵍ; tallyᵍ)
open import HEP.DSL.Variations using (Universe; universes; variations)
open import HEP.Backend.Eval
open import HEP.Backend.Cutflow
open import HEP.DSL.Sites using (_≟ᵏ_)
open import HEP.Semantics.Cutflow using (cutflow)
open import HEP.Semantics.Meaning
open import HEP.Semantics.Specification
open import HEP.Semantics.Specification public using (Key; count; countAt; entryOf)
open import HEP.Semantics.Meaning.Eval using (at-within)

private
  variable
    Γ : Schema

  module Cn = Reduce countsR

  0# : Counts
  0# = Reducer.ε countsR

  _∙_ : Counts → Counts → Counts
  _∙_ = Reducer._∙_ countsR

------------------------------------------------------------------------
-- Counting the ticks with one key (`count`, in the specification)
------------------------------------------------------------------------

private
  count-++ : ∀ K xs ys → count K (xs ++ ys) ≡ count K xs ∙ count K ys
  count-++ K = Cn.reduce-++ (pick K)

  -- What counts only if `b`.
  only : Bool → Counts → Counts
  only b x = if b then x else 0#

  only-∙ : ∀ b x y → only b (x ∙ y) ≡ only b x ∙ only b y
  only-∙ true  x y = refl
  only-∙ false x y = refl

------------------------------------------------------------------------
-- The ticks of an analysis have keys among its sites
------------------------------------------------------------------------

private
  Among : List Key → Record → Set
  Among ks (filled _ _ _ _ _) = ⊤
  Among ks (ticked p n _ _)   = (at p , n) ∈ ks

  widen : ∀ {ks ks′} → (∀ {K} → K ∈ ks → K ∈ ks′) → ∀ x → Among ks x → Among ks′ x
  widen f (filled _ _ _ _ _) _ = tt
  widen f (ticked _ _ _ _)   m = f m

  among : (a : Analysis Γ) → ∀ u p w r
        → All (Among (cutSites (at p) a)) (meaning u a (p , w) r)
  among empty u p w r = subst (All _) (sym (meaning-none u (p , w) r)) []
  among (a ∥ b) u p w r =
    subst (All _) (sym (meaning-∥ u a b (p , w) r))
      (AllP.++⁺ (All.map (λ {x} → widen ∈-++⁺ˡ x) (among a u p w r))
                (All.map (λ {x} → widen (∈-++⁺ʳ (cutSites (at p) a)) x) (among b u p w r)))
  among (channel s a) u p w r =
    subst (All _) (sym (meaning-within u s a p w r))
      (subst (λ q → All (Among (cutSites q a)) (meaning u a (p ++ [ s ] , w) r))
             (at-within p s) (among a u (p ++ [ s ]) w r))
  among (guard c a) u p w r =
    subst (All _) (sym (meaning-keep u c a (p , w) r)) (either (evalExpr u r c))
    where
      either : ∀ b → All (Among (cutSites (at p) a))
                         (if b then meaning u a (p , w) r else [])
      either true  = among a u p w r
      either false = []
  among (tally n c) u p w r =
    subst (All _) (sym (meaning-leaf u (tallyᵍ n c) (p , w) r)) (here refl ∷ [])
  among (withSF k v a) u p w r =
    subst (All _) (sym (meaning-weigh u k v a p w r)) (among a u p (w * evalExpr u r v) r)
  among (hist1D h x e) u p w r =
    subst (All _) (sym (meaning-leaf u (histᵍ h x e) (p , w) r)) (tt ∷ [])
  among (along f a) u p w r =
    subst (All _) (sym (meaning-arr u f a (p , w) r)) (among a u p w _)
  among (bind es a) u p w r =
    subst (All _) (sym (meaning-bind u es a (p , w) r)) (among a u p w _)
  among (each c es a) u p w r =
    subst (All _) (sym (meaning-each u c es a (p , w) r))
      (AllP.concat⁺ (AllP.map⁺ (All.universal (λ o → among a u p w _) (lookupRow r c))))

  -- So another key counts none of them.
  silent : ∀ {ks K} → K ∉ ks → ∀ {xs} → All (Among ks) xs → count K xs ≡ 0#
  silent K∉ [] = refl
  silent {K = K} K∉ {filled _ _ _ _ _ ∷ _} (_ ∷ a) =
    trans (Reducer.identityˡ countsR _) (silent K∉ a)
  silent {ks} {K} K∉ {ticked p n _ _ ∷ _} (m ∷ a)
    rewrite dec-false ((at p , n) ≟ᵏ K) (λ e → K∉ (subst (_∈ ks) e m)) =
    trans (Reducer.identityˡ countsR _) (silent K∉ a)

  -- The parts of a list with distinct elements.
  unique-++⁻ : ∀ {A : Set} (xs : List A) {ys} → Unique (xs ++ ys)
             → Unique xs × Unique ys × Disjoint xs ys
  unique-++⁻ []       u = [] , u , λ { (() , _) }
  unique-++⁻ (x ∷ xs) (x∉ ∷ u) with unique-++⁻ xs u
  ... | uxs , uys , apart =
    AllP.++⁻ˡ xs x∉ ∷ uxs , uys ,
    λ { (here refl , m) → All.lookup (AllP.++⁻ʳ xs x∉) m refl
      ; (there i , m)   → apart (i , m) }

------------------------------------------------------------------------
-- The cutflow
------------------------------------------------------------------------

private
  -- Entries in the order of the keys, one for each.
  table : Universe → (Key → Counts) → List Key → List CutEntry
  table u f = map (λ K → entryOf u K (f K))

  table-cong : ∀ u {f g} ks → (∀ {K} → K ∈ ks → f K ≡ g K) → table u f ks ≡ table u g ks
  table-cong u ks p = LP.map-cong-local (All.tabulate λ {K} m → cong (entryOf u K) (p m))

  merge : ∀ u f g ks → zipWith mergeCutEntry (table u f ks) (table u g ks)
                       ≡ table u (λ K → f K ∙ g K) ks
  merge u f g []       = refl
  merge u f g (K ∷ ks) = cong (_ ∷_) (merge u f g ks)

cutflow-meaning
  : (a : Analysis Γ) → ∀ u p w r b → Unique (cutSites (at p) a)
  → cutflow a (mkCutCtx r (at p) w u b)
    ≡ map (λ K → entryOf u K (if b then count K (meaning u a (p , w) r) else 0#))
          (cutSites (at p) a)
cutflow-meaning empty u p w r b _ = refl
cutflow-meaning (a ∥ a′) u p w r b distinct with unique-++⁻ (cutSites (at p) a) distinct
... | ua , ua′ , apart =
  trans (cong₂ _++_ (cutflow-meaning a u p w r b ua) (cutflow-meaning a′ u p w r b ua′))
    (sym (trans (LP.map-++ _ (cutSites (at p) a) (cutSites (at p) a′))
      (cong₂ _++_
         (table-cong u _ λ {K} i → trans (cong (only b) (split K)) (left i))
         (table-cong u _ λ {K} j → trans (cong (only b) (split K)) (right j)))))
  where
    m  = meaning u a (p , w) r
    m′ = meaning u a′ (p , w) r
    mm = meaning u (a ∥ a′) (p , w) r

    split : ∀ K → count K mm ≡ count K (m ++ m′)
    split K = cong (count K) (meaning-∥ u a a′ (p , w) r)

    left : ∀ {K} → K ∈ cutSites (at p) a → only b (count K (m ++ m′)) ≡ only b (count K m)
    left {K} i =
      cong (only b)
        (trans (count-++ K m m′)
          (trans (cong (count K m ∙_)
                       (silent (λ j → apart (i , j)) (among a′ u p w r)))
                 (Cn.identityʳ _)))

    right : ∀ {K} → K ∈ cutSites (at p) a′ → only b (count K (m ++ m′)) ≡ only b (count K m′)
    right {K} j =
      cong (only b)
        (trans (count-++ K m m′)
          (trans (cong (_∙ count K m′)
                       (silent (λ i → apart (i , j)) (among a u p w r)))
                 (Reducer.identityˡ countsR _)))
cutflow-meaning (channel s a) u p w r b distinct =
  trans (cong (λ q → cutflow a (mkCutCtx r q w u b)) (sym (at-within p s)))
    (trans (cutflow-meaning a u (p ++ [ s ]) w r b
              (subst (λ q → Unique (cutSites q a)) (sym (at-within p s)) distinct))
      (cong₂ (λ q m → table u (λ K → only b (count K m)) (cutSites q a))
             (at-within p s) (sym (meaning-within u s a p w r))))
cutflow-meaning (guard c a) u p w r b distinct =
  trans (cutflow-meaning a u p w r (b ∧ evalExpr u r c) distinct)
    (table-cong u _ λ {K} _ →
       trans (both b (evalExpr u r c) K)
             (cong (λ m → only b (count K m)) (sym (meaning-keep u c a (p , w) r))))
  where
    both : ∀ b q K → only (b ∧ q) (count K (meaning u a (p , w) r))
                     ≡ only b (count K (if q then meaning u a (p , w) r else []))
    both true  true  K = refl
    both true  false K = refl
    both false q     K = refl
cutflow-meaning (tally n c) u p w r b _ =
  cong (_∷ [])
    (trans (line b (evalExpr u r c))
           (cong (λ m → entryOf u K (only b (count K m)))
                 (sym (meaning-leaf u (tallyᵍ n c) (p , w) r))))
  where
    K = at p , n

    one : ∀ q → count K [ ticked p n q w ] ≡ tick q w
    one q rewrite dec-true (K ≟ᵏ K) refl = Cn.identityʳ _

    line : ∀ b q → cutEntry u (at p) n w b q ≡ entryOf u K (only b (count K [ ticked p n q w ]))
    line false q     = refl
    line true  true  = cong (entryOf u K) (sym (one true))
    line true  false = cong (entryOf u K) (sym (one false))
cutflow-meaning (withSF k v a) u p w r b distinct =
  trans (cutflow-meaning a u p (w * evalExpr u r v) r b distinct)
    (cong (λ m → table u (λ K → only b (count K m)) (cutSites (at p) a))
          (sym (meaning-weigh u k v a p w r)))
cutflow-meaning (hist1D h x e) u p w r b _ = refl
cutflow-meaning (along f a) u p w r b distinct =
  trans (cutflow-meaning a u p w _ b distinct)
    (cong (λ m → table u (λ K → only b (count K m)) (cutSites (at p) a))
          (sym (meaning-arr u f a (p , w) r)))
cutflow-meaning (bind es a) u p w r b distinct =
  trans (cutflow-meaning a u p w _ b distinct)
    (cong (λ m → table u (λ K → only b (count K m)) (cutSites (at p) a))
          (sym (meaning-bind u es a (p , w) r)))
cutflow-meaning (each {fs} c es a) u p w r b distinct =
  trans (cong (λ t → foldl (λ t o → zipWith mergeCutEntry t (body o b)) t (lookupRow r c))
              (cutflow-meaning a u p w (innerRow {fs} zeroObj r′) false distinct))
    (trans (loop (lookupRow r c) (λ _ → 0#))
      (table-cong u ks λ {K} _ →
         trans (Reducer.identityˡ countsR _)
               (cong (λ l → only b (count K l)) (sym (meaning-each u c es a (p , w) r)))))
  where
    r′ = bindRow (evalExprs u r es) r
    ks = cutSites (at p) a
    m  : ORow fs → List Record
    m o = meaning u a (p , w) (innerRow {fs} o r′)

    body : ORow fs → Bool → List CutEntry
    body o reached = cutflow a (mkCutCtx (innerRow {fs} o r′) (at p) w u reached)

    loop : ∀ os (acc : Key → Counts)
         → foldl (λ t o → zipWith mergeCutEntry t (body o b)) (table u acc ks) os
           ≡ table u (λ K → acc K ∙ only b (count K (concatMap m os))) ks
    loop [] acc =
      table-cong u ks λ {K} _ →
        sym (trans (cong (acc K ∙_) (none b)) (Cn.identityʳ _))
      where
        none : ∀ b → only b 0# ≡ 0#
        none true  = refl
        none false = refl
    loop (o ∷ os) acc =
      trans (cong (λ t → foldl (λ t o → zipWith mergeCutEntry t (body o b)) t os)
               (trans (cong (zipWith mergeCutEntry (table u acc ks))
                            (cutflow-meaning a u p w (innerRow {fs} o r′) b distinct))
                      (merge u acc (λ K → only b (count K (m o))) ks)))
        (trans (loop os (λ K → acc K ∙ only b (count K (m o))))
          (table-cong u ks λ {K} _ →
             trans (Reducer.assoc countsR (acc K) _ _)
               (cong (acc K ∙_)
                 (sym (trans (cong (only b) (count-++ K (m o) (concatMap m os)))
                             (only-∙ b _ _))))))

------------------------------------------------------------------------
-- Events and streams
------------------------------------------------------------------------

private
  -- One table for each universe.
  tables : (Universe → Key → Counts) → List Key → List Universe → List CutEntry
  tables f ks = concatMap (λ u → table u (f u) ks)

  merge-tables : ∀ f g ks us
               → zipWith mergeCutEntry (tables f ks us) (tables g ks us)
                 ≡ tables (λ u K → f u K ∙ g u K) ks us
  merge-tables f g ks []       = refl
  merge-tables f g ks (u ∷ us) = go ks
    where
      go : ∀ xs → zipWith mergeCutEntry (table u (f u) xs ++ tables f ks us)
                                        (table u (g u) xs ++ tables g ks us)
                  ≡ table u (λ K → f u K ∙ g u K) xs ++ tables (λ u K → f u K ∙ g u K) ks us
      go []       = merge-tables f g ks us
      go (K ∷ xs) = cong (_ ∷_) (go xs)

private
  -- Counting the ticks of the bags of some events, added up, is counting them
  -- in all the bags together.
  row-concat : ∀ u (a : Analysis Γ) K es
             → count K (concatMap (meaningEvent u a) es) ≡ rowContent u a K es
  row-concat u a K es =
    trans (Cn.reduce-concatMap (pick K) (meaningEvent u a) es)
          (sym (Cn.reduce-map (count K) (meaningEvent u a) es))

  row-one : ∀ u (a : Analysis Γ) K e → count K (meaningEvent u a e) ≡ rowContent u a K (e ∷ [])
  row-one u a K e = sym (Cn.identityʳ _)

cutflow-event
  : (a : Analysis Γ) → Unique (cutSites "" a) → ∀ vs e
  → cutflowUnder vs a e ≡ streamCutflowUnder vs a (e ∷ [])
cutflow-event a distinct vs e =
  LP.concatMap-cong
    (λ u → trans (cutflow-meaning a u [] (weight e) (row e) true distinct)
                 (table-cong u (cutSites "" a) λ {K} _ → row-one u a K e))
    (universes vs)

cutflow-stream
  : (a : Analysis Γ) → Unique (cutSites "" a) → ∀ es
  → cutflowStream a es ≡ streamCutflow a es
cutflow-stream a distinct [] =
  LP.concatMap-cong
    (λ u → LP.map-cong (λ (p , n) → refl) (cutSites "" a))
    (universes (variations a))
cutflow-stream {Γ = Γ} a distinct (e ∷ es) =
  trans (cong (λ t → foldl step t es) (one e))
    (trans (loop es (λ u K → count K (meaningEvent u a e)))
      (LP.concatMap-cong
        (λ u → table-cong u ks λ {K} _ →
           trans (sym (count-++ K (meaningEvent u a e) _)) (row-concat u a K (e ∷ es)))
        us))
  where
    ks = cutSites "" a
    us = universes (variations a)

    step : List CutEntry → Event Γ → List CutEntry
    step t e′ = zipWith mergeCutEntry t (evalCutflow a e′)

    one : ∀ e → evalCutflow a e ≡ tables (λ u K → count K (meaningEvent u a e)) ks us
    one e =
      LP.concatMap-cong
        (λ u → cutflow-meaning a u [] (weight e) (row e) true distinct) us

    loop : ∀ es (acc : Universe → Key → Counts)
         → foldl step (tables acc ks us) es
           ≡ tables (λ u K → acc u K ∙ count K (concatMap (meaningEvent u a) es)) ks us
    loop [] acc =
      LP.concatMap-cong (λ u → table-cong u ks λ {K} _ → sym (Cn.identityʳ (acc u K))) us
    loop (e ∷ es) acc =
      trans (cong (λ t → foldl step t es)
               (trans (cong (zipWith mergeCutEntry (tables acc ks us)) (one e))
                      (merge-tables acc (λ u K → count K (meaningEvent u a e)) ks us)))
        (trans (loop es (λ u K → acc u K ∙ count K (meaningEvent u a e)))
          (LP.concatMap-cong
            (λ u → table-cong u ks λ {K} _ →
               trans (Reducer.assoc countsR (acc u K) _ _)
                     (cong (acc u K ∙_) (sym (count-++ K (meaningEvent u a e) _))))
            us))

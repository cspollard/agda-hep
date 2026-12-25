{-# OPTIONS --without-K --safe #-}

-- The evaluator `HEP.Backend.Cutflow` gives the cutflow of the specification
-- (`HEP.Semantics.Specification`): at every point, the entry at each site of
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
open import HEP.DSL.Generators using (Gen; pathᵍ; belowᵍ)
open import HEP.Semantics.Constructs using (gen-path; payload-rows; tickNames)
open import HEP.Semantics.Generators using (gen)
open import HEP.Semantics.Output using (fillᵖ; tickᵖ; notedᵖ; payloadˡ; place)
open import HEP.Semantics.Weighted using (W; _·_)
open import HEP.DSL.Point using (Point)
open import HEP.DSL.Variations using (universes; defaultPoints)
open import HEP.Backend.Eval
open import HEP.Backend.Cutflow
open import HEP.DSL.Sites using (_≟ᵏ_)
open import HEP.Semantics.Cutflow using (cutflow)
open import HEP.Semantics.Meaning
open import HEP.Semantics.Specification
open import HEP.Semantics.Specification public using (Key; count; countAt; entryOf)
open import HEP.Semantics.Meaning.Eval using (at-++)

open FreeAnalyses using (leaf; act)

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
  Among ks (noted _ _ _ _ _)  = ⊤
  Among ks (ticked p n _ _)   = (at p , n) ∈ ks

  widen : ∀ {ks ks′} → (∀ {K} → K ∈ ks → K ∈ ks′) → ∀ x → Among ks x → Among ks′ x
  widen f (filled _ _ _ _ _) _ = tt
  widen f (noted _ _ _ _ _)  _ = tt
  widen f (ticked _ _ _ _)   m = f m

  among-leaf : ∀ p w m → All (Among (map (at p ,_) (tickNames m))) (map (place p w) m)
  among-leaf p w []                = []
  among-leaf p w (fillᵖ _ _ _ ∷ m) = tt ∷ among-leaf p w m
  among-leaf p w (notedᵖ _ _ _ ∷ m) = tt ∷ among-leaf p w m
  among-leaf p w (tickᵖ _ _ ∷ m)   =
    here refl ∷ All.map (λ {x} → widen there x) (among-leaf p w m)

  among : (a : Analysis Γ) → ∀ u p w r
        → All (Among (cutSites (at p) a)) (meaning u a (p , w) r)
  among empty u p w r = subst (All _) (sym (meaning-none u (p , w) r)) []
  among (a ∥ b) u p w r =
    subst (All _) (sym (meaning-∥ u a b (p , w) r))
      (AllP.++⁺ (All.map (λ {x} → widen ∈-++⁺ˡ x) (among a u p w r))
                (All.map (λ {x} → widen (∈-++⁺ʳ (cutSites (at p) a)) x) (among b u p w r)))
  among (leaf l) u p w r =
    subst (All _) (sym (meaning-leaf u l (p , w) r))
      (subst (λ ns → All (Among (map (at p ,_) ns)) (map (place p w) (payloadˡ u l r)))
             (payload-rows u l r) (among-leaf p w (payloadˡ u l r)))
  among (act g a) u p w r =
    subst (All _) (sym (meaning-act u g a (p , w) r))
      (AllP.concat⁺ (AllP.map⁺ (All.map (λ {y} → one y) (gen-path u g r))))
    where
      one : ∀ y → proj₁ (proj₁ y) ≡ pathᵍ g
          → All (Among (cutSites (belowᵍ (at p) g) a))
                (meaning u a ((p , w) · proj₁ y) (proj₂ y))
      one ((q , v) , x) refl =
        subst (λ s → All (Among (cutSites s a)) (meaning u a (p ++ q , w * v) x))
              (at-++ p q) (among a u (p ++ q) (w * v) x)

  -- So another key counts none of them.
  silent : ∀ {ks K} → K ∉ ks → ∀ {xs} → All (Among ks) xs → count K xs ≡ 0#
  silent K∉ [] = refl
  silent {K = K} K∉ {filled _ _ _ _ _ ∷ _} (_ ∷ a) =
    trans (Reducer.identityˡ countsR _) (silent K∉ a)
  silent {K = K} K∉ {noted _ _ _ _ _ ∷ _} (_ ∷ a) =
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
  table : Point → (Key → Counts) → List Key → List CutEntry
  table u f = map (λ K → entryOf u K (f K))

  table-cong : ∀ u {f g} ks → (∀ {K} → K ∈ ks → f K ≡ g K) → table u f ks ≡ table u g ks
  table-cong u ks p = LP.map-cong-local (All.tabulate λ {K} m → cong (entryOf u K) (p m))

  merge : ∀ u f g ks → zipWith mergeCutEntry (table u f ks) (table u g ks)
                       ≡ table u (λ K → f K ∙ g K) ks
  merge u f g []       = refl
  merge u f g (K ∷ ks) = cong (_ ∷_) (merge u f g ks)

private
  -- The lines of a leaf's ticks, whose keys are distinct.
  leaf-rows : ∀ u p w b m → Unique (map (at p ,_) (tickNames m))
            → concatMap (tickEntry u (at p) w b) m
              ≡ table u (λ K → only b (count K (map (place p w) m)))
                        (map (at p ,_) (tickNames m))
  leaf-rows u p w b []                _ = refl
  leaf-rows u p w b (fillᵖ h x v ∷ m) d =
    trans (leaf-rows u p w b m d)
      (table-cong u (map (at p ,_) (tickNames m)) λ {K} _ →
         cong (only b) (sym (Reducer.identityˡ countsR (count K (map (place p w) m)))))
  leaf-rows u p w b (notedᵖ _ _ _ ∷ m) d =
    trans (leaf-rows u p w b m d)
      (table-cong u (map (at p ,_) (tickNames m)) λ {K} _ →
         cong (only b) (sym (Reducer.identityˡ countsR (count K (map (place p w) m)))))
  leaf-rows u p w b (tickᵖ n q ∷ m)   (fresh ∷ d) =
    cong₂ _∷_ (head b)
      (trans (leaf-rows u p w b m d)
         (table-cong u ks λ {K} K∈ → cong (only b) (sym (tail K K∈))))
    where
      K₀   = at p , n
      ks   = map (at p ,_) (tickNames m)
      rest = map (place p w) m

      K₀∉ : K₀ ∉ ks
      K₀∉ i = All.lookup fresh i refl

      tail : ∀ K → K ∈ ks → count K (ticked p n q w ∷ rest) ≡ count K rest
      tail K K∈ rewrite dec-false (K₀ ≟ᵏ K) (λ e → K₀∉ (subst (_∈ ks) (sym e) K∈)) =
        Reducer.identityˡ countsR _

      first : count K₀ (ticked p n q w ∷ rest) ≡ tick q w
      first rewrite dec-true (K₀ ≟ᵏ K₀) refl =
        trans (cong (tick q w ∙_)
                    (silent K₀∉ (subst (λ ns → All (Among (map (at p ,_) ns)) rest) refl
                                       (among-leaf p w m))))
              (Cn.identityʳ _)

      line : ∀ b q → cutEntry u (at p) n w b q ≡ entryOf u K₀ (only b (tick q w))
      line false q     = refl
      line true  true  = refl
      line true  false = refl

      head : ∀ b → cutEntry u (at p) n w b q
                   ≡ entryOf u K₀ (only b (count K₀ (ticked p n q w ∷ rest)))
      head b = trans (line b q) (cong (λ c → entryOf u K₀ (only b c)) (sym (first′ q refl)))
        where
          first′ : ∀ q′ → q′ ≡ q → count K₀ (ticked p n q w ∷ rest) ≡ tick q w
          first′ _ _ = first

private
  -- A generator's action: the body's tables, added up over the rows it gives.
  cutflow-act
    : ∀ {Δ} (g : Gen Γ Δ) (a : Analysis Δ) u
    → (∀ p w r b → Unique (cutSites (at p) a)
       → cutflow a (mkCutCtx r (at p) w u b)
         ≡ map (λ K → entryOf u K (if b then count K (meaning u a (p , w) r) else 0#))
               (cutSites (at p) a))
    → ∀ p w r b → Unique (cutSites (at p) (act g a))
    → cutflow (act g a) (mkCutCtx r (at p) w u b)
      ≡ map (λ K → entryOf u K (if b then count K (meaning u (act g a) (p , w) r) else 0#))
            (cutSites (at p) (act g a))
  cutflow-act {Δ = Δ} g a u ih p w r b distinct =
    trans (from (gen u g r) (gen-path u g r))
      (table-cong u ks λ {K} _ →
         cong (λ m → only b (count K m)) (sym (meaning-act u g a (p , w) r)))
    where
      ks  = cutSites (belowᵍ (at p) g) a
      ctx = mkCutCtx r (at p) w u b

      m : W × Row Δ → List Record
      m (v , x) = meaning u a ((p , w) · v) x

      body : W × Row Δ → List CutEntry
      body y = cutflow a (rowCtxᶜ ctx y)

      OnPath : W × Row Δ → Set
      OnPath y = proj₁ (proj₁ y) ≡ pathᵍ g

      one : ∀ y → OnPath y → body y ≡ table u (λ K → only b (count K (m y))) ks
      one ((q , v) , x) refl =
        trans (cong (λ s → cutflow a (mkCutCtx x s (w * v) u b)) (sym (at-++ p q)))
          (trans (ih (p ++ q) (w * v) x b
                    (subst (λ s → Unique (cutSites s a)) (sym (at-++ p q)) distinct))
            (cong (λ s → table u (λ K → only b (count K (m ((q , v) , x)))) (cutSites s a))
                  (at-++ p q)))

      loop : ∀ ys → All OnPath ys → (acc : Key → Counts)
           → foldl (zipWith mergeCutEntry) (table u acc ks) (map body ys)
             ≡ table u (λ K → acc K ∙ only b (count K (concatMap m ys))) ks
      loop [] [] acc =
        table-cong u ks λ {K} _ →
          sym (trans (cong (acc K ∙_) (none b)) (Cn.identityʳ _))
        where
          none : ∀ b → only b 0# ≡ 0#
          none true  = refl
          none false = refl
      loop (y ∷ ys) (py ∷ ps) acc =
        trans (cong (λ t → foldl (zipWith mergeCutEntry) t (map body ys))
                 (trans (cong (zipWith mergeCutEntry (table u acc ks)) (one y py))
                        (merge u acc (λ K → only b (count K (m y))) ks)))
          (trans (loop ys ps (λ K → acc K ∙ only b (count K (m y))))
            (table-cong u ks λ {K} _ →
               trans (Reducer.assoc countsR (acc K) _ _)
                 (cong (acc K ∙_)
                   (sym (trans (cong (only b) (count-++ K (m y) (concatMap m ys)))
                               (only-∙ b _ _))))))

      from : ∀ ys → All OnPath ys
           → addRows (zeroRows u ks) (map body ys)
             ≡ table u (λ K → only b (count K (concatMap m ys))) ks
      from [] [] = LP.map-cong (λ (s , n) → sym (none b (s , n))) ks
        where
          none : ∀ b K → entryOf u K (only b 0#) ≡ mkCutEntry u (proj₁ K) (proj₂ K) 0 0 0ℚ 0ℚ
          none true  K = refl
          none false K = refl
      from (y ∷ ys) (py ∷ ps) =
        trans (cong (λ t → foldl (zipWith mergeCutEntry) t (map body ys)) (one y py))
          (trans (loop ys ps (λ K → only b (count K (m y))))
            (table-cong u ks λ {K} _ →
               sym (trans (cong (only b) (count-++ K (m y) (concatMap m ys)))
                          (only-∙ b _ _))))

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
cutflow-meaning (leaf l) u p w r b distinct =
  trans (leaf-rows u p w b (payloadˡ u l r)
          (subst (λ ns → Unique (map (at p ,_) ns)) (sym (payload-rows u l r)) distinct))
    (cong₂ (λ m ns → table u (λ K → only b (count K m)) (map (at p ,_) ns))
           (sym (meaning-leaf u l (p , w) r)) (payload-rows u l r))
cutflow-meaning (act g a) u p w r b distinct =
  cutflow-act g a u (cutflow-meaning a u) p w r b distinct

------------------------------------------------------------------------
-- Events and streams
------------------------------------------------------------------------

private
  -- One table for each point.
  tables : (Point → Key → Counts) → List Key → List Point → List CutEntry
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
    (universes (defaultPoints a))
cutflow-stream {Γ = Γ} a distinct (e ∷ es) =
  trans (cong (λ t → foldl step t es) (one e))
    (trans (loop es (λ u K → count K (meaningEvent u a e)))
      (LP.concatMap-cong
        (λ u → table-cong u ks λ {K} _ →
           trans (sym (count-++ K (meaningEvent u a e) _)) (row-concat u a K (e ∷ es)))
        us))
  where
    ks = cutSites "" a
    us = universes (defaultPoints a)

    step : List CutEntry → Event Γ → List CutEntry
    step t e′ = zipWith mergeCutEntry t (evalCutflow a e′)

    one : ∀ e → evalCutflow a e ≡ tables (λ u K → count K (meaningEvent u a e)) ks us
    one e =
      LP.concatMap-cong
        (λ u → cutflow-meaning a u [] (weight e) (row e) true distinct) us

    loop : ∀ es (acc : Point → Key → Counts)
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

{-# OPTIONS --without-K --safe #-}

-- Soundness of `HEP.DSL.Dependence`, for the evaluators.
--
-- What a point can change is proved of `meaning`
-- (`HEP.Semantics.Meaning.Nominal`), and the fills of `HEP.Backend.Eval` are
-- the fills among those records, so `eval-unmentioned` and
-- `unreached-is-nominal` follow. The statement for a cutflow holds with no
-- condition on the rows' keys, unlike the agreement of `HEP.Backend.Cutflow`
-- with the specification, so it is proved of that evaluator directly.
--
-- Also here: `slice` is the part of an analysis that fills one histogram, and
-- the rows of a cutflow are those the syntax declares.
module HEP.Semantics.Dependence where

open import Data.Bool.Base using (Bool; true; false; _∨_; if_then_else_; T)
open import Data.List.Base
  using (List; []; _∷_; [_]; _++_; map; concatMap; zipWith; foldl; filterᵇ; fromMaybe)
import Data.Bool.ListAction
open import Data.List.Properties
  using (map-++; filter-++; map-∘; map-cong; map-concatMap; concatMap-cong; concatMap-map;
         ∷-injectiveʳ)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (map⁺)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (_×_; _,_; proj₁)
open import Data.Rational.Base using (ℚ; _*_)
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary.Decidable.Core using (T?)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Algebra using (foldAnalysis)
open import HEP.DSL.Dependence
open import HEP.DSL.Generators
open import HEP.DSL.Point using (Point; nominal)
open import HEP.Backend.Eval
open import HEP.Backend.Cutflow
open import HEP.Semantics using (⟦_⟧)
open import HEP.Semantics.Constructs
open import HEP.Semantics.Generators using (gen)
open import HEP.Semantics.Output
  using (Payload; fillᵖ; tickᵖ; notedᵖ; payloadˡ; Record; filled; ticked; noted; place)
import HEP.Semantics.Output as Out
open import HEP.Semantics.Unused using (∨-false; ∨-falseʳ)
open import HEP.Semantics.Weighted using (W)
open import HEP.Semantics.Meaning using (meaning)
open import HEP.Semantics.Meaning.Eval using (embeds)
open import HEP.Semantics.Meaning.Nominal using (meaning-unmentioned)

open FreeAnalyses using (leaf; act)

private
  variable
    Γ : Schema

------------------------------------------------------------------------
-- Fills
------------------------------------------------------------------------

retag : Point → FillRecord → FillRecord
retag u f = record f { varId = u }

private
  retag-fills : ∀ u m → concatMap (Out.fills u) m ≡ map (retag u) (concatMap (Out.fills nominal) m)
  retag-fills u m =
    trans (concatMap-cong one m) (sym (map-concatMap (retag u) (Out.fills nominal) m))
    where
      one : ∀ x → Out.fills u x ≡ map (retag u) (Out.fills nominal x)
      one (filled _ _ _ _ _) = refl
      one (ticked _ _ _ _)   = refl
      one (noted _ _ _ _ _)  = refl

eval-unmentioned
  : ∀ (a : Analysis Γ) π r p w → mentions π a ≡ false
  → ⟦ a ⟧ (mkCtx r p w π)
    ≡ map (retag π) (⟦ a ⟧ (mkCtx r p w nominal))
eval-unmentioned a π r p w q =
  trans (embeds a π [ p ] w r)
    (trans (cong (concatMap (Out.fills π)) (meaning-unmentioned π a q [ p ] w r))
      (trans (retag-fills π (meaning nominal a ([ p ] , w) r))
             (cong (map (retag π)) (sym (embeds a nominal [ p ] w r)))))

-- The fills of one histogram.
fillsAt : String → List FillRecord → List FillRecord
fillsAt h = filterᵇ (λ f → sameHist (histPath f) h)

private
  split : ∀ h xs ys → fillsAt h (xs ++ ys) ≡ fillsAt h xs ++ fillsAt h ys
  split h = filter-++ (λ f → T? (sameHist (histPath f) h))

  split-concatMap : ∀ {A : Set} h (f : A → List FillRecord) xs
                  → fillsAt h (concatMap f xs) ≡ concatMap (λ x → fillsAt h (f x)) xs
  split-concatMap h f []       = refl
  split-concatMap h f (x ∷ xs) =
    trans (split h (f x) _) (cong (fillsAt h (f x) ++_) (split-concatMap h f xs))

  -- The fills of a leaf are all of the histogram it names, or there are none.
  leaf-fillsAt
    : ∀ h (l : Leaf Γ) ctx
    → fillsAt h (⟦ leaf l ⟧ ctx)
      ≡ (if fills h (ctxPath ctx) (leaf l) then ⟦ leaf l ⟧ ctx else [])
  leaf-fillsAt h l (mkCtx r p w u) =
    by (histNameˡ l) (payload-hists u l r)
    where
      out : List Payload → List FillRecord
      out m = concatMap (Out.fills u) (map (place [ p ] w) m)

      none : ∀ m → fillNames m ≡ [] → out m ≡ []
      none []                _ = refl
      none (fillᵖ _ _ _ ∷ m) ()
      none (tickᵖ _ _ ∷ m)   e = none m e
      none (notedᵖ _ _ _ ∷ m) e = none m e

      one : ∀ n m → All (_≡ n) (fillNames m)
          → fillsAt h (out m) ≡ (if sameHist (joinPath p n) h ∨ false then out m else [])
      one n []                _ with sameHist (joinPath p n) h
      ... | true  = refl
      ... | false = refl
      one n (tickᵖ _ _ ∷ m)   a = one n m a
      one n (notedᵖ _ _ _ ∷ m) a = one n m a
      one n (fillᵖ _ x v ∷ m) (refl ∷ a) with sameHist (joinPath p n) h | one n m a
      ... | true  | ih = cong (_ ∷_) ih
      ... | false | ih = ih

      names : ∀ {n} (ns : List String) → ns ≡ n ∷ [] → All (_≡ n) ns
      names _ refl = refl ∷ []

      by : ∀ n? → fillNames (payloadˡ u l r) ≡ fromMaybe n?
         → fillsAt h (out (payloadˡ u l r))
           ≡ (if Data.Bool.ListAction.any (λ q → sameHist q h) (map (joinPath p) (fromMaybe n?))
              then out (payloadˡ u l r) else [])
      by nothing  e = cong (fillsAt h) (none (payloadˡ u l r) e)
      by (just n) e = one n (payloadˡ u l r) (names (fillNames (payloadˡ u l r)) e)

  -- The rows a generator gives, with the path of each.
  along-path : ∀ {Δ} (g : Gen Γ Δ) ctx {P : W × Row Δ → Set}
             → (∀ y → ctxPath (rowCtx ctx y) ≡ belowᵍ (ctxPath ctx) g → P y)
             → All P (gen (ctxVar ctx) g (ctxRow ctx))
  along-path g ctx f =
    All.map (λ {y} e → f y (cong (foldl joinPath (ctxPath ctx)) e))
            (gen-path (ctxVar ctx) g (ctxRow ctx))

  concatMap-local : ∀ {A B : Set} {f g : A → List B} {xs}
                  → All (λ x → f x ≡ g x) xs → concatMap f xs ≡ concatMap g xs
  concatMap-local []      = refl
  concatMap-local (p ∷ a) = cong₂ _++_ p (concatMap-local a)

  concatMap-none : ∀ {A B : Set} (xs : List A) → concatMap (λ _ → [] {A = B}) xs ≡ []
  concatMap-none []       = refl
  concatMap-none (_ ∷ xs) = concatMap-none xs

-- Something that does not fill `h` produces no fills of `h`, anywhere.
unfilled : ∀ h (a : Analysis Γ) ctx → fills h (ctxPath ctx) a ≡ false
         → fillsAt h (⟦ a ⟧ ctx) ≡ []
unfilled h empty ctx _ = refl
unfilled h (a ∥ b) ctx p =
  trans (split h (⟦ a ⟧ ctx) (⟦ b ⟧ ctx))
    (cong₂ _++_ (unfilled h a ctx (∨-false (fills h (ctxPath ctx) a) p))
                (unfilled h b ctx (∨-falseʳ (fills h (ctxPath ctx) a) p)))
unfilled h (leaf l) ctx p =
  trans (leaf-fillsAt h l ctx) (cong (λ b → if b then ⟦ leaf l ⟧ ctx else []) p)
unfilled h (act g a) ctx p =
  trans (split-concatMap h _ rows)
    (trans (concatMap-local
              (along-path g ctx λ y e →
                 unfilled h a (rowCtx ctx y) (trans (cong (λ q → fills h q a) e) p)))
           (concatMap-none rows))
  where rows = gen (ctxVar ctx) g (ctxRow ctx)

-- A histogram is filled by its slice alone, at every point.
fills-slice : ∀ h (a : Analysis Γ) ctx
            → fillsAt h (⟦ a ⟧ ctx) ≡ ⟦ slice h (ctxPath ctx) a ⟧ ctx
fills-slice h empty ctx = refl
fills-slice h (a ∥ b) ctx =
  trans (split h (⟦ a ⟧ ctx) (⟦ b ⟧ ctx))
        (cong₂ _++_ (fills-slice h a ctx) (fills-slice h b ctx))
fills-slice h (leaf l) ctx =
  trans (leaf-fillsAt h l ctx) (sym (push (fills h (ctxPath ctx) (leaf l))))
  where
    push : ∀ b → ⟦ if b then leaf l else empty ⟧ ctx ≡ (if b then ⟦ leaf l ⟧ ctx else [])
    push true  = refl
    push false = refl
fills-slice h (act g a) ctx with fills h (belowᵍ (ctxPath ctx) g) a in eq
... | false = unfilled h (act g a) ctx eq
... | true  =
  trans (split-concatMap h _ (gen (ctxVar ctx) g (ctxRow ctx)))
        (concatMap-local
           (along-path g ctx λ y e →
              trans (fills-slice h a (rowCtx ctx y))
                    (cong (λ q → ⟦ slice h q a ⟧ (rowCtx ctx y)) e)))

-- The statement histogram backends rely on: a point that does not reach a
-- histogram leaves its fills exactly as they are nominally (same order, values
-- and weights; only the tag differs).
unreached-is-nominal
  : ∀ (a : Analysis Γ) π h → reaches a π h ≡ false → ∀ (e : Event Γ) →
    fillsAt h (⟦ a ⟧ (mkCtx (row e) "" (weight e) π))
    ≡ map (retag π) (fillsAt h (⟦ a ⟧ (mkCtx (row e) "" (weight e) nominal)))
unreached-is-nominal a π h p e =
  trans (fills-slice h a _)
    (trans (eval-unmentioned (slice h "" a) π (row e) "" (weight e) p)
           (cong (map (retag π)) (sym (fills-slice h a _))))

------------------------------------------------------------------------
-- Cutflows
------------------------------------------------------------------------

retagCut : Point → CutEntry → CutEntry
retagCut u c = record c { cutVar = u }

-- Which cut a line of a cutflow is about.
cutKey : CutEntry → String × String
cutKey c = cutPath c , cutName c

private
  cutflow : Analysis Γ → CutCtx Γ → List CutEntry
  cutflow = foldAnalysis cutflowAlg

  retag-merge : ∀ u t s → map (retagCut u) (zipWith mergeCutEntry t s)
                          ≡ zipWith mergeCutEntry (map (retagCut u) t) (map (retagCut u) s)
  retag-merge u []      s       = refl
  retag-merge u (_ ∷ t) []      = refl
  retag-merge u (_ ∷ t) (_ ∷ s) = cong (_ ∷_) (retag-merge u t s)

  retag-add : ∀ u z ts → map (retagCut u) (addRows z ts)
                         ≡ addRows (map (retagCut u) z) (map (map (retagCut u)) ts)
  retag-add u z []       = refl
  retag-add u z (t ∷ ts) = go t ts
    where
      go : ∀ t ts → map (retagCut u) (foldl (zipWith mergeCutEntry) t ts)
                    ≡ foldl (zipWith mergeCutEntry) (map (retagCut u) t)
                            (map (map (retagCut u)) ts)
      go t []       = refl
      go t (s ∷ ss) =
        trans (go (zipWith mergeCutEntry t s) ss)
              (cong (λ x → foldl (zipWith mergeCutEntry) x (map (map (retagCut u)) ss))
                    (retag-merge u t s))

  -- A tick looks at no observed value, and its point is only a tag.
  tick-unobserved : ∀ u p w m x → tickEntry u p w m x ≡ tickEntry u p w m (unobserved x)
  tick-unobserved u p w m (fillᵖ _ _ _) = refl
  tick-unobserved u p w m (tickᵖ _ _)   = refl
  tick-unobserved u p w m (notedᵖ _ _ _) = refl

  tick-retag : ∀ u p w m x → tickEntry u p w m x ≡ map (retagCut u) (tickEntry nominal p w m x)
  tick-retag u p w m     (fillᵖ _ _ _)   = refl
  tick-retag u p w false (tickᵖ _ _)     = refl
  tick-retag u p w true  (tickᵖ _ true)  = refl
  tick-retag u p w true  (tickᵖ _ false) = refl
  tick-retag u p w m     (notedᵖ _ _ _)  = refl

-- A point that no cut or scale factor depends on leaves the cutflow as it
-- is nominally, whatever it does to observables.
cutflow-unselected
  : ∀ (a : Analysis Γ) π r p w m → selects π a ≡ false
  → cutflow a (mkCutCtx r p w π m)
    ≡ map (retagCut π) (cutflow a (mkCutCtx r p w nominal m))
cutflow-unselected empty π r p w m _ = refl
cutflow-unselected (a ∥ b) π r p w m q =
  trans (cong₂ _++_ (cutflow-unselected a π r p w m (∨-false (selects π a) q))
                    (cutflow-unselected b π r p w m (∨-falseʳ (selects π a) q)))
        (sym (map-++ (retagCut π) (cutflow a (mkCutCtx r p w nominal m)) _))
cutflow-unselected (leaf l) π r p w m q =
  trans (unseen (payloadˡ π l r))
    (trans (cong (concatMap (tickEntry π p w m))
                 (payload-blind π l r q))
      (trans (sym (unseen (payloadˡ nominal l r)))
        (trans (concatMap-cong (tick-retag π p w m) (payloadˡ nominal l r))
               (sym (map-concatMap (retagCut π) _ (payloadˡ nominal l r))))))
  where
    unseen : ∀ ms → concatMap (tickEntry π p w m) ms
                    ≡ concatMap (tickEntry π p w m) (map unobserved ms)
    unseen ms = trans (concatMap-cong (tick-unobserved π p w m) ms)
                      (sym (concatMap-map _ unobserved ms))
cutflow-unselected {Γ = Γ} (act g a) π r p w m q =
  trans (cong₂ addRows (map-∘ ks) tables)
        (sym (retag-add π (zeroRows nominal ks) (map (body nominal) (gen nominal g r))))
  where
    ks = cutSites (belowᵍ p g) a

    body : Point → _ → List CutEntry
    body u y = cutflow a (rowCtxᶜ (mkCutCtx r p w u m) y)

    rows : gen π g r ≡ gen nominal g r
    rows = gen-unused π g r (∨-false (usesᵍ π g) q)

    each-row : ∀ y → body π y ≡ map (retagCut π) (body nominal y)
    each-row ((s , x) , r′) =
      cutflow-unselected a π r′ (foldl joinPath p s) (w * x) m (∨-falseʳ (usesᵍ π g) q)

    tables : map (body π) (gen π g r)
             ≡ map (map (retagCut π)) (map (body nominal) (gen nominal g r))
    tables =
      trans (cong (map (body π)) rows)
        (trans (map-cong each-row (gen nominal g r)) (map-∘ (gen nominal g r)))

private
  keys-merge : ∀ t s → map cutKey t ≡ map cutKey s
             → map cutKey (zipWith mergeCutEntry t s) ≡ map cutKey t
  keys-merge []      []      _ = refl
  keys-merge (x ∷ t) (y ∷ s) p =
    cong (cutKey x ∷_) (keys-merge t s (∷-injectiveʳ p))

  keys-add : ∀ ks z ts → map cutKey z ≡ ks → All (λ t → map cutKey t ≡ ks) ts
           → map cutKey (addRows z ts) ≡ ks
  keys-add ks z []       e _       = e
  keys-add ks z (t ∷ ts) _ (e ∷ a) = go t ts e a
    where
      go : ∀ t ts → map cutKey t ≡ ks → All (λ s → map cutKey s ≡ ks) ts
         → map cutKey (foldl (zipWith mergeCutEntry) t ts) ≡ ks
      go t []       e _        = e
      go t (s ∷ ss) e (e′ ∷ a) =
        go _ ss (trans (keys-merge t s (trans e (sym e′))) e) a

  keys-zero : ∀ u ks → map cutKey (zeroRows u ks) ≡ ks
  keys-zero u []       = refl
  keys-zero u (_ ∷ ks) = cong (_ ∷_) (keys-zero u ks)

  keys-ticks : ∀ u p w m ms → map cutKey (concatMap (tickEntry u p w m) ms)
                              ≡ map (p ,_) (tickNames ms)
  keys-ticks u p w m     []                    = refl
  keys-ticks u p w m     (fillᵖ _ _ _ ∷ ms)    = keys-ticks u p w m ms
  keys-ticks u p w false (tickᵖ _ _ ∷ ms)      = cong (_ ∷_) (keys-ticks u p w false ms)
  keys-ticks u p w true  (tickᵖ _ true ∷ ms)   = cong (_ ∷_) (keys-ticks u p w true ms)
  keys-ticks u p w true  (tickᵖ _ false ∷ ms)  = cong (_ ∷_) (keys-ticks u p w true ms)
  keys-ticks u p w m     (notedᵖ _ _ _ ∷ ms)   = keys-ticks u p w m ms

-- The cuts a cutflow lists, and their order, are read off the syntax: they do
-- not depend on the event, the weight or the variation.
cutflow-sites
  : ∀ (a : Analysis Γ) r p w u m
  → map cutKey (cutflow a (mkCutCtx r p w u m)) ≡ cutSites p a
cutflow-sites empty r p w u m = refl
cutflow-sites (a ∥ b) r p w u m =
  trans (map-++ cutKey (cutflow a (mkCutCtx r p w u m)) _)
        (cong₂ _++_ (cutflow-sites a r p w u m) (cutflow-sites b r p w u m))
cutflow-sites (leaf l) r p w u m =
  trans (keys-ticks u p w m (payloadˡ u l r)) (cong (map (p ,_)) (payload-rows u l r))
cutflow-sites (act g a) r p w u m =
  keys-add ks (zeroRows u ks) _ (keys-zero u ks)
    (map⁺ (All.map (λ {y} e → one y e) (gen-path u g r)))
  where
    ks = cutSites (belowᵍ p g) a

    one : ∀ y → proj₁ (proj₁ y) ≡ pathᵍ g
        → map cutKey (cutflow a (rowCtxᶜ (mkCutCtx r p w u m) y)) ≡ ks
    one ((s , x) , r′) refl = cutflow-sites a r′ (belowᵍ p g) (w * x) u m

-- So cutflows line up, and merging entry by entry (`cutflowStream`, or adding
-- the arrays a kernel fills) is sound.
cutflow-aligned
  : ∀ (a : Analysis Γ) r r′ p w w′ u u′ m m′
  → map cutKey (cutflow a (mkCutCtx r p w u m))
    ≡ map cutKey (cutflow a (mkCutCtx r′ p w′ u′ m′))
cutflow-aligned a r r′ p w w′ u u′ m m′ =
  trans (cutflow-sites a r p w u m) (sym (cutflow-sites a r′ p w′ u′ m′))

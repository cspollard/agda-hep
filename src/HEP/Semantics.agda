{-# OPTIONS --without-K --safe #-}

-- What an analysis MEANS, and when two analyses mean the same thing.
--
-- The denotation of `a` in a context (which includes the active variation) is
-- the list of fills the evaluator produces. Two analyses are equivalent (`a ≋ b`) when, in every
-- context, their fill lists are permutations of each other. Order is
-- deliberately ignored: every histogram content is a sum over fills
-- (`≋-observe`). Cutflows are NOT preserved by `≋`.
--
-- See `docs/Semantics.md`.
module HEP.Semantics where

open import Data.Bool.Base using (true; false; if_then_else_)
open import Data.List.Base using (foldl; List; []; _∷_; _++_; foldr; concatMap)
open import Data.List.Properties using (concatMap-++; ++-assoc)
open import Data.List.Relation.Binary.Permutation.Propositional
  using (_↭_; refl; prep; swap; trans; ↭-reflexive; ↭-sym)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties
  using (++⁺)
open import Data.Maybe.Base using (just)
open import Data.Nat.Base using (ℕ)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; cong; cong₂; module ≡-Reasoning)
  renaming (trans to ≡-trans)

open import HEP.Core.Algebra using (Algebra; algebra; cata)
open import HEP.DSL.Types
open import Data.List.Base using () renaming (_++_ to _++ˡ_)
open import HEP.DSL.Analysis
open import HEP.DSL.Generators using (Gen; withinᵍ; keepᵍ; weighᵍ; arrᵍ; eachᵍ; bindᵍ)
open import HEP.Semantics.Generators using (gen)
open import HEP.DSL.Arrow using (_⇒_)
open import HEP.DSL.Algebra using (foldAnalysis)
open import HEP.DSL.Variations using (Universe; universes; variations)
open import HEP.Backend.Eval

open FreeAnalyses using (act)

private
  variable
    Γ : Schema
    a a′ b b′ c : Analysis Γ

⟦_⟧ : Analysis Γ → EvalCtx Γ → List FillRecord
⟦ a ⟧ = foldAnalysis evalAlg a

------------------------------------------------------------------------
-- Equivalence
------------------------------------------------------------------------

infix 3 _≋_

record _≋_ {Γ} (a b : Analysis Γ) : Set where
  constructor mk≋
  field
    at : ∀ ctx → ⟦ a ⟧ ctx ↭ ⟦ b ⟧ ctx

open _≋_ public

-- Exactly the same fills in the same order.
exact : (∀ ctx → ⟦ a ⟧ ctx ≡ ⟦ b ⟧ ctx) → a ≋ b
exact p = mk≋ λ ctx → ↭-reflexive (p ctx)

≋-refl : a ≋ a
≋-refl = mk≋ λ _ → refl

≋-sym : a ≋ b → b ≋ a
≋-sym p = mk≋ λ ctx → ↭-sym (at p ctx)

≋-trans : a ≋ b → b ≋ c → a ≋ c
≋-trans p q = mk≋ λ ctx → trans (at p ctx) (at q ctx)

------------------------------------------------------------------------
-- Congruence: equivalent parts may be replaced anywhere
------------------------------------------------------------------------

∥-cong : a ≋ a′ → b ≋ b′ → (a ∥ b) ≋ (a′ ∥ b′)
∥-cong p q = mk≋ λ ctx → ++⁺ (at p ctx) (at q ctx)

private
  concatMap-↭ : ∀ {A : Set} {f g : A → List FillRecord} → (∀ x → f x ↭ g x)
              → ∀ xs → concatMap f xs ↭ concatMap g xs
  concatMap-↭ p []       = refl
  concatMap-↭ p (x ∷ xs) = ++⁺ (p x) (concatMap-↭ p xs)

-- Under any generator.
act-cong : ∀ {Δ} (g : Gen Γ Δ) {a b : Analysis Δ} → a ≋ b → act g a ≋ act g b
act-cong g p = mk≋ λ ctx →
  concatMap-↭ (λ y → at p (rowCtx ctx y)) (gen (ctxVar ctx) g (ctxRow ctx))

channel-cong : ∀ s → a ≋ b → channel s a ≋ channel s b
channel-cong s = act-cong (withinᵍ s)

guard-cong : ∀ (q : Expr Γ bool) → a ≋ b → guard q a ≋ guard q b
guard-cong q = act-cong (keepᵍ q)

when-cong : ∀ (q : Expr Γ bool) → a ≋ b → when q a ≋ when q b
when-cong q p = mk≋ λ ctx → at (guard-cong q p) ctx

branch-cong : ∀ (q : Expr Γ bool) → a ≋ a′ → b ≋ b′ → branch q a b ≋ branch q a′ b′
branch-cong q p r = ∥-cong ≋-refl (∥-cong (guard-cong q p) (guard-cong (notB q) r))

withSF-cong : ∀ k (w : Expr Γ num) → a ≋ b → withSF k w a ≋ withSF k w b
withSF-cong k w = act-cong (weighᵍ k w)

bind-cong : ∀ {vs} (es : Exprs Γ vs) {a b : Analysis (vars vs ++ˡ Γ)}
          → a ≋ b → bind es a ≋ bind es b
bind-cong es = act-cong (bindᵍ es)

along-cong : ∀ {Δ} (f : Γ ⇒ Δ) {a b : Analysis Δ} → a ≋ b → along f a ≋ along f b
along-cong f = act-cong (arrᵍ f)

each-cong : ∀ {fs vs} (c : Ref Γ (objs fs)) (es : Exprs Γ vs)
              {a b : Analysis (inner fs (vars vs ++ˡ Γ))}
          → a ≋ b → each c es a ≋ each c es b
each-cong c es = act-cong (eachᵍ c es)

------------------------------------------------------------------------
-- What each generator does to the context
------------------------------------------------------------------------

private
  -- One row, of weight `v`.
  one-row : ∀ (a : Analysis Γ) r p w u
          → ⟦ a ⟧ (mkCtx r p (w * 1ℚ) u) ++ [] ≡ ⟦ a ⟧ (mkCtx r p w u)
  one-row a r p w u =
    ≡-trans (Data.List.Properties.++-identityʳ _)
            (cong (λ v → ⟦ a ⟧ (mkCtx r p v u)) (ℚP.*-identityʳ w))

eval-within : ∀ s (a : Analysis Γ) ctx
            → ⟦ channel s a ⟧ ctx
              ≡ ⟦ a ⟧ (record ctx { ctxPath = joinPath (ctxPath ctx) s })
eval-within s a (mkCtx r p w u) = one-row a r (joinPath p s) w u

eval-keep : ∀ (c : Expr Γ bool) a ctx
          → ⟦ guard c a ⟧ ctx ≡ (if evalIn ctx c then ⟦ a ⟧ ctx else [])
eval-keep c a (mkCtx r p w u) with evalExpr u r c
... | true  = one-row a r p w u
... | false = refl

eval-weigh : ∀ k (v : Expr Γ num) a ctx
           → ⟦ withSF k v a ⟧ ctx
             ≡ ⟦ a ⟧ (record ctx { ctxWeight = ctxWeight ctx * evalIn ctx v })
eval-weigh k v a ctx = Data.List.Properties.++-identityʳ _

eval-arr : ∀ {Δ} (f : Γ ⇒ Δ) (a : Analysis Δ) r p w u
         → ⟦ along f a ⟧ (mkCtx r p w u) ≡ ⟦ a ⟧ (mkCtx (⟦ f ⟧⇒ u r) p w u)
eval-arr f a r p w u = one-row a (⟦ f ⟧⇒ u r) p w u

eval-bind : ∀ {vs} (es : Exprs Γ vs) a r p w u
          → ⟦ bind es a ⟧ (mkCtx r p w u)
            ≡ ⟦ a ⟧ (mkCtx (bindRow (evalExprs u r es) r) p w u)
eval-bind es a r p w u = one-row a (bindRow (evalExprs u r es) r) p w u

eval-each : ∀ {fs vs} (c : Ref Γ (objs fs)) (es : Exprs Γ vs)
              (a : Analysis (inner fs (vars vs ++ˡ Γ))) r p w u
          → ⟦ each c es a ⟧ (mkCtx r p w u)
            ≡ concatMap (λ o → ⟦ a ⟧ (mkCtx (innerRow o (bindRow (evalExprs u r es) r)) p w u))
                        (lookupRow r c)
eval-each c es a r p w u =
  ≡-trans (Data.List.Properties.concatMap-map _ _ (lookupRow r c))
    (Data.List.Properties.concatMap-cong
       (λ o → cong (λ v → ⟦ a ⟧ (mkCtx (innerRow o (bindRow (evalExprs u r es) r)) p v u))
                   (ℚP.*-identityʳ w))
       (lookupRow r c))

------------------------------------------------------------------------
-- Streams
------------------------------------------------------------------------

-- Splitting the input splits the output: chunked, tail and distributed
-- execution are correct.
evalStream-++ : ∀ (a : Analysis Γ) xs ys
              → evalStream a (xs ++ ys) ≡ evalStream a xs ++ evalStream a ys
evalStream-++ a = concatMap-++ (evalEvent a)

-- The analysis as a single-pass streaming fold.
evalAlgebra : Analysis Γ → Algebra (Event Γ) (List FillRecord)
evalAlgebra a = algebra [] (λ s e → s ++ evalEvent a e)

evalAlgebra-correct : ∀ (a : Analysis Γ) es → cata (evalAlgebra a) es ≡ evalStream a es
evalAlgebra-correct a es = go [] es
  where
    go : ∀ s es → foldl (λ s e → s ++ evalEvent a e) s es ≡ s ++ evalStream a es
    go s []       = sym (Data.List.Properties.++-identityʳ s)
    go s (e ∷ es) = ≡-trans (go (s ++ evalEvent a e) es) (++-assoc s (evalEvent a e) _)

-- Equivalent analyses give permuted fills on every stream, for any choice of
-- variations. The list is a parameter because `a` and `b` need not mention the
-- same ones (e.g. after removing dead code).
≋-evalUnder : a ≋ b → ∀ vs e → evalUnder vs a e ↭ evalUnder vs b e
≋-evalUnder {a = a} {b = b} p vs e = go (universes vs)
  where
    ctx : Universe → EvalCtx _
    ctx = mkCtx (row e) "" (weight e)

    go : ∀ us → concatMap (λ u → ⟦ a ⟧ (ctx u)) us ↭ concatMap (λ u → ⟦ b ⟧ (ctx u)) us
    go []       = refl
    go (u ∷ us) = ++⁺ (at p (ctx u)) (go us)

≋-evalStream : a ≋ b → ∀ vs es → evalStreamUnder vs a es ↭ evalStreamUnder vs b es
≋-evalStream p vs []       = refl
≋-evalStream p vs (e ∷ es) = ++⁺ (≋-evalUnder p vs e) (≋-evalStream p vs es)

------------------------------------------------------------------------
-- Observations: anything that sums a quantity over fills
------------------------------------------------------------------------

-- E.g. the sumw of one bin is `observe f` where `f` returns the weight for
-- fills landing in that bin and 0 otherwise.
observe : (FillRecord → ℚ) → List FillRecord → ℚ
observe f = foldr (λ r total → f r + total) 0ℚ

private
  exchange : ∀ x y z → x + (y + z) ≡ y + (x + z)
  exchange x y z =
    ≡-trans (sym (ℚP.+-assoc x y z))
      (≡-trans (cong (_+ z) (ℚP.+-comm x y)) (ℚP.+-assoc y x z))

observe-↭ : ∀ f {xs ys} → xs ↭ ys → observe f xs ≡ observe f ys
observe-↭ f refl           = refl
observe-↭ f (prep x p)     = cong (f x +_) (observe-↭ f p)
observe-↭ f (swap {ys = ys} x y p) =
  ≡-trans (cong (λ s → f x + (f y + s)) (observe-↭ f p))
          (exchange (f x) (f y) (observe f ys))
observe-↭ f (trans p q)    = ≡-trans (observe-↭ f p) (observe-↭ f q)

-- Histograms from separate chunks merge by addition (`hadd`).
observe-++ : ∀ f xs ys → observe f (xs ++ ys) ≡ observe f xs + observe f ys
observe-++ f []       ys = sym (ℚP.+-identityˡ _)
observe-++ f (x ∷ xs) ys =
  ≡-trans (cong (f x +_) (observe-++ f xs ys)) (sym (ℚP.+-assoc (f x) _ _))

-- THE guarantee: equivalent analyses fill identical histograms, in the nominal
-- and in every varied universe.
≋-observe : a ≋ b → ∀ vs f es
          → observe f (evalStreamUnder vs a es) ≡ observe f (evalStreamUnder vs b es)
≋-observe p vs f es = observe-↭ f (≋-evalStream p vs es)

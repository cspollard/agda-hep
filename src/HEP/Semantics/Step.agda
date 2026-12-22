{-# OPTIONS --without-K --safe #-}

-- What a step means, and the laws of `docs/Categories.md` §4 that need the
-- meaning. Those of syntax (law 1) are in `HEP.DSL.Step`.
--
--   * `stepM k` is an arrow of `HEP.Category.Bag`: a row goes to a bag of
--     weighted rows. `step-⨾`: composition of steps is composition of arrows.
--   * `via-meaning`: the fills of `via k a` are the fills of `a` over that bag,
--     in the same order.
--   * Law 2: `via-cong`, `via-empty`, `via-∥` for fills; `via-congᶠ`,
--     `via-emptyᶠ`, `via-∥ᶠ` for cutflows, rows in order; `cutSites-via`.
--   * Law 3: `via-comm`, any two steps `Γ → Γ` commute, for fills; `via-commᶠ`
--     for cutflows.
--   * Law 4: `where-where`, `weigh-weigh` for fills; `where-whereᶠ`,
--     `weigh-weighᶠ` for cutflows.
--   * Law 5: `via-fuse`, `via-fuseᶠ`.
--
-- The cutflow laws are about the rows of the analysis after the step: a plain
-- step records none. They do not hold of counted steps. Those record once under
-- `∥` and twice when distributed (`test/StepTests.agda`), and their rows depend
-- on the order of the steps.
module HEP.Semantics.Step where

open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.Bool.Properties using (∧-assoc; ∧-comm; ∧-identityʳ)
open import Data.List.Base using (List; []; _∷_; _++_; concatMap)
import Data.List.Properties as LP
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ; _,_)
open import Data.Product.Properties using (,-injectiveʳ-≡)
open import Data.Rational.Base using (ℚ; 1ℚ; _*_)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
open import Axiom.UniquenessOfIdentityProofs using (module Decidable⇒UIP)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Step
open import HEP.DSL.Variations using (Universe)
open import HEP.Backend.Eval
open import HEP.Backend.Cutflow
open import HEP.Category.Bag
open import HEP.Semantics
open import HEP.Semantics.Cutflow
open import HEP.Semantics.Laws

private variable
  Γ Δ Θ : Schema

stepM : Step Γ Δ → Universe → Row Γ → M (Row Δ)
stepM idˢ           u r = ret r
stepM (keep c k)    u r = if evalExpr u r c then stepM k u r else []
stepM (weigh _ w k) u r = scale (evalExpr u r w) (stepM k u r)

step-⨾ : (k : Step Γ Δ) (l : Step Δ Θ) → ∀ u r
       → stepM (k ⨾ l) u r ≡ (stepM k u r >>= stepM l u)
step-⨾ idˢ l u r = sym (>>=-identityˡ r (stepM l u))
step-⨾ (keep c k) l u r with evalExpr u r c
... | true  = step-⨾ k l u r
... | false = refl
step-⨾ (weigh _ w k) l u r =
  trans (cong (scale (evalExpr u r w)) (step-⨾ k l u r))
        (sym (scale->>= (evalExpr u r w) (stepM k u r) (stepM l u)))

------------------------------------------------------------------------
-- The fills after a step
------------------------------------------------------------------------

private
  -- The fills of `a` over a bag of rows, under `ctx`.
  over : Analysis Δ → EvalCtx Γ → M (Row Δ) → List FillRecord
  over a ctx = concatMap λ (w , r) →
    ⟦ a ⟧ (mkCtx r (ctxPath ctx) (ctxWeight ctx * w) (ctxVar ctx))

  over-ret : (a : Analysis Γ) (ctx : EvalCtx Γ) → over a ctx (ret (ctxRow ctx)) ≡ ⟦ a ⟧ ctx
  over-ret a ctx =
    trans (LP.++-identityʳ _)
          (cong (λ w → ⟦ a ⟧ (record ctx { ctxWeight = w })) (ℚP.*-identityʳ _))

  over-scale : ∀ (a : Analysis Δ) (ctx : EvalCtx Γ) v (m : M (Row Δ))
             → over a ctx (scale v m)
               ≡ over a (record ctx { ctxWeight = ctxWeight ctx * v }) m
  over-scale a ctx v m =
    trans (LP.concatMap-map _ _ m)
          (LP.concatMap-cong
            (λ (w , r) → cong (λ z → ⟦ a ⟧ (mkCtx r (ctxPath ctx) z (ctxVar ctx)))
                              (sym (ℚP.*-assoc (ctxWeight ctx) v w))) m)

via-meaning : (k : Step Γ Δ) (a : Analysis Δ) (ctx : EvalCtx Γ)
            → ⟦ via k a ⟧ ctx
              ≡ concatMap (λ (w , r) →
                  ⟦ a ⟧ (mkCtx r (ctxPath ctx) (ctxWeight ctx * w) (ctxVar ctx)))
                  (stepM k (ctxVar ctx) (ctxRow ctx))
via-meaning idˢ a ctx = sym (over-ret a ctx)
via-meaning (keep c k) a ctx with evalIn ctx c
... | true  = via-meaning k a ctx
... | false = refl
via-meaning (weigh _ w k) a ctx =
  trans (via-meaning k a _)
        (sym (over-scale a ctx (evalIn ctx w) (stepM k (ctxVar ctx) (ctxRow ctx))))

------------------------------------------------------------------------
-- A step passes or fails an event, and gives it a factor
------------------------------------------------------------------------

passes : Step Γ Δ → Universe → Row Γ → Bool
passes idˢ           u r = true
passes (keep c k)    u r = evalExpr u r c ∧ passes k u r
passes (weigh _ _ k) u r = passes k u r

factor : Step Γ Δ → Universe → Row Γ → ℚ
factor idˢ           u r = 1ℚ
factor (keep _ k)    u r = factor k u r
factor (weigh _ w k) u r = evalExpr u r w * factor k u r

-- The row that what comes after reads.
after : Step Γ Δ → Row Γ → Row Δ
after idˢ           r = r
after (keep _ k)    r = after k r
after (weigh _ _ k) r = after k r

private
  same-row : (k : Step Γ Δ) → ∀ r → _≡_ {A = Σ Schema Row} (Δ , after k r) (Γ , r)
  same-row idˢ           r = refl
  same-row (keep _ k)    r = same-row k r
  same-row (weigh _ _ k) r = same-row k r

after-same : (k : Step Γ Γ) → ∀ r → after k r ≡ r
after-same k r =
  ,-injectiveʳ-≡ (Decidable⇒UIP.≡-irrelevant _≟ˢ_) (same-row k r) refl

via-normal : (k : Step Γ Δ) (a : Analysis Δ) (ctx : EvalCtx Γ)
           → ⟦ via k a ⟧ ctx
             ≡ (if passes k (ctxVar ctx) (ctxRow ctx)
                then ⟦ a ⟧ (mkCtx (after k (ctxRow ctx)) (ctxPath ctx)
                                  (ctxWeight ctx * factor k (ctxVar ctx) (ctxRow ctx))
                                  (ctxVar ctx))
                else [])
via-normal idˢ a ctx =
  cong (λ w → ⟦ a ⟧ (record ctx { ctxWeight = w })) (sym (ℚP.*-identityʳ _))
via-normal (keep c k) a ctx with evalIn ctx c
... | true  = via-normal k a ctx
... | false = refl
via-normal (weigh _ w k) a ctx =
  trans (via-normal k a _)
    (cong (λ z → if passes k (ctxVar ctx) (ctxRow ctx)
                 then ⟦ a ⟧ (mkCtx (after k (ctxRow ctx)) (ctxPath ctx) z (ctxVar ctx))
                 else [])
          (ℚP.*-assoc (ctxWeight ctx) (evalIn ctx w) _))

passes-⨾ : (k l : Step Γ Γ) → ∀ u r → passes (k ⨾ l) u r ≡ passes k u r ∧ passes l u r
factor-⨾ : (k l : Step Γ Γ) → ∀ u r → factor (k ⨾ l) u r ≡ factor k u r * factor l u r

private
  -- The same for any schemas, with `l` reading the row after `k`.
  passes-after : (k : Step Γ Δ) (l : Step Δ Θ) → ∀ u r
               → passes (k ⨾ l) u r ≡ passes k u r ∧ passes l u (after k r)
  passes-after idˢ           l u r = refl
  passes-after (keep c k)    l u r =
    trans (cong (evalExpr u r c ∧_) (passes-after k l u r))
          (sym (∧-assoc (evalExpr u r c) (passes k u r) _))
  passes-after (weigh _ _ k) l u r = passes-after k l u r

  factor-after : (k : Step Γ Δ) (l : Step Δ Θ) → ∀ u r
               → factor (k ⨾ l) u r ≡ factor k u r * factor l u (after k r)
  factor-after idˢ           l u r = sym (ℚP.*-identityˡ _)
  factor-after (keep _ k)    l u r = factor-after k l u r
  factor-after (weigh _ w k) l u r =
    trans (cong (evalExpr u r w *_) (factor-after k l u r))
          (sym (ℚP.*-assoc (evalExpr u r w) (factor k u r) _))

passes-⨾ k l u r =
  trans (passes-after k l u r)
        (cong (λ r′ → passes k u r ∧ passes l u r′) (after-same k r))

factor-⨾ k l u r =
  trans (factor-after k l u r)
        (cong (λ r′ → factor k u r * factor l u r′) (after-same k r))

------------------------------------------------------------------------
-- Law 3: independent steps commute
------------------------------------------------------------------------

-- A cut does not change what later steps read, so any two steps `Γ → Γ` are
-- independent. The fills are equal, in the same order.
via-comm : (k l : Step Γ Γ) (a : Analysis Γ) → via (k ⨾ l) a ≋ via (l ⨾ k) a
via-comm k l a = exact λ ctx →
  let u = ctxVar ctx
      r = ctxRow ctx
      fills = λ (p : Bool) (r′ : Row _) (f : ℚ) →
        if p then ⟦ a ⟧ (mkCtx r′ (ctxPath ctx) (ctxWeight ctx * f) u) else []
      open ≡-Reasoning
  in begin
    ⟦ via (k ⨾ l) a ⟧ ctx
      ≡⟨ via-normal (k ⨾ l) a ctx ⟩
    fills (passes (k ⨾ l) u r) (after (k ⨾ l) r) (factor (k ⨾ l) u r)
      ≡⟨ cong₂ (λ p f → fills p (after (k ⨾ l) r) f)
               (trans (passes-⨾ k l u r)
                 (trans (∧-comm (passes k u r) _) (sym (passes-⨾ l k u r))))
               (trans (factor-⨾ k l u r)
                 (trans (ℚP.*-comm (factor k u r) _) (sym (factor-⨾ l k u r)))) ⟩
    fills (passes (l ⨾ k) u r) (after (k ⨾ l) r) (factor (l ⨾ k) u r)
      ≡⟨ cong (λ r′ → fills (passes (l ⨾ k) u r) r′ (factor (l ⨾ k) u r))
              (trans (after-same (k ⨾ l) r) (sym (after-same (l ⨾ k) r))) ⟩
    fills (passes (l ⨾ k) u r) (after (l ⨾ k) r) (factor (l ⨾ k) u r)
      ≡⟨ sym (via-normal (l ⨾ k) a ctx) ⟩
    ⟦ via (l ⨾ k) a ⟧ ctx ∎

------------------------------------------------------------------------
-- Law 4: cuts in sequence, and weights
------------------------------------------------------------------------

where-where : (p q : Expr Γ bool) (a : Analysis Γ)
            → via (whereˢ p ⨾ whereˢ q) a ≋ via (whereˢ (andB p q)) a
where-where p q a = guard-guard

-- Two weights are their product, in any slot `t`: fills do not see slots. A
-- slot is a grade (`docs/Categories.md` §5), and the merged step has one slot
-- where there were two, so checks on slots see a different analysis.
weigh-weigh : ∀ s s′ t (v w : Expr Γ num) (a : Analysis Γ)
            → via (weighˢ s v ⨾ weighˢ s′ w) a ≋ via (weighˢ t (mul v w)) a
weigh-weigh s s′ t v w a = exact λ ctx →
  cong (λ z → ⟦ a ⟧ (record ctx { ctxWeight = z }))
       (ℚP.*-assoc (ctxWeight ctx) (evalIn ctx v) (evalIn ctx w))

------------------------------------------------------------------------
-- Laws 3 and 4 for cutflows
------------------------------------------------------------------------

-- What a step does to the context in which the rows after it are recorded.
stepCtx : Step Γ Δ → CutCtx Γ → CutCtx Δ
stepCtx k (mkCutCtx r p w u b) =
  mkCutCtx (after k r) p (w * factor k u r) u (b ∧ passes k u r)

via-normalᶠ : (k : Step Γ Δ) (a : Analysis Δ) (ctx : CutCtx Γ)
            → cutflow (via k a) ctx ≡ cutflow a (stepCtx k ctx)
via-normalᶠ idˢ a (mkCutCtx r p w u b) =
  cong₂ (λ w′ b′ → cutflow a (mkCutCtx r p w′ u b′))
        (sym (ℚP.*-identityʳ w)) (sym (∧-identityʳ b))
via-normalᶠ (keep c k) a (mkCutCtx r p w u b) =
  trans (via-normalᶠ k a (mkCutCtx r p w u (b ∧ evalExpr u r c)))
        (cong (λ b′ → cutflow a (mkCutCtx (after k r) p (w * factor k u r) u b′))
              (∧-assoc b (evalExpr u r c) (passes k u r)))
via-normalᶠ (weigh _ v k) a (mkCutCtx r p w u b) =
  trans (via-normalᶠ k a (mkCutCtx r p (w * evalExpr u r v) u b))
        (cong (λ w′ → cutflow a (mkCutCtx (after k r) p w′ u (b ∧ passes k u r)))
              (ℚP.*-assoc w (evalExpr u r v) (factor k u r)))

private
  stepCtx-comm : (k l : Step Γ Γ) → ∀ ctx → stepCtx (k ⨾ l) ctx ≡ stepCtx (l ⨾ k) ctx
  stepCtx-comm k l (mkCutCtx r p w u b) =
    trans (cong (λ r′ → mkCutCtx r′ p (w * factor (k ⨾ l) u r) u (b ∧ passes (k ⨾ l) u r))
                (trans (after-same (k ⨾ l) r) (sym (after-same (l ⨾ k) r))))
          (cong₂ (λ f q → mkCutCtx (after (l ⨾ k) r) p (w * f) u (b ∧ q))
                 (trans (factor-⨾ k l u r)
                   (trans (ℚP.*-comm (factor k u r) _) (sym (factor-⨾ l k u r))))
                 (trans (passes-⨾ k l u r)
                   (trans (∧-comm (passes k u r) _) (sym (passes-⨾ l k u r)))))

via-commᶠ : (k l : Step Γ Γ) (a : Analysis Γ) → via (k ⨾ l) a ≋ᶠ via (l ⨾ k) a
via-commᶠ k l a = mk≋ᶠ λ ctx →
  trans (via-normalᶠ (k ⨾ l) a ctx)
    (trans (cong (cutflow a) (stepCtx-comm k l ctx)) (sym (via-normalᶠ (l ⨾ k) a ctx)))

where-whereᶠ : (p q : Expr Γ bool) (a : Analysis Γ)
             → via (whereˢ p ⨾ whereˢ q) a ≋ᶠ via (whereˢ (andB p q)) a
where-whereᶠ p q a = mk≋ᶠ λ ctx →
  cong (λ b → cutflow a (record ctx { cReached = b }))
       (∧-assoc (cReached ctx) (evalExpr (cVar ctx) (cRow ctx) p) _)

weigh-weighᶠ : ∀ s s′ t (v w : Expr Γ num) (a : Analysis Γ)
             → via (weighˢ s v ⨾ weighˢ s′ w) a ≋ᶠ via (weighˢ t (mul v w)) a
weigh-weighᶠ s s′ t v w a = mk≋ᶠ λ ctx →
  cong (λ z → cutflow a (record ctx { cWeight = z }))
       (ℚP.*-assoc (cWeight ctx) (evalExpr (cVar ctx) (cRow ctx) v) _)

------------------------------------------------------------------------
-- Law 2: `via k` preserves the structure of analyses, for fills
------------------------------------------------------------------------

via-cong : (k : Step Γ Δ) {a b : Analysis Δ} → a ≋ b → via k a ≋ via k b
via-cong idˢ           p = p
via-cong (keep c k)    p = guard-cong c (via-cong k p)
via-cong (weigh s w k) p = withSF-cong s w (via-cong k p)

via-empty : (k : Step Γ Δ) → via k empty ≋ empty
via-empty idˢ           = ≋-refl
via-empty (keep c k)    = ≋-trans (guard-cong c (via-empty k)) guard-empty
via-empty (weigh s w k) = ≋-trans (withSF-cong s w (via-empty k)) (exact λ _ → refl)

via-∥ : (k : Step Γ Δ) {a b : Analysis Δ} → via k (a ∥ b) ≋ (via k a ∥ via k b)
via-∥ idˢ           = ≋-refl
via-∥ (keep c k)    = ≋-trans (guard-cong c (via-∥ k)) guard-∥
via-∥ (weigh s w k) = ≋-trans (withSF-cong s w (via-∥ k)) (withSF-∥ s w)

------------------------------------------------------------------------
-- Law 2 for cutflows: the same rows in the same order
------------------------------------------------------------------------

via-congᶠ : (k : Step Γ Δ) {a b : Analysis Δ} → a ≋ᶠ b → via k a ≋ᶠ via k b
via-congᶠ idˢ           p = p
via-congᶠ (keep c k)    p = guard-congᶠ c (via-congᶠ k p)
via-congᶠ (weigh s w k) p = withSF-congᶠ s w (via-congᶠ k p)

via-emptyᶠ : (k : Step Γ Δ) → via k empty ≋ᶠ empty
via-emptyᶠ idˢ           = ≋ᶠ-refl
via-emptyᶠ (keep c k)    = mk≋ᶠ λ ctx → rows-at (via-emptyᶠ k) _
via-emptyᶠ (weigh s w k) = mk≋ᶠ λ ctx → rows-at (via-emptyᶠ k) _

via-∥ᶠ : (k : Step Γ Δ) {a b : Analysis Δ} → via k (a ∥ b) ≋ᶠ (via k a ∥ via k b)
via-∥ᶠ idˢ           = ≋ᶠ-refl
via-∥ᶠ (keep c k)    = mk≋ᶠ λ ctx → rows-at (via-∥ᶠ k) _
via-∥ᶠ (weigh s w k) = mk≋ᶠ λ ctx → rows-at (via-∥ᶠ k) _

-- A step adds no cut sites, so kernels keep the rows of `a`.
cutSites-via : (k : Step Γ Δ) (a : Analysis Δ) → ∀ p → cutSites p (via k a) ≡ cutSites p a
cutSites-via idˢ           a p = refl
cutSites-via (keep c k)    a p = cutSites-via k a p
cutSites-via (weigh s w k) a p = cutSites-via k a p

------------------------------------------------------------------------
-- Law 5: one loop, not two
------------------------------------------------------------------------

via-fuse : (k : Step Γ Δ) {a b : Analysis Δ} → (via k a ∥ via k b) ≋ via k (a ∥ b)
via-fuse k = ≋-sym (via-∥ k)

via-fuseᶠ : (k : Step Γ Δ) {a b : Analysis Δ} → (via k a ∥ via k b) ≋ᶠ via k (a ∥ b)
via-fuseᶠ k = ≋ᶠ-sym (via-∥ᶠ k)

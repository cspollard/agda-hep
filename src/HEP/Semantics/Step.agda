{-# OPTIONS --without-K --safe #-}

-- What a step means, and the laws of `docs/Categories.md` §4 that need the
-- meaning. Those of syntax (law 1) are in `HEP.DSL.Step`.
--
--   * `stepM k` is an arrow of `HEP.Category.Bag`: a row goes to a bag of
--     weighted rows, one bag for each universe. `step-⨾`: composition of steps
--     is composition of arrows.
--   * `via-meaning`: the fills of `via k a` are the fills of `a` over that bag,
--     in the same order.
--   * Law 2: `via-cong`, `via-empty`, `via-∥` for fills; `via-congᶠ`,
--     `via-emptyᶠ`, `via-∥ᶠ` for cutflows, rows in order; `cutSites-via`.
--     Where a cut's printed name matters (`via-congᶠ`, `cutSites-via`), the
--     arrows of the step must keep names (`keepsAll`); `via-cong-rows` and
--     `length-cutSites-via` hold of any step.
--   * Law 3: `via-comm`, two steps `Γ → Γ` with no arrow commute, for fills;
--     `via-commᶠ` for cutflows. An arrow commutes with a cut or a weight that
--     reads the same before and after it (`arr-where`, `arr-weigh`). Scaling a
--     column and cutting on it do not commute (`test/TransportTests.agda`).
--   * Law 4: `where-where`, `weigh-weigh` for fills; `where-whereᶠ`,
--     `weigh-weighᶠ` for cutflows.
--   * Law 5: `via-fuse`, `via-fuseᶠ`.
--
-- The cutflow laws are about the rows of the analysis after the step: a plain
-- step records none. They do not hold of counted steps. Those record once under
-- `∥` and twice when distributed (`test/StepTests.agda`), and their rows depend
-- on the order of the steps.
module HEP.Semantics.Step where

open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_; T)
open import Data.Bool.Properties using (∧-assoc; ∧-comm; ∧-identityʳ; T-∧)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; map; concatMap; length)
import Data.List.Properties as LP
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.List.Base using () renaming (_++_ to _++ˡ_)
open import Data.Unit.Base using (⊤; tt)
open import Data.Product.Properties using (,-injectiveʳ-≡)
open import Data.Rational.Base using (ℚ; 1ℚ; _*_)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
open import Axiom.UniquenessOfIdentityProofs using (module Decidable⇒UIP)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)
open import Function.Bundles using (Equivalence)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Step
open import HEP.DSL.Rename
open import HEP.DSL.Arrow
open import HEP.DSL.Variations using (Universe)
open import HEP.Backend.Eval
open import HEP.Backend.Cutflow
open import HEP.Category.Bag
open import HEP.Semantics
open import HEP.Semantics.Cutflow
open import HEP.Semantics.Laws
open import HEP.Semantics.Arrow
open import HEP.Semantics.Core using (rows)
open import HEP.Semantics.Rename using (rename-≋; rename-≋ᶠ; rename-rows)
open import HEP.Semantics.Transport

private variable
  Γ Δ Θ : Schema

stepM : Step Γ Δ → Universe → Row Γ → M (Row Δ)
stepM idˢ           u r = ret r
stepM (keep c k)    u r = if evalExpr u r c then stepM k u r else []
stepM (weigh _ w k) u r = scale (evalExpr u r w) (stepM k u r)
stepM (arr f k)     u r = stepM k u (⟦ f ⟧⇒ u r)

step-⨾ : (k : Step Γ Δ) (l : Step Δ Θ) → ∀ u r
       → stepM (k ⨾ l) u r ≡ (stepM k u r >>= stepM l u)
step-⨾ idˢ l u r = sym (>>=-identityˡ r (stepM l u))
step-⨾ (keep c k) l u r with evalExpr u r c
... | true  = step-⨾ k l u r
... | false = refl
step-⨾ (weigh _ w k) l u r =
  trans (cong (scale (evalExpr u r w)) (step-⨾ k l u r))
        (sym (scale->>= (evalExpr u r w) (stepM k u r) (stepM l u)))
step-⨾ (arr f k) l u r = step-⨾ k l u (⟦ f ⟧⇒ u r)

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
via-meaning (arr f k) a ctx =
  trans (transport-fills f (via k a) (ctxRow ctx) (ctxPath ctx) (ctxWeight ctx) (ctxVar ctx))
        (via-meaning k a _)

------------------------------------------------------------------------
-- A step passes or fails an event, and gives it a factor
------------------------------------------------------------------------

passes : Step Γ Δ → Universe → Row Γ → Bool
passes idˢ           u r = true
passes (keep c k)    u r = evalExpr u r c ∧ passes k u r
passes (weigh _ _ k) u r = passes k u r
passes (arr f k)     u r = passes k u (⟦ f ⟧⇒ u r)

factor : Step Γ Δ → Universe → Row Γ → ℚ
factor idˢ           u r = 1ℚ
factor (keep _ k)    u r = factor k u r
factor (weigh _ w k) u r = evalExpr u r w * factor k u r
factor (arr f k)     u r = factor k u (⟦ f ⟧⇒ u r)

-- The row that what comes after reads.
after : Step Γ Δ → Universe → Row Γ → Row Δ
after idˢ           u r = r
after (keep _ k)    u r = after k u r
after (weigh _ _ k) u r = after k u r
after (arr f k)     u r = after k u (⟦ f ⟧⇒ u r)

-- A step with no arrow in it. It computes, so for a concrete step the proof is
-- found by itself.
ArrowFree : Step Γ Δ → Set
ArrowFree idˢ           = ⊤
ArrowFree (keep _ k)    = ArrowFree k
ArrowFree (weigh _ _ k) = ArrowFree k
ArrowFree (arr _ _)     = ⊥

ArrowFree-⨾ : (k : Step Γ Δ) (l : Step Δ Θ) → ArrowFree k → ArrowFree l → ArrowFree (k ⨾ l)
ArrowFree-⨾ idˢ           l p q = q
ArrowFree-⨾ (keep _ k)    l p q = ArrowFree-⨾ k l p q
ArrowFree-⨾ (weigh _ _ k) l p q = ArrowFree-⨾ k l p q

private
  same-row : (k : Step Γ Δ) → ArrowFree k → ∀ u r
           → _≡_ {A = Σ Schema Row} (Δ , after k u r) (Γ , r)
  same-row idˢ           p u r = refl
  same-row (keep _ k)    p u r = same-row k p u r
  same-row (weigh _ _ k) p u r = same-row k p u r

-- A step with no arrow leaves the schema alone, and reads the same row.
after-same : (k : Step Γ Γ) → ArrowFree k → ∀ u r → after k u r ≡ r
after-same k p u r =
  ,-injectiveʳ-≡ (Decidable⇒UIP.≡-irrelevant _≟ˢ_) (same-row k p u r) refl

via-normal : (k : Step Γ Δ) (a : Analysis Δ) (ctx : EvalCtx Γ)
           → ⟦ via k a ⟧ ctx
             ≡ (if passes k (ctxVar ctx) (ctxRow ctx)
                then ⟦ a ⟧ (mkCtx (after k (ctxVar ctx) (ctxRow ctx)) (ctxPath ctx)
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
                 then ⟦ a ⟧ (mkCtx (after k (ctxVar ctx) (ctxRow ctx)) (ctxPath ctx) z
                                   (ctxVar ctx))
                 else [])
          (ℚP.*-assoc (ctxWeight ctx) (evalIn ctx w) _))
via-normal (arr f k) a ctx =
  trans (transport-fills f (via k a) (ctxRow ctx) (ctxPath ctx) (ctxWeight ctx) (ctxVar ctx))
        (via-normal k a _)

-- `l` reads the row after `k`.
passes-after : (k : Step Γ Δ) (l : Step Δ Θ) → ∀ u r
             → passes (k ⨾ l) u r ≡ passes k u r ∧ passes l u (after k u r)
passes-after idˢ           l u r = refl
passes-after (keep c k)    l u r =
  trans (cong (evalExpr u r c ∧_) (passes-after k l u r))
        (sym (∧-assoc (evalExpr u r c) (passes k u r) _))
passes-after (weigh _ _ k) l u r = passes-after k l u r
passes-after (arr f k)     l u r = passes-after k l u (⟦ f ⟧⇒ u r)

factor-after : (k : Step Γ Δ) (l : Step Δ Θ) → ∀ u r
             → factor (k ⨾ l) u r ≡ factor k u r * factor l u (after k u r)
factor-after idˢ           l u r = sym (ℚP.*-identityˡ _)
factor-after (keep _ k)    l u r = factor-after k l u r
factor-after (weigh _ w k) l u r =
  trans (cong (evalExpr u r w *_) (factor-after k l u r))
        (sym (ℚP.*-assoc (evalExpr u r w) (factor k u r) _))
factor-after (arr f k)     l u r = factor-after k l u (⟦ f ⟧⇒ u r)

passes-⨾ : (k l : Step Γ Γ) → ArrowFree k → ∀ u r
         → passes (k ⨾ l) u r ≡ passes k u r ∧ passes l u r
passes-⨾ k l p u r =
  trans (passes-after k l u r)
        (cong (λ r′ → passes k u r ∧ passes l u r′) (after-same k p u r))

factor-⨾ : (k l : Step Γ Γ) → ArrowFree k → ∀ u r
         → factor (k ⨾ l) u r ≡ factor k u r * factor l u r
factor-⨾ k l p u r =
  trans (factor-after k l u r)
        (cong (λ r′ → factor k u r * factor l u r′) (after-same k p u r))

------------------------------------------------------------------------
-- Law 3: independent steps commute
------------------------------------------------------------------------

-- A cut and a weight do not change what later steps read, so two steps `Γ → Γ`
-- with no arrow are independent. The fills are equal, in the same order.
via-comm : (k l : Step Γ Γ) {_ : ArrowFree k} {_ : ArrowFree l} (a : Analysis Γ)
         → via (k ⨾ l) a ≋ via (l ⨾ k) a
via-comm k l {p} {q} a = exact λ ctx →
  let u = ctxVar ctx
      r = ctxRow ctx
      same = λ (m : Step _ _) (z : ArrowFree m) → after-same m z u r
      fills = λ (b : Bool) (r′ : Row _) (f : ℚ) →
        if b then ⟦ a ⟧ (mkCtx r′ (ctxPath ctx) (ctxWeight ctx * f) u) else []
      open ≡-Reasoning
  in begin
    ⟦ via (k ⨾ l) a ⟧ ctx
      ≡⟨ via-normal (k ⨾ l) a ctx ⟩
    fills (passes (k ⨾ l) u r) (after (k ⨾ l) u r) (factor (k ⨾ l) u r)
      ≡⟨ cong₂ (λ b f → fills b (after (k ⨾ l) u r) f)
               (trans (passes-⨾ k l p u r)
                 (trans (∧-comm (passes k u r) _) (sym (passes-⨾ l k q u r))))
               (trans (factor-⨾ k l p u r)
                 (trans (ℚP.*-comm (factor k u r) _) (sym (factor-⨾ l k q u r)))) ⟩
    fills (passes (l ⨾ k) u r) (after (k ⨾ l) u r) (factor (l ⨾ k) u r)
      ≡⟨ cong (λ r′ → fills (passes (l ⨾ k) u r) r′ (factor (l ⨾ k) u r))
              (trans (same (k ⨾ l) (ArrowFree-⨾ k l p q))
                     (sym (same (l ⨾ k) (ArrowFree-⨾ l k q p)))) ⟩
    fills (passes (l ⨾ k) u r) (after (l ⨾ k) u r) (factor (l ⨾ k) u r)
      ≡⟨ sym (via-normal (l ⨾ k) a ctx) ⟩
    ⟦ via (l ⨾ k) a ⟧ ctx ∎

-- An arrow and a cut commute if the cut reads the same on both sides of it.
arr-where : (f : Γ ⇒ Δ) (c : Expr Δ bool) (c′ : Expr Γ bool)
          → (∀ u r → evalExpr u r c′ ≡ evalExpr u (⟦ f ⟧⇒ u r) c)
          → (a : Analysis Δ) → via (arrˢ f ⨾ whereˢ c) a ≋ via (whereˢ c′ ⨾ arrˢ f) a
arr-where f c c′ same a = exact λ ctx →
  trans (transport-fills f (guard c a) (ctxRow ctx) (ctxPath ctx) (ctxWeight ctx) (ctxVar ctx))
    (cong₂ (λ b l → if b then l else [])
           (sym (same (ctxVar ctx) (ctxRow ctx)))
           (sym (transport-fills f a (ctxRow ctx) (ctxPath ctx) (ctxWeight ctx) (ctxVar ctx))))

-- The same for a weight.
arr-weigh : ∀ s (f : Γ ⇒ Δ) (w : Expr Δ num) (w′ : Expr Γ num)
          → (∀ u r → evalExpr u r w′ ≡ evalExpr u (⟦ f ⟧⇒ u r) w)
          → (a : Analysis Δ) → via (arrˢ f ⨾ weighˢ s w) a ≋ via (weighˢ s w′ ⨾ arrˢ f) a
arr-weigh s f w w′ same a = exact λ ctx →
  trans (transport-fills f (withSF s w a) (ctxRow ctx) (ctxPath ctx) (ctxWeight ctx) (ctxVar ctx))
    (trans (cong (λ x → ⟦ a ⟧ (mkCtx (⟦ f ⟧⇒ (ctxVar ctx) (ctxRow ctx)) (ctxPath ctx)
                                     (ctxWeight ctx * x) (ctxVar ctx)))
                 (sym (same (ctxVar ctx) (ctxRow ctx))))
           (sym (transport-fills f a (ctxRow ctx) (ctxPath ctx)
                   (ctxWeight ctx * evalIn ctx w′) (ctxVar ctx))))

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
  mkCutCtx (after k u r) p (w * factor k u r) u (b ∧ passes k u r)

-- Whether every arrow of the step keeps the names of what it passes on, so that
-- cuts print as they did. It computes, as `ArrowFree` does.
keepsAll : Step Γ Δ → Bool
keepsAll idˢ           = true
keepsAll (keep _ k)    = keepsAll k
keepsAll (weigh _ _ k) = keepsAll k
keepsAll (arr f k)     = keepsNames (columnsOf f) ∧ keepsAll k

private
  keeps-arr : (f : Γ ⇒ Δ) (k : Step Δ Θ) → T (keepsNames (columnsOf f) ∧ keepsAll k)
            → KeepsNames (columnsOf f)
  keeps-arr f k t =
    keeps (columnsOf f) (proj₁ (Equivalence.to (T-∧ {keepsNames (columnsOf f)}) t))

  keeps-rest : (f : Γ ⇒ Δ) (k : Step Δ Θ) → T (keepsNames (columnsOf f) ∧ keepsAll k)
             → T (keepsAll k)
  keeps-rest f k t = proj₂ (Equivalence.to (T-∧ {keepsNames (columnsOf f)}) t)

  free-keeps : (k : Step Γ Δ) → ArrowFree k → T (keepsAll k)
  free-keeps idˢ           _ = tt
  free-keeps (keep _ k)    p = free-keeps k p
  free-keeps (weigh _ _ k) p = free-keeps k p

via-normalᶠ : (k : Step Γ Δ) {_ : T (keepsAll k)} (a : Analysis Δ) (ctx : CutCtx Γ)
            → cutflow (via k a) ctx ≡ cutflow a (stepCtx k ctx)
via-normalᶠ idˢ a (mkCutCtx r p w u b) =
  cong₂ (λ w′ b′ → cutflow a (mkCutCtx r p w′ u b′))
        (sym (ℚP.*-identityʳ w)) (sym (∧-identityʳ b))
via-normalᶠ (keep c k) {names} a (mkCutCtx r p w u b) =
  trans (via-normalᶠ k {names} a (mkCutCtx r p w u (b ∧ evalExpr u r c)))
        (cong (λ b′ → cutflow a (mkCutCtx (after k u r) p (w * factor k u r) u b′))
              (∧-assoc b (evalExpr u r c) (passes k u r)))
via-normalᶠ (weigh _ v k) {names} a (mkCutCtx r p w u b) =
  trans (via-normalᶠ k {names} a (mkCutCtx r p (w * evalExpr u r v) u b))
        (cong (λ w′ → cutflow a (mkCutCtx (after k u r) p w′ u (b ∧ passes k u r)))
              (ℚP.*-assoc w (evalExpr u r v) (factor k u r)))
via-normalᶠ (arr f k) {names} a (mkCutCtx r p w u b) =
  trans (transport-cutflow f (keeps-arr f k names) (via k a) r p w u b)
        (via-normalᶠ k {keeps-rest f k names} a (mkCutCtx (⟦ f ⟧⇒ u r) p w u b))

-- The counts, under any step.
via-normal-rows : (k : Step Γ Δ) (a : Analysis Δ) (ctx : CutCtx Γ)
                → rows (cutflow (via k a) ctx) ≡ rows (cutflow a (stepCtx k ctx))
via-normal-rows idˢ a ctx = cong rows (via-normalᶠ idˢ a ctx)
via-normal-rows (keep c k) a (mkCutCtx r p w u b) =
  trans (via-normal-rows k a (mkCutCtx r p w u (b ∧ evalExpr u r c)))
        (cong (λ b′ → rows (cutflow a (mkCutCtx (after k u r) p (w * factor k u r) u b′)))
              (∧-assoc b (evalExpr u r c) (passes k u r)))
via-normal-rows (weigh _ v k) a (mkCutCtx r p w u b) =
  trans (via-normal-rows k a (mkCutCtx r p (w * evalExpr u r v) u b))
        (cong (λ w′ → rows (cutflow a (mkCutCtx (after k u r) p w′ u (b ∧ passes k u r))))
              (ℚP.*-assoc w (evalExpr u r v) (factor k u r)))
via-normal-rows (arr f k) a (mkCutCtx r p w u b) =
  trans (transport-rows f (via k a) r p w u b)
        (via-normal-rows k a (mkCutCtx (⟦ f ⟧⇒ u r) p w u b))

private
  stepCtx-comm : (k l : Step Γ Γ) → ArrowFree k → ArrowFree l
               → ∀ ctx → stepCtx (k ⨾ l) ctx ≡ stepCtx (l ⨾ k) ctx
  stepCtx-comm k l p q (mkCutCtx r path w u b) =
    trans (cong (λ r′ → mkCutCtx r′ path (w * factor (k ⨾ l) u r) u (b ∧ passes (k ⨾ l) u r))
                (trans (after-same (k ⨾ l) (ArrowFree-⨾ k l p q) u r)
                       (sym (after-same (l ⨾ k) (ArrowFree-⨾ l k q p) u r))))
          (cong₂ (λ f c → mkCutCtx (after (l ⨾ k) u r) path (w * f) u (b ∧ c))
                 (trans (factor-⨾ k l p u r)
                   (trans (ℚP.*-comm (factor k u r) _) (sym (factor-⨾ l k q u r))))
                 (trans (passes-⨾ k l p u r)
                   (trans (∧-comm (passes k u r) _) (sym (passes-⨾ l k q u r)))))

via-commᶠ : (k l : Step Γ Γ) {_ : ArrowFree k} {_ : ArrowFree l} (a : Analysis Γ)
          → via (k ⨾ l) a ≋ᶠ via (l ⨾ k) a
via-commᶠ k l {p} {q} a = mk≋ᶠ λ ctx →
  trans (via-normalᶠ (k ⨾ l) {free-keeps (k ⨾ l) (ArrowFree-⨾ k l p q)} a ctx)
    (trans (cong (cutflow a) (stepCtx-comm k l p q ctx))
           (sym (via-normalᶠ (l ⨾ k) {free-keeps (l ⨾ k) (ArrowFree-⨾ l k q p)} a ctx)))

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
via-cong (arr f k)     p = bind-cong (valuesOf f) (rename-≋ (columnsOf f) (via-cong k p))

via-empty : (k : Step Γ Δ) → via k empty ≋ empty
via-empty idˢ           = ≋-refl
via-empty (keep c k)    = ≋-trans (guard-cong c (via-empty k)) guard-empty
via-empty (weigh s w k) = ≋-trans (withSF-cong s w (via-empty k)) (exact λ _ → refl)
via-empty (arr f k)     =
  ≋-trans (bind-cong (valuesOf f) (rename-≋ (columnsOf f) (via-empty k)))
          (bind-empty (valuesOf f))

via-∥ : (k : Step Γ Δ) {a b : Analysis Δ} → via k (a ∥ b) ≋ (via k a ∥ via k b)
via-∥ idˢ           = ≋-refl
via-∥ (keep c k)    = ≋-trans (guard-cong c (via-∥ k)) guard-∥
via-∥ (weigh s w k) = ≋-trans (withSF-cong s w (via-∥ k)) (withSF-∥ s w)
via-∥ (arr f k)     =
  ≋-trans (bind-cong (valuesOf f) (rename-≋ (columnsOf f) (via-∥ k)))
          (bind-∥ (valuesOf f))

------------------------------------------------------------------------
-- Law 2 for cutflows: the same rows in the same order
------------------------------------------------------------------------

via-congᶠ : (k : Step Γ Δ) {_ : T (keepsAll k)} {a b : Analysis Δ}
          → a ≋ᶠ b → via k a ≋ᶠ via k b
via-congᶠ idˢ                   p = p
via-congᶠ (keep c k)    {names} p = guard-congᶠ c (via-congᶠ k {names} p)
via-congᶠ (weigh s w k) {names} p = withSF-congᶠ s w (via-congᶠ k {names} p)
via-congᶠ (arr f k)     {names} p =
  bind-congᶠ (valuesOf f)
    (rename-≋ᶠ (columnsOf f) (keeps-arr f k names) (via-congᶠ k {keeps-rest f k names} p))

-- The counts of equivalent analyses stay equal after any step.
via-cong-rows : (k : Step Γ Δ) {a b : Analysis Δ}
              → (∀ ctx → rows (cutflow a ctx) ≡ rows (cutflow b ctx))
              → ∀ ctx → rows (cutflow (via k a) ctx) ≡ rows (cutflow (via k b) ctx)
via-cong-rows k {a} {b} p ctx =
  trans (via-normal-rows k a ctx)
    (trans (p (stepCtx k ctx)) (sym (via-normal-rows k b ctx)))

private
  -- A renaming, under what an arrow binds.
  beneath : (f : Γ ⇒ Δ) → Ren Θ Γ
          → Ren (vars (scalarFields Δ) ++ˡ Θ) (vars (scalarFields Δ) ++ˡ Γ)
  beneath {Δ = Δ} f ρ = underʳ (scalarFields Δ) ρ

  -- These two hold under any renaming, which is what takes them through `arr`.
  no-rows : (k : Step Γ Δ) (ρ : Ren Θ Γ) (ctx : CutCtx Θ)
          → cutflow (renameᵃ ρ (via k empty)) ctx ≡ []
  no-rows idˢ           ρ ctx = refl
  no-rows (keep c k)    ρ ctx = no-rows k ρ _
  no-rows (weigh s w k) ρ ctx = no-rows k ρ _
  no-rows (arr f k)     ρ ctx =
    trans (cong (λ x → cutflow x (below ctx))
                (sym (renameᵃ-∘ (beneath f ρ) (columnsOf f) (via k empty))))
          (no-rows k (beneath f ρ ∘ʳ columnsOf f) (below ctx))
    where
      below : CutCtx _ → CutCtx _
      below c = mkCutCtx (bindRow (evalExprs (cVar c) (cRow c) (renames ρ (valuesOf f)))
                                  (cRow c))
                         (cPath c) (cWeight c) (cVar c) (cReached c)

  split-rows : (k : Step Γ Δ) (ρ : Ren Θ Γ) (a b : Analysis Δ) (ctx : CutCtx Θ)
             → cutflow (renameᵃ ρ (via k (a ∥ b))) ctx
               ≡ cutflow (renameᵃ ρ (via k a ∥ via k b)) ctx
  split-rows idˢ           ρ a b ctx = refl
  split-rows (keep c k)    ρ a b ctx = split-rows k ρ a b _
  split-rows (weigh s w k) ρ a b ctx = split-rows k ρ a b _
  split-rows (arr f k)     ρ a b ctx =
    trans (through (via k (a ∥ b)))
      (trans (split-rows k σ a b below)
             (sym (cong₂ _++_ (through (via k a)) (through (via k b)))))
    where
      σ = beneath f ρ ∘ʳ columnsOf f

      below = mkCutCtx (bindRow (evalExprs (cVar ctx) (cRow ctx) (renames ρ (valuesOf f)))
                                (cRow ctx))
                       (cPath ctx) (cWeight ctx) (cVar ctx) (cReached ctx)

      through : ∀ x → cutflow (renameᵃ (beneath f ρ)
                                       (renameᵃ (columnsOf f) x)) below
                      ≡ cutflow (renameᵃ σ x) below
      through x =
        cong (λ y → cutflow y below)
             (sym (renameᵃ-∘ (beneath f ρ) (columnsOf f) x))

  -- At the identity renaming.
  as-is : (x : Analysis Γ) (ctx : CutCtx Γ) → cutflow x ctx ≡ cutflow (renameᵃ idʳ x) ctx
  as-is x ctx = cong (λ y → cutflow y ctx) (sym (renameᵃ-id x))

via-emptyᶠ : (k : Step Γ Δ) → via k empty ≋ᶠ empty
via-emptyᶠ k = mk≋ᶠ λ ctx → trans (as-is (via k empty) ctx) (no-rows k idʳ ctx)

via-∥ᶠ : (k : Step Γ Δ) {a b : Analysis Δ} → via k (a ∥ b) ≋ᶠ (via k a ∥ via k b)
via-∥ᶠ k {a} {b} = mk≋ᶠ λ ctx →
  trans (as-is (via k (a ∥ b)) ctx)
    (trans (split-rows k idʳ a b ctx) (sym (as-is (via k a ∥ via k b) ctx)))

-- A step adds no cut sites, so kernels keep the rows of `a`. Arrows may change
-- what a cut is printed as, but not how many there are.
length-cutSites-via : (k : Step Γ Δ) (a : Analysis Δ) → ∀ p
                    → length (cutSites p (via k a)) ≡ length (cutSites p a)
length-cutSites-via idˢ           a p = refl
length-cutSites-via (keep c k)    a p = length-cutSites-via k a p
length-cutSites-via (weigh s w k) a p = length-cutSites-via k a p
length-cutSites-via (arr f k)     a p =
  trans (length-cutSites-rename (columnsOf f) (via k a) p) (length-cutSites-via k a p)

cutSites-via : (k : Step Γ Δ) {_ : T (keepsAll k)} (a : Analysis Δ)
             → ∀ p → cutSites p (via k a) ≡ cutSites p a
cutSites-via idˢ                   a p = refl
cutSites-via (keep c k)    {names} a p = cutSites-via k {names} a p
cutSites-via (weigh s w k) {names} a p = cutSites-via k {names} a p
cutSites-via (arr f k)     {names} a p =
  trans (cutSites-rename (columnsOf f) (keeps-arr f k names) (via k a) p)
        (cutSites-via k {keeps-rest f k names} a p)

------------------------------------------------------------------------
-- Law 5: one loop, not two
------------------------------------------------------------------------

via-fuse : (k : Step Γ Δ) {a b : Analysis Δ} → (via k a ∥ via k b) ≋ via k (a ∥ b)
via-fuse k = ≋-sym (via-∥ k)

via-fuseᶠ : (k : Step Γ Δ) {a b : Analysis Δ} → (via k a ∥ via k b) ≋ᶠ via k (a ∥ b)
via-fuseᶠ k = ≋ᶠ-sym (via-∥ᶠ k)

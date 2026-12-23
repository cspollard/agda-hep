{-# OPTIONS --without-K --safe #-}

-- What a step means, and the laws of `docs/Categories.md` §4 that need the
-- meaning. Those of syntax (law 1) are in `HEP.DSL.Step`.
--
-- A step `k` is a chain of generators, and `𝕄 u` (`HEP.Semantics.Generators`)
-- sends it to a map of `𝕂`. Everything here comes from that map:
--
--   * for any step: `via-𝕄`, the fills of `via k a` are the fills of `a` over
--     the rows `𝕄` gives, in the same order, under their channel paths and
--     weights. It follows from naturality of `meaning`. So steps with the same map
--     give the same fills (`𝕄-≋`), and `via k` preserves equivalence, `∅` and
--     `∥` (law 2: `via-cong`, `via-empty`, `via-∥`; law 5: `via-fuse`).
--     `step-⨾`: composition of steps is composition of arrows of
--     `HEP.Category.Bag`;
--   * for a plain step (cuts, weights and arrows): the map is at most one row
--     (`𝕄-plain`), given by `passes`, `factor` and `after`, and the cutflow of
--     `via k a` is that of `a` in the context `stepCtx` (`via-normalᶠ`), which
--     gives laws 2 and 5 for cutflows. `cutSites-via`;
--   * laws 3 and 4 say that two plain steps are the `Same`. Each is proved once,
--     and gives the same map (`same-𝕄`), the same fills (`same-≋`) and the same
--     cutflows (`same-≋ᶠ`). Two steps `Γ → Γ` with no arrow commute
--     (`via-comm`). An arrow commutes with a cut or a weight that reads the same
--     before and after it (`arr-where`, `arr-weigh`). Scaling a column and
--     cutting on it do not commute (`test/TransportTests.agda`). Cuts fuse and
--     weights multiply (`where-where`, `weigh-weigh`).
--
-- Counted steps: `meaning-applyᶜ` says that what `applyᶜ k a` records is what `k`
-- records (`recordedᶜ`), then `a` transported along the step of `k`
-- (`stepOf k`), in that order. So composing counted steps composes what they
-- record (`recorded-⨾`), a count only records (`recorded-count`, and `stepOf`
-- ignores it), and a plain step records nothing (`recorded-plain`).
--
-- The cutflow laws are about the rows of the analysis after the step: a plain
-- step records none. They do not hold of counted steps. Those record once under
-- `∥` and twice when distributed (`test/StepTests.agda`), and their rows depend
-- on the order of the steps.
module HEP.Semantics.Step where

open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.Bool.Properties using (∧-assoc; ∧-comm; ∧-identityʳ; if-eta)
open import Data.Empty using (⊥; ⊥-elim-irr)
open import Data.List.Base using (List; []; _∷_; [_]; _++_; map; concatMap; foldl)
import Data.List.Properties as LP
open import Data.List.Relation.Binary.Permutation.Propositional
  using (_↭_; refl; ↭-reflexive; ↭-sym; ↭-trans)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties
  using (++⁺)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Product.Properties using (,-injectiveʳ-≡)
open import Data.Rational.Base using (ℚ; 1ℚ; _*_)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
open import Data.Unit.Base using (⊤; tt)
open import Axiom.UniquenessOfIdentityProofs using (module Decidable⇒UIP)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_; _◅◅_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)

open import Categories.Functor.Core using (Functor)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Generators
open import HEP.DSL.Step
open import HEP.DSL.Arrow using (_⇒_)
open import HEP.DSL.Variations using (Universe)
open import HEP.Backend.Eval
open import HEP.Backend.Cutflow
open import HEP.Category.Bag using (M; _>>=_; concatMap-++-↭)
open import HEP.Semantics
open import HEP.Semantics.Cutflow
open import HEP.Semantics.Arrow
open import HEP.Semantics.Weighted
open import HEP.Semantics.Generators
open import HEP.Semantics.Meaning
open import HEP.Semantics.Meaning.Eval hiding (at)
open import HEP.Semantics.Core using (rows)

private variable
  Γ Δ Θ : Schema

------------------------------------------------------------------------
-- Any step
------------------------------------------------------------------------

-- The rows a step gives, and their weights, without the channel paths.
private
  strip : {A : Set} → Weighted A → M A
  strip = map λ ((_ , w) , x) → w , x

  strip-extend : {A B : Set} (f : A → Weighted B) (m : Weighted A)
               → strip (extend f m) ≡ (strip m >>= λ x → strip (f x))
  strip-extend f []                  = refl
  strip-extend f (((p , v) , x) ∷ m) =
    trans (LP.map-++ _ (stamp (p , v) (f x)) (extend f m))
          (cong₂ _++_ (trans (sym (LP.map-∘ (f x))) (LP.map-∘ (f x))) (strip-extend f m))

stepM : Step Γ Δ → Universe → Row Γ → M (Row Δ)
stepM k u r = strip (Functor.₁ (𝕄 u) k r)

step-⨾ : (k : Step Γ Δ) (l : Step Δ Θ) → ∀ u r
       → stepM (k ⨾ l) u r ≡ (stepM k u r >>= stepM l u)
step-⨾ k l u r =
  trans (cong strip (trans (Functor.homomorphism (𝕄 u) {f = k} {g = l} r)
                           (∘-extend (Functor.₁ (𝕄 u) l) (Functor.₁ (𝕄 u) k) r)))
        (strip-extend (Functor.₁ (𝕄 u) l) (Functor.₁ (𝕄 u) k r))

-- The fills after a step. The paths of the rows are added to the channel path.
via-𝕄 : (k : Step Γ Δ) (a : Analysis Δ) (ctx : EvalCtx Γ)
      → ⟦ via k a ⟧ ctx
        ≡ concatMap (λ ((p , w) , r) →
            ⟦ a ⟧ (mkCtx r (foldl joinPath (ctxPath ctx) p) (ctxWeight ctx * w) (ctxVar ctx)))
            (Functor.₁ (𝕄 (ctxVar ctx)) k (ctxRow ctx))
via-𝕄 k a (mkCtx r q w u) =
  trans (embeds (via k a) u [ q ] w r)
    (trans (cong (concatMap (fills u))
             (trans (transport-exact u k a ([ q ] , w) r)
                    (add-concatMap (meaning u a) ([ q ] , w) m)))
      (trans (concatMap² (fills u) _ m)
             (LP.concatMap-cong (λ ((p , v) , x) → sym (embeds a u (q ∷ p) (w * v) x)) m)))
  where m = Functor.₁ (𝕄 u) k r

private
  concatMap-↭ : {A B : Set} {f g : A → List B} → (∀ x → f x ↭ g x)
              → ∀ xs → concatMap f xs ↭ concatMap g xs
  concatMap-↭ p []       = refl
  concatMap-↭ p (x ∷ xs) = ++⁺ (p x) (concatMap-↭ p xs)

-- Steps with the same map have the same fills.
𝕄-≋ : {k l : Step Γ Δ} → (∀ u r → Functor.₁ (𝕄 u) k r ≡ Functor.₁ (𝕄 u) l r)
    → (a : Analysis Δ) → via k a ≋ via l a
𝕄-≋ {k = k} {l} same a = exact λ ctx →
  trans (via-𝕄 k a ctx)
    (trans (cong (concatMap _) (same (ctxVar ctx) (ctxRow ctx)))
           (sym (via-𝕄 l a ctx)))

-- Law 2 for fills.
via-cong : (k : Step Γ Δ) {a b : Analysis Δ} → a ≋ b → via k a ≋ via k b
via-cong k {a} {b} p = mk≋ λ ctx →
  ↭-trans (↭-reflexive (via-𝕄 k a ctx))
    (↭-trans (concatMap-↭ (λ _ → at p _) (Functor.₁ (𝕄 (ctxVar ctx)) k (ctxRow ctx)))
             (↭-reflexive (sym (via-𝕄 k b ctx))))

via-empty : (k : Step Γ Δ) → via k empty ≋ empty
via-empty k = exact λ ctx →
  trans (via-𝕄 k empty ctx) (none (Functor.₁ (𝕄 (ctxVar ctx)) k (ctxRow ctx)))
  where
    none : {A : Set} (xs : List A) → concatMap (λ _ → [] {A = FillRecord}) xs ≡ []
    none []       = refl
    none (_ ∷ xs) = none xs

via-∥ : (k : Step Γ Δ) {a b : Analysis Δ} → via k (a ∥ b) ≋ (via k a ∥ via k b)
via-∥ k {a} {b} = mk≋ λ ctx →
  ↭-trans (↭-reflexive (via-𝕄 k (a ∥ b) ctx))
    (↭-trans (concatMap-++-↭ _ _ (Functor.₁ (𝕄 (ctxVar ctx)) k (ctxRow ctx)))
             (↭-reflexive (sym (cong₂ _++_ (via-𝕄 k a ctx) (via-𝕄 k b ctx)))))

-- Law 5: one loop, not two.
via-fuse : (k : Step Γ Δ) {a b : Analysis Δ} → (via k a ∥ via k b) ≋ via k (a ∥ b)
via-fuse k = ≋-sym (via-∥ k)

------------------------------------------------------------------------
-- A plain step passes or fails an event, and gives it a factor
------------------------------------------------------------------------

passes : (k : Step Γ Δ) .{_ : Plain k} → Universe → Row Γ → Bool
passes idˢ                  u r = true
passes (keepᵍ c ◅ k) {p}    u r = evalExpr u r c ∧ passes k {proj₂ p} u r
passes (weighᵍ _ _ ◅ k) {p} u r = passes k {proj₂ p} u r
passes (arrᵍ f ◅ k) {p}     u r = passes k {proj₂ p} u (⟦ f ⟧⇒ u r)
passes (withinᵍ _ ◅ _) {p}  u r = ⊥-elim-irr (proj₁ p)
passes (eachᵍ _ _ ◅ _) {p}  u r = ⊥-elim-irr (proj₁ p)
passes (bindᵍ _ ◅ _) {p}    u r = ⊥-elim-irr (proj₁ p)

factor : (k : Step Γ Δ) .{_ : Plain k} → Universe → Row Γ → ℚ
factor idˢ                  u r = 1ℚ
factor (keepᵍ _ ◅ k) {p}    u r = factor k {proj₂ p} u r
factor (weighᵍ _ w ◅ k) {p} u r = evalExpr u r w * factor k {proj₂ p} u r
factor (arrᵍ f ◅ k) {p}     u r = factor k {proj₂ p} u (⟦ f ⟧⇒ u r)
factor (withinᵍ _ ◅ _) {p}  u r = ⊥-elim-irr (proj₁ p)
factor (eachᵍ _ _ ◅ _) {p}  u r = ⊥-elim-irr (proj₁ p)
factor (bindᵍ _ ◅ _) {p}    u r = ⊥-elim-irr (proj₁ p)

-- The row that what comes after reads.
after : (k : Step Γ Δ) .{_ : Plain k} → Universe → Row Γ → Row Δ
after idˢ                  u r = r
after (keepᵍ _ ◅ k) {p}    u r = after k {proj₂ p} u r
after (weighᵍ _ _ ◅ k) {p} u r = after k {proj₂ p} u r
after (arrᵍ f ◅ k) {p}     u r = after k {proj₂ p} u (⟦ f ⟧⇒ u r)
after (withinᵍ _ ◅ _) {p}  u r = ⊥-elim-irr (proj₁ p)
after (eachᵍ _ _ ◅ _) {p}  u r = ⊥-elim-irr (proj₁ p)
after (bindᵍ _ ◅ _) {p}    u r = ⊥-elim-irr (proj₁ p)

-- What the map of a plain step is.
𝕄-plain : (k : Step Γ Δ) .{z : Plain k} → ∀ u r
        → Functor.₁ (𝕄 u) k r
          ≡ (if passes k {z} u r then [ ([] , factor k {z} u r) , after k {z} u r ] else [])
𝕄-plain idˢ u r = refl
𝕄-plain (keepᵍ c ◅ k) {p} u r =
  trans (𝕄-◅ u (keepᵍ c) k r) (either (evalExpr u r c))
  where
    either : ∀ b → extend (Functor.₁ (𝕄 u) k) (if b then [ 𝟏 , r ] else [])
                   ≡ (if b ∧ passes k {proj₂ p} u r
                      then [ ([] , factor k {proj₂ p} u r) , after k {proj₂ p} u r ]
                      else [])
    either true  = trans (extend-one (Functor.₁ (𝕄 u) k) r) (𝕄-plain k {proj₂ p} u r)
    either false = refl
𝕄-plain (weighᵍ s w ◅ k) {p} u r =
  trans (𝕄-◅ u (weighᵍ s w) k r)
    (trans (LP.++-identityʳ _)
      (trans (cong (stamp ([] , evalExpr u r w)) (𝕄-plain k {proj₂ p} u r))
             (either (passes k {proj₂ p} u r))))
  where
    either : ∀ b → stamp ([] , evalExpr u r w)
                     (if b then [ ([] , factor k {proj₂ p} u r) , after k {proj₂ p} u r ] else [])
                   ≡ (if b then [ ([] , evalExpr u r w * factor k {proj₂ p} u r)
                                , after k {proj₂ p} u r ] else [])
    either true  = refl
    either false = refl
𝕄-plain (arrᵍ f ◅ k) {p} u r =
  trans (𝕄-◅ u (arrᵍ f) k r)
    (trans (extend-one (Functor.₁ (𝕄 u) k) (⟦ f ⟧⇒ u r)) (𝕄-plain k {proj₂ p} u (⟦ f ⟧⇒ u r)))
𝕄-plain (withinᵍ _ ◅ _) {p} u r = ⊥-elim-irr (proj₁ p)
𝕄-plain (eachᵍ _ _ ◅ _) {p} u r = ⊥-elim-irr (proj₁ p)
𝕄-plain (bindᵍ _ ◅ _) {p}   u r = ⊥-elim-irr (proj₁ p)

via-normal : (k : Step Γ Δ) .{z : Plain k} (a : Analysis Δ) (ctx : EvalCtx Γ)
           → ⟦ via k a ⟧ ctx
             ≡ (if passes k {z} (ctxVar ctx) (ctxRow ctx)
                then ⟦ a ⟧ (mkCtx (after k {z} (ctxVar ctx) (ctxRow ctx)) (ctxPath ctx)
                                  (ctxWeight ctx * factor k {z} (ctxVar ctx) (ctxRow ctx))
                                  (ctxVar ctx))
                else [])
via-normal k {q} a ctx =
  trans (via-𝕄 k a ctx)
    (trans (cong (concatMap _) (𝕄-plain k {q} (ctxVar ctx) (ctxRow ctx)))
           (either (passes k {q} (ctxVar ctx) (ctxRow ctx))))
  where
    f = λ ((p , w) , r) →
          ⟦ a ⟧ (mkCtx r (foldl joinPath (ctxPath ctx) p) (ctxWeight ctx * w) (ctxVar ctx))

    either : ∀ b {x} → concatMap f (if b then [ x ] else []) ≡ (if b then f x else [])
    either true  = LP.++-identityʳ _
    either false = refl

-- The same, over the bag `stepM` gives.
via-meaning : (k : Step Γ Δ) .{_ : Plain k} (a : Analysis Δ) (ctx : EvalCtx Γ)
            → ⟦ via k a ⟧ ctx
              ≡ concatMap (λ (w , r) →
                  ⟦ a ⟧ (mkCtx r (ctxPath ctx) (ctxWeight ctx * w) (ctxVar ctx)))
                  (stepM k (ctxVar ctx) (ctxRow ctx))
via-meaning k {q} a ctx =
  trans (via-normal k {q} a ctx)
    (trans (either (passes k {q} (ctxVar ctx) (ctxRow ctx)))
           (cong (λ m → concatMap f (strip m))
                 (sym (𝕄-plain k {q} (ctxVar ctx) (ctxRow ctx)))))
  where
    f = λ (w , r) → ⟦ a ⟧ (mkCtx r (ctxPath ctx) (ctxWeight ctx * w) (ctxVar ctx))

    either : ∀ b {p w r} → (if b then f (w , r) else [])
                           ≡ concatMap f (strip (if b then [ (p , w) , r ] else []))
    either true  = sym (LP.++-identityʳ _)
    either false = refl

-- `l` reads the row after `k`.
passes-after : (k : Step Γ Δ) (l : Step Δ Θ) .{p : Plain k} .{q : Plain l} → ∀ u r
             → passes (k ⨾ l) {Plain-⨾ k l p q} u r
               ≡ passes k {p} u r ∧ passes l {q} u (after k {p} u r)
passes-after idˢ l u r = refl
passes-after (keepᵍ c ◅ k) l {p} {q} u r =
  trans (cong (evalExpr u r c ∧_) (passes-after k l {proj₂ p} {q} u r))
        (sym (∧-assoc (evalExpr u r c) (passes k {proj₂ p} u r) _))
passes-after (weighᵍ _ _ ◅ k) l {p} {q} u r = passes-after k l {proj₂ p} {q} u r
passes-after (arrᵍ f ◅ k) l {p} {q} u r = passes-after k l {proj₂ p} {q} u (⟦ f ⟧⇒ u r)
passes-after (withinᵍ _ ◅ _)  l {p} u r = ⊥-elim-irr (proj₁ p)
passes-after (eachᵍ _ _ ◅ _)  l {p} u r = ⊥-elim-irr (proj₁ p)
passes-after (bindᵍ _ ◅ _)    l {p} u r = ⊥-elim-irr (proj₁ p)

factor-after : (k : Step Γ Δ) (l : Step Δ Θ) .{p : Plain k} .{q : Plain l} → ∀ u r
             → factor (k ⨾ l) {Plain-⨾ k l p q} u r
               ≡ factor k {p} u r * factor l {q} u (after k {p} u r)
factor-after idˢ l u r = sym (ℚP.*-identityˡ _)
factor-after (keepᵍ _ ◅ k) l {p} {q} u r = factor-after k l {proj₂ p} {q} u r
factor-after (weighᵍ _ w ◅ k) l {p} {q} u r =
  trans (cong (evalExpr u r w *_) (factor-after k l {proj₂ p} {q} u r))
        (sym (ℚP.*-assoc (evalExpr u r w) (factor k {proj₂ p} u r) _))
factor-after (arrᵍ f ◅ k) l {p} {q} u r = factor-after k l {proj₂ p} {q} u (⟦ f ⟧⇒ u r)
factor-after (withinᵍ _ ◅ _) l {p} u r = ⊥-elim-irr (proj₁ p)
factor-after (eachᵍ _ _ ◅ _) l {p} u r = ⊥-elim-irr (proj₁ p)
factor-after (bindᵍ _ ◅ _)   l {p} u r = ⊥-elim-irr (proj₁ p)

------------------------------------------------------------------------
-- Plain steps with the same effect
------------------------------------------------------------------------

record Same (k l : Step Γ Δ) .{p : Plain k} .{q : Plain l} : Set where
  constructor same
  field
    same-passes : ∀ u r → passes k {p} u r ≡ passes l {q} u r
    same-factor : ∀ u r → factor k {p} u r ≡ factor l {q} u r
    same-after  : ∀ u r → after k {p} u r ≡ after l {q} u r

open Same public

same-𝕄 : (k l : Step Γ Δ) .{p : Plain k} .{q : Plain l} → Same k l {p} {q}
       → ∀ u r → Functor.₁ (𝕄 u) k r ≡ Functor.₁ (𝕄 u) l r
same-𝕄 k l {p} {q} s u r =
  trans (𝕄-plain k {p} u r)
    (trans (cong₂ (λ b (x : W × Row _) → if b then [ x ] else [])
                  (same-passes s u r)
                  (cong₂ (λ f r′ → ([] , f) , r′) (same-factor s u r) (same-after s u r)))
           (sym (𝕄-plain l {q} u r)))

same-≋ : (k l : Step Γ Δ) .{p : Plain k} .{q : Plain l} → Same k l {p} {q}
       → (a : Analysis Δ) → via k a ≋ via l a
same-≋ k l {p} {q} s = 𝕄-≋ (same-𝕄 k l {p} {q} s)

------------------------------------------------------------------------
-- Cutflows after a plain step
------------------------------------------------------------------------

-- What a step does to the context in which the rows after it are recorded.
stepCtx : (k : Step Γ Δ) .{z : Plain k} → CutCtx Γ → CutCtx Δ
stepCtx k {z} (mkCutCtx r p w u b) =
  mkCutCtx (after k {z} u r) p (w * factor k {z} u r) u (b ∧ passes k {z} u r)

via-normalᶠ : (k : Step Γ Δ) .{z : Plain k} (a : Analysis Δ) (ctx : CutCtx Γ)
            → cutflow (via k a) ctx ≡ cutflow a (stepCtx k {z} ctx)
via-normalᶠ idˢ a (mkCutCtx r p w u b) =
  cong₂ (λ w′ b′ → cutflow a (mkCutCtx r p w′ u b′))
        (sym (ℚP.*-identityʳ w)) (sym (∧-identityʳ b))
via-normalᶠ (keepᵍ c ◅ k) {q} a (mkCutCtx r p w u b) =
  trans (via-normalᶠ k {proj₂ q} a (mkCutCtx r p w u (b ∧ evalExpr u r c)))
        (cong (λ b′ → cutflow a (mkCutCtx (after k {proj₂ q} u r) p
                                          (w * factor k {proj₂ q} u r) u b′))
              (∧-assoc b (evalExpr u r c) (passes k {proj₂ q} u r)))
via-normalᶠ (weighᵍ _ v ◅ k) {q} a (mkCutCtx r p w u b) =
  trans (via-normalᶠ k {proj₂ q} a (mkCutCtx r p (w * evalExpr u r v) u b))
        (cong (λ w′ → cutflow a (mkCutCtx (after k {proj₂ q} u r) p w′ u
                                          (b ∧ passes k {proj₂ q} u r)))
              (ℚP.*-assoc w (evalExpr u r v) (factor k {proj₂ q} u r)))
via-normalᶠ (arrᵍ f ◅ k) {q} a (mkCutCtx r p w u b) =
  via-normalᶠ k {proj₂ q} a (mkCutCtx (⟦ f ⟧⇒ u r) p w u b)
via-normalᶠ (withinᵍ _ ◅ _) {q} a ctx = ⊥-elim-irr (proj₁ q)
via-normalᶠ (eachᵍ _ _ ◅ _) {q} a ctx = ⊥-elim-irr (proj₁ q)
via-normalᶠ (bindᵍ _ ◅ _) {q}   a ctx = ⊥-elim-irr (proj₁ q)

same-≋ᶠ : (k l : Step Γ Δ) .{p : Plain k} .{q : Plain l} → Same k l {p} {q}
        → (a : Analysis Δ) → via k a ≋ᶠ via l a
same-≋ᶠ k l {p} {q} s a = mk≋ᶠ λ ctx@(mkCutCtx r path w u b) →
  trans (via-normalᶠ k {p} a ctx)
    (trans (cong₂ (λ (x : Row _ × ℚ) c → cutflow a (mkCutCtx (proj₁ x) path (w * proj₂ x) u (b ∧ c)))
                  (cong₂ _,_ (same-after s u r) (same-factor s u r))
                  (same-passes s u r))
           (sym (via-normalᶠ l {q} a ctx)))

-- Law 2 for cutflows: the same rows in the same order.
via-congᶠ : (k : Step Γ Δ) .{_ : Plain k} {a b : Analysis Δ} → a ≋ᶠ b → via k a ≋ᶠ via k b
via-congᶠ k {q} {a} {b} p = mk≋ᶠ λ ctx →
  trans (via-normalᶠ k {q} a ctx)
    (trans (rows-at p (stepCtx k {q} ctx)) (sym (via-normalᶠ k {q} b ctx)))

-- Analyses whose counts are equal, whatever the rows are called, have equal
-- counts after the step.
via-cong-rows : (k : Step Γ Δ) .{z : Plain k} {a b : Analysis Δ}
              → (∀ ctx → rows (cutflow a ctx) ≡ rows (cutflow b ctx))
              → ∀ ctx → rows (cutflow (via k a) ctx) ≡ rows (cutflow (via k b) ctx)
via-cong-rows k {q} {a} {b} p ctx =
  trans (cong rows (via-normalᶠ k {q} a ctx))
    (trans (p (stepCtx k {q} ctx)) (sym (cong rows (via-normalᶠ k {q} b ctx))))

via-emptyᶠ : (k : Step Γ Δ) .{_ : Plain k} → via k empty ≋ᶠ empty
via-emptyᶠ k {q} = mk≋ᶠ (via-normalᶠ k {q} empty)

via-∥ᶠ : (k : Step Γ Δ) .{_ : Plain k} {a b : Analysis Δ}
       → via k (a ∥ b) ≋ᶠ (via k a ∥ via k b)
via-∥ᶠ k {q} {a} {b} = mk≋ᶠ λ ctx →
  trans (via-normalᶠ k {q} (a ∥ b) ctx)
        (sym (cong₂ _++_ (via-normalᶠ k {q} a ctx) (via-normalᶠ k {q} b ctx)))

via-fuseᶠ : (k : Step Γ Δ) .{_ : Plain k} {a b : Analysis Δ}
          → (via k a ∥ via k b) ≋ᶠ via k (a ∥ b)
via-fuseᶠ k {q} = ≋ᶠ-sym (via-∥ᶠ k {q})

-- A plain step adds no cut sites and renames none, so kernels keep the rows of
-- `a`.
cutSites-via : (k : Step Γ Δ) .{_ : Plain k} (a : Analysis Δ)
             → ∀ p → cutSites p (via k a) ≡ cutSites p a
cutSites-via idˢ                  a p = refl
cutSites-via (keepᵍ _ ◅ k) {q}    a p = cutSites-via k {proj₂ q} a p
cutSites-via (weighᵍ _ _ ◅ k) {q} a p = cutSites-via k {proj₂ q} a p
cutSites-via (arrᵍ _ ◅ k) {q}     a p = cutSites-via k {proj₂ q} a p
cutSites-via (withinᵍ _ ◅ _) {q}  a p = ⊥-elim-irr (proj₁ q)
cutSites-via (eachᵍ _ _ ◅ _) {q}  a p = ⊥-elim-irr (proj₁ q)
cutSites-via (bindᵍ _ ◅ _) {q}    a p = ⊥-elim-irr (proj₁ q)

------------------------------------------------------------------------
-- Law 3: independent steps commute
------------------------------------------------------------------------

-- A step of cuts and weights. It computes, so for a concrete step the proof is
-- found by itself.
ArrowFreeGen : Gen Γ Δ → Set
ArrowFreeGen (keepᵍ _)    = ⊤
ArrowFreeGen (weighᵍ _ _) = ⊤
ArrowFreeGen (withinᵍ _)  = ⊥
ArrowFreeGen (arrᵍ _)     = ⊥
ArrowFreeGen (eachᵍ _ _)  = ⊥
ArrowFreeGen (bindᵍ _)    = ⊥

ArrowFree : Step Γ Δ → Set
ArrowFree idˢ     = ⊤
ArrowFree (g ◅ k) = ArrowFreeGen g × ArrowFree k

ArrowFree-⨾ : (k : Step Γ Δ) (l : Step Δ Θ) → ArrowFree k → ArrowFree l → ArrowFree (k ⨾ l)
ArrowFree-⨾ idˢ     l p       q = q
ArrowFree-⨾ (g ◅ k) l (x , p) q = x , ArrowFree-⨾ k l p q

arrowFree⇒plain : (k : Step Γ Δ) → ArrowFree k → Plain k
arrowFree⇒plain idˢ                  p       = tt
arrowFree⇒plain (keepᵍ _ ◅ k)    (_ , p) = tt , arrowFree⇒plain k p
arrowFree⇒plain (weighᵍ _ _ ◅ k) (_ , p) = tt , arrowFree⇒plain k p

private
  same-row : (k : Step Γ Δ) (z : ArrowFree k) → ∀ u r
           → _≡_ {A = Σ Schema Row} (Δ , after k {arrowFree⇒plain k z} u r) (Γ , r)
  same-row idˢ                  p       u r = refl
  same-row (keepᵍ _ ◅ k)    (_ , p) u r = same-row k p u r
  same-row (weighᵍ _ _ ◅ k) (_ , p) u r = same-row k p u r

-- A step with no arrow leaves the schema alone, and reads the same row.
after-same : (k : Step Γ Γ) (z : ArrowFree k) → ∀ u r
           → after k {arrowFree⇒plain k z} u r ≡ r
after-same k z u r =
  ,-injectiveʳ-≡ (Decidable⇒UIP.≡-irrelevant _≟ˢ_) (same-row k z u r) refl

passes-⨾ : (k l : Step Γ Γ) (x : ArrowFree k) .{q : Plain l} → ∀ u r
         → passes (k ⨾ l) {Plain-⨾ k l (arrowFree⇒plain k x) q} u r
           ≡ passes k {arrowFree⇒plain k x} u r ∧ passes l {q} u r
passes-⨾ k l x {q} u r =
  trans (passes-after k l {arrowFree⇒plain k x} {q} u r)
        (cong (λ r′ → passes k {arrowFree⇒plain k x} u r ∧ passes l {q} u r′) (after-same k x u r))

factor-⨾ : (k l : Step Γ Γ) (x : ArrowFree k) .{q : Plain l} → ∀ u r
         → factor (k ⨾ l) {Plain-⨾ k l (arrowFree⇒plain k x) q} u r
           ≡ factor k {arrowFree⇒plain k x} u r * factor l {q} u r
factor-⨾ k l x {q} u r =
  trans (factor-after k l {arrowFree⇒plain k x} {q} u r)
        (cong (λ r′ → factor k {arrowFree⇒plain k x} u r * factor l {q} u r′) (after-same k x u r))

-- A cut and a weight do not change what later steps read.
comm : (k l : Step Γ Γ) (x : ArrowFree k) (y : ArrowFree l)
     → Same (k ⨾ l) (l ⨾ k)
            {arrowFree⇒plain (k ⨾ l) (ArrowFree-⨾ k l x y)}
            {arrowFree⇒plain (l ⨾ k) (ArrowFree-⨾ l k y x)}
comm k l x y = same
  (λ u r → trans (passes-⨾ k l x {arrowFree⇒plain l y} u r)
             (trans (∧-comm (passes k {arrowFree⇒plain k x} u r) _)
                    (sym (passes-⨾ l k y {arrowFree⇒plain k x} u r))))
  (λ u r → trans (factor-⨾ k l x {arrowFree⇒plain l y} u r)
             (trans (ℚP.*-comm (factor k {arrowFree⇒plain k x} u r) _)
                    (sym (factor-⨾ l k y {arrowFree⇒plain k x} u r))))
  (λ u r → trans (after-same (k ⨾ l) (ArrowFree-⨾ k l x y) u r)
                 (sym (after-same (l ⨾ k) (ArrowFree-⨾ l k y x) u r)))

via-comm : (k l : Step Γ Γ) {x : ArrowFree k} {y : ArrowFree l} (a : Analysis Γ)
         → via (k ⨾ l) a ≋ via (l ⨾ k) a
via-comm k l {x} {y} =
  same-≋ (k ⨾ l) (l ⨾ k)
         {arrowFree⇒plain (k ⨾ l) (ArrowFree-⨾ k l x y)}
         {arrowFree⇒plain (l ⨾ k) (ArrowFree-⨾ l k y x)}
         (comm k l x y)

via-commᶠ : (k l : Step Γ Γ) {x : ArrowFree k} {y : ArrowFree l} (a : Analysis Γ)
          → via (k ⨾ l) a ≋ᶠ via (l ⨾ k) a
via-commᶠ k l {x} {y} =
  same-≋ᶠ (k ⨾ l) (l ⨾ k)
          {arrowFree⇒plain (k ⨾ l) (ArrowFree-⨾ k l x y)}
          {arrowFree⇒plain (l ⨾ k) (ArrowFree-⨾ l k y x)}
          (comm k l x y)

-- An arrow and a cut commute if the cut reads the same on both sides of it.
arr-where-same : (f : Γ ⇒ Δ) (c : Expr Δ bool) (c′ : Expr Γ bool)
               → (∀ u r → evalExpr u r c′ ≡ evalExpr u (⟦ f ⟧⇒ u r) c)
               → Same (arrˢ f ⨾ whereˢ c) (whereˢ c′ ⨾ arrˢ f)
arr-where-same f c c′ q =
  same (λ u r → cong (_∧ true) (sym (q u r))) (λ _ _ → refl) (λ _ _ → refl)

arr-where : (f : Γ ⇒ Δ) (c : Expr Δ bool) (c′ : Expr Γ bool)
          → (∀ u r → evalExpr u r c′ ≡ evalExpr u (⟦ f ⟧⇒ u r) c)
          → (a : Analysis Δ) → via (arrˢ f ⨾ whereˢ c) a ≋ via (whereˢ c′ ⨾ arrˢ f) a
arr-where f c c′ q =
  same-≋ (arrˢ f ⨾ whereˢ c) (whereˢ c′ ⨾ arrˢ f) (arr-where-same f c c′ q)

arr-whereᶠ : (f : Γ ⇒ Δ) (c : Expr Δ bool) (c′ : Expr Γ bool)
           → (∀ u r → evalExpr u r c′ ≡ evalExpr u (⟦ f ⟧⇒ u r) c)
           → (a : Analysis Δ) → via (arrˢ f ⨾ whereˢ c) a ≋ᶠ via (whereˢ c′ ⨾ arrˢ f) a
arr-whereᶠ f c c′ q =
  same-≋ᶠ (arrˢ f ⨾ whereˢ c) (whereˢ c′ ⨾ arrˢ f) (arr-where-same f c c′ q)

-- The same for a weight.
arr-weigh-same : ∀ s (f : Γ ⇒ Δ) (w : Expr Δ num) (w′ : Expr Γ num)
               → (∀ u r → evalExpr u r w′ ≡ evalExpr u (⟦ f ⟧⇒ u r) w)
               → Same (arrˢ f ⨾ weighˢ s w) (weighˢ s w′ ⨾ arrˢ f)
arr-weigh-same s f w w′ q =
  same (λ _ _ → refl) (λ u r → cong (_* 1ℚ) (sym (q u r))) (λ _ _ → refl)

arr-weigh : ∀ s (f : Γ ⇒ Δ) (w : Expr Δ num) (w′ : Expr Γ num)
          → (∀ u r → evalExpr u r w′ ≡ evalExpr u (⟦ f ⟧⇒ u r) w)
          → (a : Analysis Δ) → via (arrˢ f ⨾ weighˢ s w) a ≋ via (weighˢ s w′ ⨾ arrˢ f) a
arr-weigh s f w w′ q =
  same-≋ (arrˢ f ⨾ weighˢ s w) (weighˢ s w′ ⨾ arrˢ f) (arr-weigh-same s f w w′ q)

arr-weighᶠ : ∀ s (f : Γ ⇒ Δ) (w : Expr Δ num) (w′ : Expr Γ num)
           → (∀ u r → evalExpr u r w′ ≡ evalExpr u (⟦ f ⟧⇒ u r) w)
           → (a : Analysis Δ) → via (arrˢ f ⨾ weighˢ s w) a ≋ᶠ via (weighˢ s w′ ⨾ arrˢ f) a
arr-weighᶠ s f w w′ q =
  same-≋ᶠ (arrˢ f ⨾ weighˢ s w) (weighˢ s w′ ⨾ arrˢ f) (arr-weigh-same s f w w′ q)

------------------------------------------------------------------------
-- Law 4: cuts in sequence, and weights
------------------------------------------------------------------------

where-where-same : (p q : Expr Γ bool) → Same (whereˢ p ⨾ whereˢ q) (whereˢ (andB p q))
where-where-same p q =
  same (λ u r → sym (∧-assoc (evalExpr u r p) (evalExpr u r q) true))
       (λ _ _ → refl) (λ _ _ → refl)

where-where : (p q : Expr Γ bool) (a : Analysis Γ)
            → via (whereˢ p ⨾ whereˢ q) a ≋ via (whereˢ (andB p q)) a
where-where p q = same-≋ (whereˢ p ⨾ whereˢ q) (whereˢ (andB p q)) (where-where-same p q)

where-whereᶠ : (p q : Expr Γ bool) (a : Analysis Γ)
             → via (whereˢ p ⨾ whereˢ q) a ≋ᶠ via (whereˢ (andB p q)) a
where-whereᶠ p q = same-≋ᶠ (whereˢ p ⨾ whereˢ q) (whereˢ (andB p q)) (where-where-same p q)

-- Two weights are their product, in any slot `t`: fills do not see slots. A
-- slot is a grade (`docs/Categories.md` §5), and the merged step has one slot
-- where there were two, so checks on slots see a different analysis.
weigh-weigh-same : ∀ s s′ t (v w : Expr Γ num)
                 → Same (weighˢ s v ⨾ weighˢ s′ w) (weighˢ t (mul v w))
weigh-weigh-same s s′ t v w =
  same (λ _ _ → refl)
       (λ u r → sym (ℚP.*-assoc (evalExpr u r v) (evalExpr u r w) 1ℚ))
       (λ _ _ → refl)

weigh-weigh : ∀ s s′ t (v w : Expr Γ num) (a : Analysis Γ)
            → via (weighˢ s v ⨾ weighˢ s′ w) a ≋ via (weighˢ t (mul v w)) a
weigh-weigh s s′ t v w =
  same-≋ (weighˢ s v ⨾ weighˢ s′ w) (weighˢ t (mul v w)) (weigh-weigh-same s s′ t v w)

weigh-weighᶠ : ∀ s s′ t (v w : Expr Γ num) (a : Analysis Γ)
             → via (weighˢ s v ⨾ weighˢ s′ w) a ≋ᶠ via (weighˢ t (mul v w)) a
weigh-weighᶠ s s′ t v w =
  same-≋ᶠ (weighˢ s v ⨾ weighˢ s′ w) (weighˢ t (mul v w)) (weigh-weigh-same s s′ t v w)

------------------------------------------------------------------------
-- Counted steps
------------------------------------------------------------------------

-- What a counted step records by itself.
recordedᶜ : Universe → Counted Γ Δ → W → Row Γ → List Record
recordedᶜ u k = meaning u (applyᶜ k empty)

meaning-applyᶜ
  : ∀ u (k : Counted Γ Δ) (a : Analysis Δ) → ∀ w r
  → meaning u (applyᶜ k a) w r ≡ recordedᶜ u k w r ++ meaning u (via (stepOf k) a) w r
meaning-applyᶜ u idᶜ a w r =
  cong (_++ meaning u a w r) (sym (meaning-none u w r))
meaning-applyᶜ u (keepᶜ c k) a w r =
  trans (meaning-keep u c (applyᶜ k a) w r)
    (trans (either (evalExpr u r c))
      (sym (cong₂ _++_ (meaning-keep u c (applyᶜ k empty) w r)
                       (meaning-keep u c (via (stepOf k) a) w r))))
  where
    either : ∀ b → (if b then meaning u (applyᶜ k a) w r else [])
                   ≡ (if b then recordedᶜ u k w r else [])
                     ++ (if b then meaning u (via (stepOf k) a) w r else [])
    either true  = meaning-applyᶜ u k a w r
    either false = refl
meaning-applyᶜ u (weighᶜ s v k) a (p , w) r =
  trans (meaning-weigh u s v (applyᶜ k a) p w r)
    (trans (meaning-applyᶜ u k a (p , w * evalExpr u r v) r)
      (sym (cong₂ _++_ (meaning-weigh u s v (applyᶜ k empty) p w r)
                       (meaning-weigh u s v (via (stepOf k) a) p w r))))
meaning-applyᶜ u (countᶜ n c k) a w r =
  trans (meaning-∥ u (tally n c) (applyᶜ k a) w r)
    (trans (cong (meaning u (tally n c) w r ++_) (meaning-applyᶜ u k a w r))
      (trans (sym (LP.++-assoc (meaning u (tally n c) w r) (recordedᶜ u k w r) _))
             (cong (_++ meaning u (via (stepOf k) a) w r)
                   (sym (meaning-∥ u (tally n c) (applyᶜ k empty) w r)))))
meaning-applyᶜ u (arrᶜ f k) a w r =
  trans (meaning-arr u f (applyᶜ k a) w r)
    (trans (meaning-applyᶜ u k a w (⟦ f ⟧⇒ u r))
      (sym (cong₂ _++_ (meaning-arr u f (applyᶜ k empty) w r)
                       (meaning-arr u f (via (stepOf k) a) w r))))

-- A count records its tick, then what follows records.
recorded-count
  : ∀ u n (c : Expr Γ bool) (k : Counted Γ Δ) → ∀ w r
  → recordedᶜ u (countᶜ n c k) w r ≡ meaning u (tally n c) w r ++ recordedᶜ u k w r
recorded-count u n c k w r = meaning-∥ u (tally n c) (applyᶜ k empty) w r

-- Composition: what `k` records, then what `l` records after the step of `k`.
recorded-⨾
  : ∀ u (k : Counted Γ Δ) (l : Counted Δ Θ) → ∀ w r
  → recordedᶜ u (k ⨾ᶜ l) w r
    ≡ recordedᶜ u k w r ++ meaning u (via (stepOf k) (applyᶜ l empty)) w r
recorded-⨾ u k l w r =
  trans (cong (λ a → meaning u a w r) (applyᶜ-⨾ k l empty))
        (meaning-applyᶜ u k (applyᶜ l empty) w r)

private
  -- Nothing, after plain steps, is still nothing.
  via-none : ∀ u (k : Step Γ Δ) .{_ : Plain k} w r → meaning u (via k empty) w r ≡ []
  via-none u idˢ w r = meaning-none u w r
  via-none u (keepᵍ c ◅ k) {q} w r =
    trans (meaning-keep u c (via k empty) w r)
      (trans (cong (λ m → if evalExpr u r c then m else [])
                   (via-none u k {proj₂ q} w r))
             (if-eta (evalExpr u r c)))
  via-none u (weighᵍ s v ◅ k) {q} (p , w) r =
    trans (meaning-weigh u s v (via k empty) p w r) (via-none u k {proj₂ q} _ r)
  via-none u (arrᵍ f ◅ k) {q} w r =
    trans (meaning-arr u f (via k empty) w r) (via-none u k {proj₂ q} w _)
  via-none u (withinᵍ _ ◅ _) {q} w r = ⊥-elim-irr (proj₁ q)
  via-none u (eachᵍ _ _ ◅ _) {q} w r = ⊥-elim-irr (proj₁ q)
  via-none u (bindᵍ _ ◅ _) {q} w r   = ⊥-elim-irr (proj₁ q)

recorded-plain : ∀ u (k : Step Γ Δ) (p : Plain k) → ∀ w r → recordedᶜ u (plain k {p}) w r ≡ []
recorded-plain u k p w r =
  trans (cong (λ a → meaning u a w r) (applyᶜ-plain k p empty)) (via-none u k {p} w r)

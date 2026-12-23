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
-- Pipelines: what `applyᶜ k a` records is what `k` records (`recordedᶜ`) and
-- `a` transported along the step of `k` (`stepOf k`). For any pipeline this is
-- up to order (`meaning-applyᶜ-↭`), since a generator that repeats rows
-- interleaves the two. If none repeats (`Once`), the records come first
-- (`meaning-applyᶜ`). So composing pipelines composes what they record
-- (`recorded-⨾`, `recorded-⨾-↭`), a record only records (`recorded-record`, and
-- `stepOf` ignores it), and a step as a pipeline records nothing
-- (`recorded-plain`). `meaning-condSF`: the conditional scale factor of
-- `HEP.DSL.Surface` means what `condSF` means.
--
-- The cutflow laws are about the rows of the analysis after the step: a plain
-- step records none. They do not hold of pipelines. Those record once under
-- `∥` and twice when distributed (`test/StepTests.agda`), and their rows depend
-- on the order of the steps.
module HEP.Semantics.Step where

open import Data.Bool.Base using (Bool; true; false; _∧_; not; if_then_else_; T)
open import Data.Bool.Properties using (∧-assoc; ∧-comm; ∧-identityʳ; if-eta)
open import Data.Maybe.Base using (just; nothing; maybe′)
open import Data.List.Base using (List; []; _∷_; [_]; _++_; map; concatMap; foldl; length)
import Data.List.Properties as LP
open import Data.List.Relation.Binary.Permutation.Propositional
  using (_↭_; refl; ↭-reflexive; ↭-sym; ↭-trans)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties
  using (++⁺; ++⁺ˡ)
open import Data.Nat.Base using (ℕ; _≤_; z≤n; s≤s)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Product.Properties using (,-injectiveʳ-≡)
open import Data.Sum.Base using (inj₁; inj₂)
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
open import HEP.DSL.Surface using (runPipeline; applyCondSFAs)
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
open import HEP.Semantics.Constructs using (GivesKind; gen-kind)

open FreeAnalyses using (act)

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

private
  concatMap-[] : {A B : Set} (xs : List A) → concatMap (λ _ → [] {A = B}) xs ≡ []
  concatMap-[] []       = refl
  concatMap-[] (_ ∷ xs) = concatMap-[] xs

via-empty : (k : Step Γ Δ) → via k empty ≋ empty
via-empty k = exact λ ctx →
  trans (via-𝕄 k empty ctx) (concatMap-[] (Functor.₁ (𝕄 (ctxVar ctx)) k (ctxRow ctx)))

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

-- What one plain generator does to a row: whether it keeps it, what it does to
-- a weight, and what comes after reads.
gate : {g : Gen Γ Δ} → Plainly g → Universe → Row Γ → Bool
gate (isKeep c)    u r = evalExpr u r c
gate (isWeigh _ _) u r = true
gate (isArr _)     u r = true

scaled : {g : Gen Γ Δ} → Plainly g → Universe → Row Γ → ℚ → ℚ
scaled (isKeep _)    u r x = x
scaled (isWeigh _ w) u r x = evalExpr u r w * x
scaled (isArr _)     u r x = x

moved : {g : Gen Γ Δ} → Plainly g → Universe → Row Γ → Row Δ
moved (isKeep _)    u r = r
moved (isWeigh _ _) u r = r
moved (isArr f)     u r = ⟦ f ⟧⇒ u r

passes : (k : Step Γ Δ) .{_ : Plain k} → Universe → Row Γ → Bool
passes idˢ         u r = true
passes (g ◅ k) {p} u r =
  gate (plainly g (proj₁ p)) u r ∧ passes k {proj₂ p} u (moved (plainly g (proj₁ p)) u r)

factor : (k : Step Γ Δ) .{_ : Plain k} → Universe → Row Γ → ℚ
factor idˢ         u r = 1ℚ
factor (g ◅ k) {p} u r =
  scaled (plainly g (proj₁ p)) u r (factor k {proj₂ p} u (moved (plainly g (proj₁ p)) u r))

-- The row that what comes after reads.
after : (k : Step Γ Δ) .{_ : Plain k} → Universe → Row Γ → Row Δ
after idˢ         u r = r
after (g ◅ k) {p} u r = after k {proj₂ p} u (moved (plainly g (proj₁ p)) u r)

private
  -- One plain generator before a step whose map is known.
  𝕄-before
    : {g : Gen Γ Δ} (v : Plainly g) (k : Step Δ Θ) → ∀ u r {b x r′}
    → Functor.₁ (𝕄 u) k (moved v u r) ≡ (if b then [ ([] , x) , r′ ] else [])
    → Functor.₁ (𝕄 u) (g ◅ k) r
      ≡ (if gate v u r ∧ b then [ ([] , scaled v u r x) , r′ ] else [])
  𝕄-before (isKeep c) k u r {b} {x} {r′} ih =
    trans (𝕄-◅ u (keepᵍ c) k r) (either (evalExpr u r c))
    where
      either : ∀ q → extend (Functor.₁ (𝕄 u) k) (if q then [ 𝟏 , r ] else [])
                     ≡ (if q ∧ b then [ ([] , x) , r′ ] else [])
      either true  = trans (extend-one (Functor.₁ (𝕄 u) k) r) ih
      either false = refl
  𝕄-before (isWeigh s w) k u r {b} {x} {r′} ih =
    trans (𝕄-◅ u (weighᵍ s w) k r)
      (trans (LP.++-identityʳ _)
        (trans (cong (stamp ([] , evalExpr u r w)) ih) (either b)))
    where
      either : ∀ q → stamp ([] , evalExpr u r w) (if q then [ ([] , x) , r′ ] else [])
                     ≡ (if q then [ ([] , evalExpr u r w * x) , r′ ] else [])
      either true  = refl
      either false = refl
  𝕄-before (isArr f) k u r ih =
    trans (𝕄-◅ u (arrᵍ f) k r)
      (trans (extend-one (Functor.₁ (𝕄 u) k) (⟦ f ⟧⇒ u r)) ih)

-- What the map of a plain step is.
𝕄-plain : (k : Step Γ Δ) .{z : Plain k} → ∀ u r
        → Functor.₁ (𝕄 u) k r
          ≡ (if passes k {z} u r then [ ([] , factor k {z} u r) , after k {z} u r ] else [])
𝕄-plain idˢ u r = refl
𝕄-plain (g ◅ k) {p} u r =
  𝕄-before (plainly g (proj₁ p)) k u r
           (𝕄-plain k {proj₂ p} u (moved (plainly g (proj₁ p)) u r))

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

private
  gate-after : {g : Gen Γ Δ} (v : Plainly g) → ∀ u r x y
             → gate v u r ∧ (x ∧ y) ≡ (gate v u r ∧ x) ∧ y
  gate-after v u r x y = sym (∧-assoc (gate v u r) x y)

  scaled-after : {g : Gen Γ Δ} (v : Plainly g) → ∀ u r x y
               → scaled v u r (x * y) ≡ scaled v u r x * y
  scaled-after (isKeep _)    u r x y = refl
  scaled-after (isWeigh _ w) u r x y = sym (ℚP.*-assoc (evalExpr u r w) x y)
  scaled-after (isArr _)     u r x y = refl

-- `l` reads the row after `k`.
passes-after : (k : Step Γ Δ) (l : Step Δ Θ) .{p : Plain k} .{q : Plain l} → ∀ u r
             → passes (k ⨾ l) {Plain-⨾ k l p q} u r
               ≡ passes k {p} u r ∧ passes l {q} u (after k {p} u r)
passes-after idˢ l u r = refl
passes-after (g ◅ k) l {p} {q} u r =
  trans (cong (gate (plainly g (proj₁ p)) u r ∧_)
              (passes-after k l {proj₂ p} {q} u (moved (plainly g (proj₁ p)) u r)))
        (gate-after (plainly g (proj₁ p)) u r _ _)

factor-after : (k : Step Γ Δ) (l : Step Δ Θ) .{p : Plain k} .{q : Plain l} → ∀ u r
             → factor (k ⨾ l) {Plain-⨾ k l p q} u r
               ≡ factor k {p} u r * factor l {q} u (after k {p} u r)
factor-after idˢ l u r = sym (ℚP.*-identityˡ _)
factor-after (g ◅ k) l {p} {q} u r =
  trans (cong (scaled (plainly g (proj₁ p)) u r)
              (factor-after k l {proj₂ p} {q} u (moved (plainly g (proj₁ p)) u r)))
        (scaled-after (plainly g (proj₁ p)) u r _ _)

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

private
  -- One plain generator before a step whose cutflow is known.
  cut-before
    : {g : Gen Γ Δ} (v : Plainly g) (a : Analysis Δ) → ∀ r p w u b
    → cutflow (act g a) (mkCutCtx r p w u b)
      ≡ cutflow a (mkCutCtx (moved v u r) p (scaled v u r 1ℚ * w) u (b ∧ gate v u r))
  cut-before (isKeep c) a r p w u b =
    trans (cut-keep c a r p w u b)
          (cong (λ w′ → cutflow a (mkCutCtx r p w′ u (b ∧ evalExpr u r c)))
                (sym (ℚP.*-identityˡ w)))
  cut-before (isWeigh s v) a r p w u b =
    cong₂ (λ w′ b′ → cutflow a (mkCutCtx r p w′ u b′))
          (sym (trans (cong (_* w) (ℚP.*-identityʳ (evalExpr u r v)))
                      (ℚP.*-comm (evalExpr u r v) w)))
          (sym (∧-identityʳ b))
  cut-before (isArr f) a r p w u b =
    trans (cut-arr f a r p w u b)
          (cong₂ (λ w′ b′ → cutflow a (mkCutCtx (⟦ f ⟧⇒ u r) p w′ u b′))
                 (sym (ℚP.*-identityˡ w)) (sym (∧-identityʳ b)))

  weights : {g : Gen Γ Δ} (v : Plainly g) → ∀ u r w x
          → (scaled v u r 1ℚ * w) * x ≡ w * scaled v u r x
  weights (isKeep _)    u r w x = cong (_* x) (ℚP.*-identityˡ w)
  weights (isWeigh _ e) u r w x =
    trans (cong (λ y → (y * w) * x) (ℚP.*-identityʳ (evalExpr u r e)))
      (trans (cong (_* x) (ℚP.*-comm (evalExpr u r e) w))
             (ℚP.*-assoc w (evalExpr u r e) x))
  weights (isArr _)     u r w x = cong (_* x) (ℚP.*-identityˡ w)

via-normalᶠ : (k : Step Γ Δ) .{z : Plain k} (a : Analysis Δ) (ctx : CutCtx Γ)
            → cutflow (via k a) ctx ≡ cutflow a (stepCtx k {z} ctx)
via-normalᶠ idˢ a (mkCutCtx r p w u b) =
  cong₂ (λ w′ b′ → cutflow a (mkCutCtx r p w′ u b′))
        (sym (ℚP.*-identityʳ w)) (sym (∧-identityʳ b))
via-normalᶠ (g ◅ k) {q} a (mkCutCtx r p w u b) =
  trans (cut-before v (via k a) r p w u b)
    (trans (via-normalᶠ k {proj₂ q} a
              (mkCutCtx (moved v u r) p (scaled v u r 1ℚ * w) u (b ∧ gate v u r)))
      (cong₂ (λ w′ b′ → cutflow a (mkCutCtx (after k {proj₂ q} u (moved v u r)) p w′ u b′))
             (weights v u r w (factor k {proj₂ q} u (moved v u r)))
             (∧-assoc b (gate v u r) (passes k {proj₂ q} u (moved v u r)))))
  where v = plainly g (proj₁ q)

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
cutSites-via idˢ     a p = refl
cutSites-via (g ◅ k) {q} a p =
  trans (cong (λ s → cutSites (foldl joinPath p s) (via k a)) (no-path (plainly g (proj₁ q))))
        (cutSites-via k {proj₂ q} a p)
  where
    no-path : ∀ {Γ Δ} {g : Gen Γ Δ} → Plainly g → pathᵍ g ≡ []
    no-path (isKeep _)    = refl
    no-path (isWeigh _ _) = refl
    no-path (isArr _)     = refl

------------------------------------------------------------------------
-- Law 3: independent steps commute
------------------------------------------------------------------------

-- A step of cuts and weights. It computes, so for a concrete step the proof is
-- found by itself.
private
  noArrow : {g : Gen Γ Δ} → Plainly g → Bool
  noArrow (isKeep _)    = true
  noArrow (isWeigh _ _) = true
  noArrow (isArr _)     = false

ArrowFreeGen : Gen Γ Δ → Set
ArrowFreeGen g = T (maybe′ noArrow false (plain? g))

private
  arrowFree⇒plainᵍ : (g : Gen Γ Δ) → ArrowFreeGen g → PlainGen g
  arrowFree⇒plainᵍ g x with plain? g
  ... | just _ = tt

  -- Such a generator reads the same row on both sides.
  unmoved : (g : Gen Γ Δ) (x : ArrowFreeGen g) → ∀ u r
          → _≡_ {A = Σ Schema Row}
                (Δ , moved (plainly g (arrowFree⇒plainᵍ g x)) u r) (Γ , r)
  unmoved g x u r with plain? g
  ... | just (isKeep _)    = refl
  ... | just (isWeigh _ _) = refl

ArrowFree : Step Γ Δ → Set
ArrowFree idˢ     = ⊤
ArrowFree (g ◅ k) = ArrowFreeGen g × ArrowFree k

ArrowFree-⨾ : (k : Step Γ Δ) (l : Step Δ Θ) → ArrowFree k → ArrowFree l → ArrowFree (k ⨾ l)
ArrowFree-⨾ idˢ     l p       q = q
ArrowFree-⨾ (g ◅ k) l (x , p) q = x , ArrowFree-⨾ k l p q

arrowFree⇒plain : (k : Step Γ Δ) → ArrowFree k → Plain k
arrowFree⇒plain idˢ     p       = tt
arrowFree⇒plain (g ◅ k) (x , p) = arrowFree⇒plainᵍ g x , arrowFree⇒plain k p

private
  same-row : (k : Step Γ Δ) (z : ArrowFree k) → ∀ u r
           → _≡_ {A = Σ Schema Row} (Δ , after k {arrowFree⇒plain k z} u r) (Γ , r)
  same-row idˢ     p       u r = refl
  same-row (g ◅ k) (x , p) u r = trans (same-row k p u _) (unmoved g x u r)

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
-- Pipelines
------------------------------------------------------------------------

-- What a pipeline records by itself.
recordedᶜ : Universe → Pipeline Γ Δ → W → Row Γ → List Record
recordedᶜ u k = meaning u (applyᶜ k empty)

private
  -- One generator over records and then a body: the two interleave by row,
  split-↭ : ∀ u (g : Gen Γ Δ) {a b c : Analysis Δ}
          → (∀ w r → meaning u a w r ↭ meaning u b w r ++ meaning u c w r)
          → ∀ w r → meaning u (act g a) w r ↭ meaning u (act g b) w r ++ meaning u (act g c) w r
  split-↭ u g {a} {b} {c} p w r =
    ↭-trans (↭-reflexive (meaning-act u g a w r))
      (↭-trans (concatMap-↭ (λ (v , x) → p (w · v) x) (gen u g r))
        (↭-trans (concatMap-++-↭ _ _ (gen u g r))
                 (↭-reflexive (sym (cong₂ _++_ (meaning-act u g b w r) (meaning-act u g c w r))))))

  -- and do not if there is at most one.
  one-row : ∀ {Γ Δ} (κ : Kind Γ Δ) → T (atMostOne κ) → ∀ u r m → GivesKind u r κ m → length m ≤ 1
  one-row (filters _) _ u r m (inj₁ refl)           = z≤n
  one-row (filters _) _ u r m (inj₂ (_ , _ , refl)) = s≤s z≤n
  one-row maps        _ u r m p                     = p

  concatMap-one : {A B : Set} (f g h : A → List B) → (∀ x → f x ≡ g x ++ h x)
                → (xs : List A) → length xs ≤ 1 → concatMap f xs ≡ concatMap g xs ++ concatMap h xs
  concatMap-one f g h p []          _        = refl
  concatMap-one f g h p (x ∷ [])    _        =
    trans (LP.++-identityʳ (f x))
          (trans (p x) (sym (cong₂ _++_ (LP.++-identityʳ (g x)) (LP.++-identityʳ (h x)))))
  concatMap-one f g h p (_ ∷ _ ∷ _) (s≤s ())

  split : ∀ u (g : Gen Γ Δ) → OnceGen g → {a b c : Analysis Δ}
        → (∀ w r → meaning u a w r ≡ meaning u b w r ++ meaning u c w r)
        → ∀ w r → meaning u (act g a) w r ≡ meaning u (act g b) w r ++ meaning u (act g c) w r
  split u g o {a} {b} {c} p w r =
    trans (meaning-act u g a w r)
      (trans (concatMap-one (λ (v , x) → meaning u a (w · v) x) (λ (v , x) → meaning u b (w · v) x)
                            (λ (v , x) → meaning u c (w · v) x) (λ (v , x) → p (w · v) x) (gen u g r)
                            (one-row (kindᵍ g) o u r (gen u g r) (gen-kind u g r)))
             (sym (cong₂ _++_ (meaning-act u g b w r) (meaning-act u g c w r))))

meaning-applyᶜ-↭
  : ∀ u (k : Pipeline Γ Δ) (a : Analysis Δ) → ∀ w r
  → meaning u (applyᶜ k a) w r ↭ recordedᶜ u k w r ++ meaning u (via (stepOf k) a) w r
meaning-applyᶜ-↭ u idᶜ a w r =
  ↭-reflexive (cong (_++ meaning u a w r) (sym (meaning-none u w r)))
meaning-applyᶜ-↭ u (genᶜ g k) a w r = split-↭ u g (meaning-applyᶜ-↭ u k a) w r
meaning-applyᶜ-↭ u (recordᶜ b k) a w r =
  ↭-trans (↭-reflexive (meaning-∥ u b (applyᶜ k a) w r))
    (↭-trans (++⁺ˡ (meaning u b w r) (meaning-applyᶜ-↭ u k a w r))
      (↭-reflexive
        (trans (sym (LP.++-assoc (meaning u b w r) (recordedᶜ u k w r) _))
               (cong (_++ meaning u (via (stepOf k) a) w r)
                     (sym (meaning-∥ u b (applyᶜ k empty) w r))))))

meaning-applyᶜ
  : ∀ u (k : Pipeline Γ Δ) {o : Once k} (a : Analysis Δ) → ∀ w r
  → meaning u (applyᶜ k a) w r ≡ recordedᶜ u k w r ++ meaning u (via (stepOf k) a) w r
meaning-applyᶜ u idᶜ a w r =
  cong (_++ meaning u a w r) (sym (meaning-none u w r))
meaning-applyᶜ u (genᶜ g k) {o , p} a w r = split u g o (meaning-applyᶜ u k {p} a) w r
meaning-applyᶜ u (recordᶜ b k) {p} a w r =
  trans (meaning-∥ u b (applyᶜ k a) w r)
    (trans (cong (meaning u b w r ++_) (meaning-applyᶜ u k {p} a w r))
      (trans (sym (LP.++-assoc (meaning u b w r) (recordedᶜ u k w r) _))
             (cong (_++ meaning u (via (stepOf k) a) w r)
                   (sym (meaning-∥ u b (applyᶜ k empty) w r)))))

-- A record records, then what follows records.
recorded-record
  : ∀ u (b : Analysis Γ) (k : Pipeline Γ Δ) → ∀ w r
  → recordedᶜ u (recordᶜ b k) w r ≡ meaning u b w r ++ recordedᶜ u k w r
recorded-record u b k w r = meaning-∥ u b (applyᶜ k empty) w r

recorded-count
  : ∀ u n (c : Expr Γ bool) (k : Pipeline Γ Δ) → ∀ w r
  → recordedᶜ u (countᶜ n c k) w r ≡ meaning u (tally n c) w r ++ recordedᶜ u k w r
recorded-count u n c = recorded-record u (tally n c)

-- Composition: what `k` records, and what `l` records after the step of `k`.
recorded-⨾-↭
  : ∀ u (k : Pipeline Γ Δ) (l : Pipeline Δ Θ) → ∀ w r
  → recordedᶜ u (k ⨾ᶜ l) w r
    ↭ recordedᶜ u k w r ++ meaning u (via (stepOf k) (applyᶜ l empty)) w r
recorded-⨾-↭ u k l w r =
  ↭-trans (↭-reflexive (cong (λ a → meaning u a w r) (applyᶜ-⨾ k l empty)))
          (meaning-applyᶜ-↭ u k (applyᶜ l empty) w r)

recorded-⨾
  : ∀ u (k : Pipeline Γ Δ) {o : Once k} (l : Pipeline Δ Θ) → ∀ w r
  → recordedᶜ u (k ⨾ᶜ l) w r
    ≡ recordedᶜ u k w r ++ meaning u (via (stepOf k) (applyᶜ l empty)) w r
recorded-⨾ u k {o} l w r =
  trans (cong (λ a → meaning u a w r) (applyᶜ-⨾ k l empty))
        (meaning-applyᶜ u k {o} (applyᶜ l empty) w r)

recorded-plain : ∀ u (k : Step Γ Δ) → ∀ w r → recordedᶜ u (plain k) w r ≡ []
recorded-plain u k w r =
  trans (cong (λ a → meaning u a w r) (applyᶜ-plain k empty))
    (trans (transport-exact u k empty w r)
      (trans (add-concatMap (meaning u empty) w (Functor.₁ (𝕄 u) k r))
        (trans (LP.concatMap-cong (λ (v , x) → meaning-none u (w · v) x) (Functor.₁ (𝕄 u) k r))
               (concatMap-[] (Functor.₁ (𝕄 u) k r)))))

------------------------------------------------------------------------
-- A conditional scale factor
------------------------------------------------------------------------

-- The pipeline step, which weighs by a choice and runs the body once, means what
-- `condSF` means, which runs the body in each arm: the same records in the same
-- order. It declares the rows of the body once, `condSF` twice.
meaning-condSF
  : ∀ u n (c : Expr Γ bool) s (t e : Expr Γ num) (body : Analysis Γ) → ∀ w r
  → meaning u (runPipeline (applyCondSFAs n c s t e) body) w r
    ≡ meaning u (condSFAs n c s t e body) w r
meaning-condSF u n c s t e body (p , w) r =
  trans (meaning-∥ u (tally n c) (withSF s (ite c t e) body) (p , w) r)
    (trans (cong (meaning u (tally n c) (p , w) r ++_) arms)
           (sym (meaning-∥ u (tally n c) _ (p , w) r)))
  where
    arm : Expr _ num → List Record
    arm x = meaning u body (p , w * evalExpr u r x) r

    one : ∀ b → meaning u body (p , w * (if b then evalExpr u r t else evalExpr u r e)) r
                ≡ (if b then arm t else []) ++ (if not b then arm e else [])
    one true  = sym (LP.++-identityʳ _)
    one false = refl

    either : ∀ (d : Expr _ bool) x → meaning u (guard d (withSF s x body)) (p , w) r
                                    ≡ (if evalExpr u r d then arm x else [])
    either d x =
      trans (meaning-keep u d (withSF s x body) (p , w) r)
            (cong (λ m → if evalExpr u r d then m else []) (meaning-weigh u s x body p w r))

    arms : meaning u (withSF s (ite c t e) body) (p , w) r
           ≡ meaning u (guard c (withSF s t body) ∥ guard (notB c) (withSF s e body)) (p , w) r
    arms =
      trans (meaning-weigh u s (ite c t e) body p w r)
        (trans (one (evalExpr u r c))
          (sym (trans (meaning-∥ u (guard c (withSF s t body)) _ (p , w) r)
                      (cong₂ _++_ (either c t) (either (notB c) e)))))

condSF-≋ : ∀ n (c : Expr Γ bool) s (t e : Expr Γ num) (body : Analysis Γ)
         → runPipeline (applyCondSFAs n c s t e) body ≋ condSFAs n c s t e body
condSF-≋ n c s t e body = exact λ (mkCtx r q w u) →
  trans (embeds (runPipeline (applyCondSFAs n c s t e) body) u [ q ] w r)
    (trans (cong (concatMap (fills u)) (meaning-condSF u n c s t e body ([ q ] , w) r))
           (sym (embeds (condSFAs n c s t e body) u [ q ] w r)))

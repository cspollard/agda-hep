{-# OPTIONS --without-K --safe #-}

-- What a flow (`HEP.DSL.Step`) means, and the laws of `docs/Language.md` that
-- need the meaning. Those of syntax are in `HEP.DSL.Step`.
--
-- A step means two things: the rows it passes on, `rows u k`, a map to weighted
-- lists of rows (`HEP.Semantics.Weighted`), and what it records, `recorded u k`.
--
--   * `rows-⨾`: composition of steps is composition of such maps, and `pass` is
--     the unit. A chain of generators of `HEP.Category.FreePresheaf` gives the
--     rows of the functor `𝕄` (`rows-chain`);
--   * for any step: `meaning-⨾`, what `k ⨾ a` records is what `k` records, and
--     what `a` records on the rows that `k` passes on, up to order. So composing
--     after a step keeps `≋` (`⨾-cong`);
--   * for a `Silent` step, which records nothing: the same as an equality
--     (`meaning-silent`). So steps with the same rows give the same fills
--     (`rows-≋`), and `k ⨾_` keeps `∅` and `∥` (`⨾-empty`, `⨾-∥`, `⨾-fuse`);
--   * for a `Plain` step (one path of cuts, weights and arrows): it passes on at
--     most one row (`rows-plain`), given by `passes`, `factor` and `after`, and
--     the cutflow of `k ⨾ a` is that of `a` in the context `stepCtx`
--     (`cutflow-plain`), which gives congruence, `∅` and `∥` for cutflows.
--     `cutSites-⨾`;
--   * two plain steps with the same effect are the `Same`. Each law of this form
--     is proved once, and gives the same rows (`same-rows`), the same fills
--     (`same-≋`) and the same cutflows (`same-≋ᶠ`). Two steps `Γ → Γ` with no
--     arrow commute (`⨾-comm`). An arrow commutes with a cut or a weight that
--     reads the same before and after it (`arr-where`, `arr-weigh`). Scaling a
--     column and cutting on it do not commute (`test/TransportTests.agda`). Cuts
--     fuse and weights multiply (`where-where`, `weigh-weigh`).
--
-- `meaning-condSF`: the conditional scale factor of `HEP.DSL.Surface` means
-- what `condSF` means.
--
-- Laws up to `≋`, the same fills in every context, say nothing of cutflows.
-- Those in `≋ᶠ`, the same cutflow in every context, need a plain step.
module HEP.Semantics.Step where

open import Algebra.Bundles using (CommutativeMonoid)
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_; not; T)
open import Data.Bool.Properties using (∧-assoc; ∧-comm; ∧-identityʳ)
open import Data.Empty using (⊥; ⊥-elim-irr)
open import Data.Maybe.Base using (just; nothing; maybe′)
open import Data.List.Base using (List; []; _∷_; [_]; _++_; map; concatMap; foldl)
import Data.List.Properties as LP
open import Data.List.Relation.Binary.Permutation.Propositional
  using (_↭_; ↭-reflexive; ↭-sym; ↭-trans)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties
  using (++⁺; ++-commutativeMonoid)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Product.Properties using (,-injectiveʳ-≡)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Rational.Base using (ℚ; 1ℚ; _*_)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
open import Data.Unit.Base using (⊤; tt)
open import Axiom.UniquenessOfIdentityProofs using (module Decidable⇒UIP)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)

open import Categories.Functor.Core using (Functor)

open import HEP.Category.FreePresheaf using (module Free)
open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Generators
open import HEP.DSL.Step
open import HEP.DSL.Surface using (runPipeline; applyCondSFAs)
open import HEP.DSL.Arrow using (_⇒_)
open import HEP.DSL.Point using (Point)
open import HEP.Backend.Eval
open import HEP.Backend.Cutflow
open import HEP.Category.Bag
  using (M; _>>=_; concatMap-[]; concatMap⁺; concatMap-++-↭; concatMap-cong-↭)
open import HEP.Semantics
open import HEP.Semantics.Cutflow
open import HEP.Semantics.Arrow
open import HEP.Semantics.Weighted
open import HEP.Semantics.Generators
open import HEP.Semantics.Meaning
open import HEP.Semantics.Observe using (module Output)
open import HEP.Semantics.Meaning.Eval hiding (at)
open import HEP.Semantics.Core using () renaming (rows to counts)

open FreeAnalyses using (_⇒ˢ_)

private
  open module Generic {L : Schema → Set} = Free Gens L using (leaf; act)
  variable
    Γ Δ Θ : Schema

  open import Algebra.Properties.CommutativeSemigroup
    (CommutativeMonoid.commutativeSemigroup (++-commutativeMonoid {A = Record}))
    using (interchange)

------------------------------------------------------------------------
-- What a step passes on, and what it records
------------------------------------------------------------------------

rows : Point → Step Γ Δ → Row Γ → Weighted (Row Δ)
rows u empty           r = []
rows u (a ∥ b)         r = rows u a r ++ rows u b r
rows u (leaf (inj₁ _)) r = []
rows u pass            r = [ 𝟏 , r ]
rows u (act g k)       r = extend (rows u k) (gen u g r)

recorded : Point → Step Γ Δ → W → Row Γ → List Record
recorded u k = meaning u (k ⨾ empty)

-- Rows compose as the steps do.
rows-⨾ : ∀ u (k : Step Γ Δ) (l : Step Δ Θ) r → rows u (k ⨾ l) r ≡ extend (rows u l) (rows u k r)
rows-⨾ u empty           l r = refl
rows-⨾ u (a ∥ b)         l r =
  trans (cong₂ _++_ (rows-⨾ u a l r) (rows-⨾ u b l r))
        (sym (LP.concatMap-++ _ (rows u a r) (rows u b r)))
rows-⨾ u (leaf (inj₁ _)) l r = refl
rows-⨾ u pass            l r = sym (extend-one (rows u l) r)
rows-⨾ u (act g k)       l r =
  trans (LP.concatMap-cong (λ (v , x) → cong (stamp v) (rows-⨾ u k l x)) (gen u g r))
        (extend-extend (rows u k) (rows u l) (gen u g r))

-- A chain passes on what `𝕄` gives.
rows-chain : ∀ u (k : Γ ⇒ˢ Δ) r → rows u (chain k) r ≡ Functor.₁ (𝕄 u) k r
rows-chain u ε       r = refl
rows-chain u (g ◅ k) r =
  trans (LP.concatMap-cong (λ (v , x) → cong (stamp v) (rows-chain u k x)) (gen u g r))
        (sym (𝕄-◅ u g k r))

------------------------------------------------------------------------
-- What a step followed by an analysis records
------------------------------------------------------------------------

private
  add-++ : (o : W → Row Γ → List Record) → ∀ w m n
         → Output.add Bag o w (m ++ n) ≡ Output.add Bag o w m ++ Output.add Bag o w n
  add-++ o w m n =
    trans (add-concatMap o w (m ++ n))
      (trans (LP.concatMap-++ _ m n)
             (sym (cong₂ _++_ (add-concatMap o w m) (add-concatMap o w n))))

  -- The second part of a generator's action, gathered.
  add-gen : (o : W → Row Δ → List Record) (f : Row Γ → Weighted (Row Δ)) → ∀ w m
          → concatMap (λ (v , x) → Output.add Bag o (w · v) (f x)) m
            ≡ Output.add Bag o w (extend f m)
  add-gen o f w m =
    sym (trans (add-extend-exact o f w m) (add-concatMap _ w m))

-- The records of `k`, and those of `a` on every row that `k` passes on.
meaning-⨾ : ∀ u (k : Step Γ Δ) (a : Analysis Δ) → ∀ w r
          → meaning u (k ⨾ a) w r
            ↭ recorded u k w r ++ Output.add Bag (meaning u a) w (rows u k r)
meaning-⨾ u empty a w r =
  ↭-reflexive (trans (meaning-none u w r) (sym (trans (LP.++-identityʳ _) (meaning-none u w r))))
meaning-⨾ u (k ∥ l) a w r =
  ↭-trans (↭-reflexive (meaning-∥ u (k ⨾ a) (l ⨾ a) w r))
    (↭-trans (++⁺ (meaning-⨾ u k a w r) (meaning-⨾ u l a w r))
      (↭-trans (interchange (recorded u k w r) _ (recorded u l w r) _)
        (↭-reflexive (sym (cong₂ _++_ (meaning-∥ u (k ⨾ empty) (l ⨾ empty) w r)
                                      (add-++ (meaning u a) w (rows u k r) (rows u l r)))))))
meaning-⨾ u (leaf (inj₁ _)) a w r = ↭-reflexive (sym (LP.++-identityʳ _))
meaning-⨾ u pass a w r =
  ↭-reflexive (sym (cong₂ _++_ (meaning-none u w r) (add-𝟏 (meaning u a) w r)))
meaning-⨾ u (act g k) a w r =
  ↭-trans (↭-reflexive (meaning-act u g (k ⨾ a) w r))
    (↭-trans (concatMap-cong-↭ (λ (v , x) → meaning-⨾ u k a (w · v) x) (gen u g r))
      (↭-trans (concatMap-++-↭ _ _ (gen u g r))
        (↭-reflexive (cong₂ _++_ (sym (meaning-act u g (k ⨾ empty) w r))
                                 (add-gen (meaning u a) (rows u k) w (gen u g r))))))

-- With nothing recorded on the way, order and all.
meaning-silent : ∀ u (k : Step Γ Δ) {z : Silent k} (a : Analysis Δ) → ∀ w r
               → meaning u (k ⨾ a) w r ≡ Output.add Bag (meaning u a) w (rows u k r)
meaning-silent u empty a w r = meaning-none u w r
meaning-silent u (k ∥ l) {x , y} a w r =
  trans (meaning-∥ u (k ⨾ a) (l ⨾ a) w r)
    (trans (cong₂ _++_ (meaning-silent u k {x} a w r) (meaning-silent u l {y} a w r))
           (sym (add-++ (meaning u a) w (rows u k r) (rows u l r))))
meaning-silent u pass a w r = sym (add-𝟏 (meaning u a) w r)
meaning-silent u (act g k) {z} a w r =
  trans (meaning-act u g (k ⨾ a) w r)
    (trans (LP.concatMap-cong (λ (v , x) → meaning-silent u k {z} a (w · v) x) (gen u g r))
           (add-gen (meaning u a) (rows u k) w (gen u g r)))

recorded-silent : ∀ u (k : Step Γ Δ) {z : Silent k} → ∀ w r → recorded u k w r ≡ []
recorded-silent u k {z} w r =
  trans (meaning-silent u k {z} empty w r)
    (trans (add-concatMap (meaning u empty) w (rows u k r))
      (trans (LP.concatMap-cong (λ (v , x) → meaning-none u (w · v) x) (rows u k r))
             (concatMap-[] (rows u k r))))

-- What is recorded beside the way is recorded once, before what follows.
recorded-aside : ∀ u (a : Analysis Γ) (k : Step Γ Δ) → ∀ w r
               → recorded u (aside a ∥ k) w r ≡ meaning u a w r ++ recorded u k w r
recorded-aside u a k w r =
  trans (meaning-∥ u (aside a ⨾ empty) (k ⨾ empty) w r)
        (cong (λ b → meaning u b w r ++ recorded u k w r) (aside-⨾ a empty))

-- Composition: what `k` records, and what `l` records on the rows of `k`.
recorded-⨾ : ∀ u (k : Step Γ Δ) (l : Step Δ Θ) → ∀ w r
           → recorded u (k ⨾ l) w r
             ↭ recorded u k w r ++ Output.add Bag (recorded u l) w (rows u k r)
recorded-⨾ u k l w r =
  ↭-trans (↭-reflexive (cong (λ a → meaning u a w r) (⨾-assoc k l empty)))
          (meaning-⨾ u k (l ⨾ empty) w r)

------------------------------------------------------------------------
-- Fills
------------------------------------------------------------------------

-- The fills of `a` on a list of rows, in a context. The paths of the rows are
-- added to the channel path.
private
  fillsOn : Analysis Δ → EvalCtx Γ → Weighted (Row Δ) → List FillRecord
  fillsOn a ctx = concatMap λ ((p , w) , r) →
    ⟦ a ⟧ (mkCtx r (foldl joinPath (ctxPath ctx) p) (ctxWeight ctx * w) (ctxVar ctx))

  fillsOn-add : (a : Analysis Δ) (ctx : EvalCtx Γ) → ∀ m
              → concatMap (fills (ctxVar ctx))
                  (Output.add Bag (meaning (ctxVar ctx) a) ([ ctxPath ctx ] , ctxWeight ctx) m)
                ≡ fillsOn a ctx m
  fillsOn-add a (mkCtx r q w u) m =
    trans (cong (concatMap (fills u)) (add-concatMap (meaning u a) ([ q ] , w) m))
      (trans (concatMap² (fills u) _ m)
             (LP.concatMap-cong (λ ((p , v) , x) → sym (embeds a u (q ∷ p) (w * v) x)) m))

fills-⨾ : (k : Step Γ Δ) (a : Analysis Δ) (ctx : EvalCtx Γ)
        → ⟦ k ⨾ a ⟧ ctx
          ↭ ⟦ k ⨾ empty ⟧ ctx ++ fillsOn a ctx (rows (ctxVar ctx) k (ctxRow ctx))
fills-⨾ k a ctx@(mkCtx r q w u) =
  ↭-trans (↭-reflexive (embeds (k ⨾ a) u [ q ] w r))
    (↭-trans (concatMap⁺ (fills u) (meaning-⨾ u k a ([ q ] , w) r))
      (↭-reflexive
        (trans (LP.concatMap-++ (fills u) (recorded u k ([ q ] , w) r) _)
               (cong₂ _++_ (sym (embeds (k ⨾ empty) u [ q ] w r))
                           (fillsOn-add a ctx (rows u k r))))))

fills-silent : (k : Step Γ Δ) {z : Silent k} (a : Analysis Δ) (ctx : EvalCtx Γ)
             → ⟦ k ⨾ a ⟧ ctx ≡ fillsOn a ctx (rows (ctxVar ctx) k (ctxRow ctx))
fills-silent k {z} a ctx@(mkCtx r q w u) =
  trans (embeds (k ⨾ a) u [ q ] w r)
    (trans (cong (concatMap (fills u)) (meaning-silent u k {z} a ([ q ] , w) r))
           (fillsOn-add a ctx (rows u k r)))

-- Steps with the same rows have the same fills.
rows-≋ : (k l : Step Γ Δ) {x : Silent k} {y : Silent l} → (∀ u r → rows u k r ≡ rows u l r)
       → (a : Analysis Δ) → (k ⨾ a) ≋ (l ⨾ a)
rows-≋ k l {x} {y} same a = exact λ ctx →
  trans (fills-silent k {x} a ctx)
    (trans (cong (fillsOn a ctx) (same (ctxVar ctx) (ctxRow ctx)))
           (sym (fills-silent l {y} a ctx)))

-- Equivalence is kept, whatever the step records.
⨾-cong : (k : Step Γ Δ) {a b : Analysis Δ} → a ≋ b → (k ⨾ a) ≋ (k ⨾ b)
⨾-cong k {a} {b} p = mk≋ λ ctx →
  ↭-trans (fills-⨾ k a ctx)
    (↭-trans (++⁺ (↭-reflexive refl)
                  (concatMap-cong-↭ (λ _ → at p _) (rows (ctxVar ctx) k (ctxRow ctx))))
             (↭-sym (fills-⨾ k b ctx)))

⨾-empty : (k : Step Γ Δ) {z : Silent k} → (k ⨾ empty) ≋ empty
⨾-empty k {z} = exact λ ctx →
  trans (fills-silent k {z} empty ctx) (concatMap-[] (rows (ctxVar ctx) k (ctxRow ctx)))

⨾-∥ : (k : Step Γ Δ) {z : Silent k} {a b : Analysis Δ} → (k ⨾ (a ∥ b)) ≋ (k ⨾ a ∥ k ⨾ b)
⨾-∥ k {z} {a} {b} = mk≋ λ ctx →
  ↭-trans (↭-reflexive (fills-silent k {z} (a ∥ b) ctx))
    (↭-trans (concatMap-++-↭ _ _ (rows (ctxVar ctx) k (ctxRow ctx)))
             (↭-reflexive (sym (cong₂ _++_ (fills-silent k {z} a ctx) (fills-silent k {z} b ctx)))))

-- One loop, not two.
⨾-fuse : (k : Step Γ Δ) {z : Silent k} {a b : Analysis Δ} → (k ⨾ a ∥ k ⨾ b) ≋ (k ⨾ (a ∥ b))
⨾-fuse k {z} = ≋-sym (⨾-∥ k {z})

------------------------------------------------------------------------
-- Weights alone
------------------------------------------------------------------------

-- The rows a step passes on, and their weights, without the channel paths.
private
  strip : {A : Set} → Weighted A → M A
  strip = map λ ((_ , w) , x) → w , x

  strip-extend : {A B : Set} (f : A → Weighted B) (m : Weighted A)
               → strip (extend f m) ≡ (strip m >>= λ x → strip (f x))
  strip-extend f []                  = refl
  strip-extend f (((p , v) , x) ∷ m) =
    trans (LP.map-++ _ (stamp (p , v) (f x)) (extend f m))
          (cong₂ _++_ (trans (sym (LP.map-∘ (f x))) (LP.map-∘ (f x))) (strip-extend f m))

stepM : Step Γ Δ → Point → Row Γ → M (Row Δ)
stepM k u r = strip (rows u k r)

step-⨾ : (k : Step Γ Δ) (l : Step Δ Θ) → ∀ u r
       → stepM (k ⨾ l) u r ≡ (stepM k u r >>= stepM l u)
step-⨾ k l u r = trans (cong strip (rows-⨾ u k l r)) (strip-extend (rows u l) (rows u k r))

------------------------------------------------------------------------
-- A plain step passes or fails an event, and gives it a factor
------------------------------------------------------------------------

-- What one plain generator does to a row: whether it keeps it, what it does to
-- a weight, and what comes after reads.
gate : {g : Gen Γ Δ} → Plainly g → Point → Row Γ → Bool
gate (isKeep c)    u r = evalExpr u r c
gate (isWeigh _ _) u r = true
gate (isArr _)     u r = true

scaled : {g : Gen Γ Δ} → Plainly g → Point → Row Γ → ℚ → ℚ
scaled (isKeep _)    u r x = x
scaled (isWeigh _ w) u r x = evalExpr u r w * x
scaled (isArr _)     u r x = x

moved : {g : Gen Γ Δ} → Plainly g → Point → Row Γ → Row Δ
moved (isKeep _)    u r = r
moved (isWeigh _ _) u r = r
moved (isArr f)     u r = ⟦ f ⟧⇒ u r

passes : (k : Step Γ Δ) .{_ : Plain k} → Point → Row Γ → Bool
passes empty           {p} u r = ⊥-elim-irr p
passes (_ ∥ _)         {p} u r = ⊥-elim-irr p
passes (leaf (inj₁ _)) {p} u r = ⊥-elim-irr p
passes pass                u r = true
passes (act g k)       {p} u r =
  gate (plainly g (proj₁ p)) u r ∧ passes k {proj₂ p} u (moved (plainly g (proj₁ p)) u r)

factor : (k : Step Γ Δ) .{_ : Plain k} → Point → Row Γ → ℚ
factor empty           {p} u r = ⊥-elim-irr p
factor (_ ∥ _)         {p} u r = ⊥-elim-irr p
factor (leaf (inj₁ _)) {p} u r = ⊥-elim-irr p
factor pass                u r = 1ℚ
factor (act g k)       {p} u r =
  scaled (plainly g (proj₁ p)) u r (factor k {proj₂ p} u (moved (plainly g (proj₁ p)) u r))

-- The row that what comes after reads.
after : (k : Step Γ Δ) .{_ : Plain k} → Point → Row Γ → Row Δ
after empty           {p} u r = ⊥-elim-irr p
after (_ ∥ _)         {p} u r = ⊥-elim-irr p
after (leaf (inj₁ _)) {p} u r = ⊥-elim-irr p
after pass                u r = r
after (act g k)       {p} u r = after k {proj₂ p} u (moved (plainly g (proj₁ p)) u r)

private
  -- One plain generator before a step whose rows are known.
  rows-before
    : {g : Gen Γ Δ} (v : Plainly g) (k : Step Δ Θ) → ∀ u r {b x r′}
    → rows u k (moved v u r) ≡ (if b then [ ([] , x) , r′ ] else [])
    → rows u (act g k) r
      ≡ (if gate v u r ∧ b then [ ([] , scaled v u r x) , r′ ] else [])
  rows-before (isKeep c) k u r {b} {x} {r′} ih = either (evalExpr u r c)
    where
      either : ∀ q → extend (rows u k) (if q then [ 𝟏 , r ] else [])
                     ≡ (if q ∧ b then [ ([] , x) , r′ ] else [])
      either true  = trans (extend-one (rows u k) r) ih
      either false = refl
  rows-before (isWeigh s w) k u r {b} {x} {r′} ih =
    trans (LP.++-identityʳ _) (trans (cong (stamp ([] , evalExpr u r w)) ih) (either b))
    where
      either : ∀ q → stamp ([] , evalExpr u r w) (if q then [ ([] , x) , r′ ] else [])
                     ≡ (if q then [ ([] , evalExpr u r w * x) , r′ ] else [])
      either true  = refl
      either false = refl
  rows-before (isArr f) k u r ih = trans (extend-one (rows u k) (⟦ f ⟧⇒ u r)) ih

-- What a plain step passes on.
rows-plain : (k : Step Γ Δ) .{z : Plain k} → ∀ u r
           → rows u k r
             ≡ (if passes k {z} u r then [ ([] , factor k {z} u r) , after k {z} u r ] else [])
rows-plain empty           {p} u r = ⊥-elim-irr p
rows-plain (_ ∥ _)         {p} u r = ⊥-elim-irr p
rows-plain (leaf (inj₁ _)) {p} u r = ⊥-elim-irr p
rows-plain pass                u r = refl
rows-plain (act g k)       {p} u r =
  rows-before (plainly g (proj₁ p)) k u r
              (rows-plain k {proj₂ p} u (moved (plainly g (proj₁ p)) u r))

fills-plain : (k : Step Γ Δ) .{z : Plain k} (a : Analysis Δ) (ctx : EvalCtx Γ)
            → ⟦ k ⨾ a ⟧ ctx
              ≡ (if passes k {z} (ctxVar ctx) (ctxRow ctx)
                 then ⟦ a ⟧ (mkCtx (after k {z} (ctxVar ctx) (ctxRow ctx)) (ctxPath ctx)
                                   (ctxWeight ctx * factor k {z} (ctxVar ctx) (ctxRow ctx))
                                   (ctxVar ctx))
                 else [])
fills-plain k {q} a ctx =
  trans (fills-silent k {plain⇒silent k q} a ctx)
    (trans (cong (fillsOn a ctx) (rows-plain k {q} (ctxVar ctx) (ctxRow ctx)))
           (either (passes k {q} (ctxVar ctx) (ctxRow ctx))))
  where
    f = λ ((p , w) , r) →
          ⟦ a ⟧ (mkCtx r (foldl joinPath (ctxPath ctx) p) (ctxWeight ctx * w) (ctxVar ctx))

    either : ∀ b {x} → concatMap f (if b then [ x ] else []) ≡ (if b then f x else [])
    either true  = LP.++-identityʳ _
    either false = refl

-- The same, over the bag `stepM` gives.
fills-stepM : (k : Step Γ Δ) .{_ : Plain k} (a : Analysis Δ) (ctx : EvalCtx Γ)
            → ⟦ k ⨾ a ⟧ ctx
              ≡ concatMap (λ (w , r) →
                  ⟦ a ⟧ (mkCtx r (ctxPath ctx) (ctxWeight ctx * w) (ctxVar ctx)))
                  (stepM k (ctxVar ctx) (ctxRow ctx))
fills-stepM k {q} a ctx =
  trans (fills-plain k {q} a ctx)
    (trans (either (passes k {q} (ctxVar ctx) (ctxRow ctx)))
           (cong (λ m → concatMap f (strip m))
                 (sym (rows-plain k {q} (ctxVar ctx) (ctxRow ctx)))))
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
passes-after empty           l {p} u r = ⊥-elim-irr p
passes-after (_ ∥ _)         l {p} u r = ⊥-elim-irr p
passes-after (leaf (inj₁ _)) l {p} u r = ⊥-elim-irr p
passes-after pass            l     u r = refl
passes-after (act g k)       l {p} {q} u r =
  trans (cong (gate (plainly g (proj₁ p)) u r ∧_)
              (passes-after k l {proj₂ p} {q} u (moved (plainly g (proj₁ p)) u r)))
        (gate-after (plainly g (proj₁ p)) u r _ _)

factor-after : (k : Step Γ Δ) (l : Step Δ Θ) .{p : Plain k} .{q : Plain l} → ∀ u r
             → factor (k ⨾ l) {Plain-⨾ k l p q} u r
               ≡ factor k {p} u r * factor l {q} u (after k {p} u r)
factor-after empty           l {p} u r = ⊥-elim-irr p
factor-after (_ ∥ _)         l {p} u r = ⊥-elim-irr p
factor-after (leaf (inj₁ _)) l {p} u r = ⊥-elim-irr p
factor-after pass            l     u r = sym (ℚP.*-identityˡ _)
factor-after (act g k)       l {p} {q} u r =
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

same-rows : (k l : Step Γ Δ) .{p : Plain k} .{q : Plain l} → Same k l {p} {q}
          → ∀ u r → rows u k r ≡ rows u l r
same-rows k l {p} {q} s u r =
  trans (rows-plain k {p} u r)
    (trans (cong₂ (λ b (x : W × Row _) → if b then [ x ] else [])
                  (same-passes s u r)
                  (cong₂ (λ f r′ → ([] , f) , r′) (same-factor s u r) (same-after s u r)))
           (sym (rows-plain l {q} u r)))

same-≋ : (k l : Step Γ Δ) .{p : Plain k} .{q : Plain l} → Same k l {p} {q}
       → (a : Analysis Δ) → (k ⨾ a) ≋ (l ⨾ a)
same-≋ k l {p} {q} s =
  rows-≋ k l {plain⇒silent k p} {plain⇒silent l q} (same-rows k l {p} {q} s)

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

cutflow-plain : (k : Step Γ Δ) .{z : Plain k} (a : Analysis Δ) (ctx : CutCtx Γ)
              → cutflow (k ⨾ a) ctx ≡ cutflow a (stepCtx k {z} ctx)
cutflow-plain empty           {p} a ctx = ⊥-elim-irr p
cutflow-plain (_ ∥ _)         {p} a ctx = ⊥-elim-irr p
cutflow-plain (leaf (inj₁ _)) {p} a ctx = ⊥-elim-irr p
cutflow-plain pass a (mkCutCtx r p w u b) =
  cong₂ (λ w′ b′ → cutflow a (mkCutCtx r p w′ u b′))
        (sym (ℚP.*-identityʳ w)) (sym (∧-identityʳ b))
cutflow-plain (act g k) {q} a (mkCutCtx r p w u b) =
  trans (cut-before v (k ⨾ a) r p w u b)
    (trans (cutflow-plain k {proj₂ q} a
              (mkCutCtx (moved v u r) p (scaled v u r 1ℚ * w) u (b ∧ gate v u r)))
      (cong₂ (λ w′ b′ → cutflow a (mkCutCtx (after k {proj₂ q} u (moved v u r)) p w′ u b′))
             (weights v u r w (factor k {proj₂ q} u (moved v u r)))
             (∧-assoc b (gate v u r) (passes k {proj₂ q} u (moved v u r)))))
  where v = plainly g (proj₁ q)

same-≋ᶠ : (k l : Step Γ Δ) .{p : Plain k} .{q : Plain l} → Same k l {p} {q}
        → (a : Analysis Δ) → (k ⨾ a) ≋ᶠ (l ⨾ a)
same-≋ᶠ k l {p} {q} s a = mk≋ᶠ λ ctx@(mkCutCtx r path w u b) →
  trans (cutflow-plain k {p} a ctx)
    (trans (cong₂ (λ (x : Row _ × ℚ) c → cutflow a (mkCutCtx (proj₁ x) path (w * proj₂ x) u (b ∧ c)))
                  (cong₂ _,_ (same-after s u r) (same-factor s u r))
                  (same-passes s u r))
           (sym (cutflow-plain l {q} a ctx)))

-- Equivalence of cutflows is kept: the same rows in the same order.
⨾-congᶠ : (k : Step Γ Δ) .{_ : Plain k} {a b : Analysis Δ} → a ≋ᶠ b → (k ⨾ a) ≋ᶠ (k ⨾ b)
⨾-congᶠ k {q} {a} {b} p = mk≋ᶠ λ ctx →
  trans (cutflow-plain k {q} a ctx)
    (trans (rows-at p (stepCtx k {q} ctx)) (sym (cutflow-plain k {q} b ctx)))

-- Analyses whose counts are equal, whatever the rows are called, have equal
-- counts after the step.
⨾-cong-counts : (k : Step Γ Δ) .{z : Plain k} {a b : Analysis Δ}
              → (∀ ctx → counts (cutflow a ctx) ≡ counts (cutflow b ctx))
              → ∀ ctx → counts (cutflow (k ⨾ a) ctx) ≡ counts (cutflow (k ⨾ b) ctx)
⨾-cong-counts k {q} {a} {b} p ctx =
  trans (cong counts (cutflow-plain k {q} a ctx))
    (trans (p (stepCtx k {q} ctx)) (sym (cong counts (cutflow-plain k {q} b ctx))))

⨾-emptyᶠ : (k : Step Γ Δ) .{_ : Plain k} → (k ⨾ empty) ≋ᶠ empty
⨾-emptyᶠ k {q} = mk≋ᶠ (cutflow-plain k {q} empty)

⨾-∥ᶠ : (k : Step Γ Δ) .{_ : Plain k} {a b : Analysis Δ}
     → (k ⨾ (a ∥ b)) ≋ᶠ (k ⨾ a ∥ k ⨾ b)
⨾-∥ᶠ k {q} {a} {b} = mk≋ᶠ λ ctx →
  trans (cutflow-plain k {q} (a ∥ b) ctx)
        (sym (cong₂ _++_ (cutflow-plain k {q} a ctx) (cutflow-plain k {q} b ctx)))

⨾-fuseᶠ : (k : Step Γ Δ) .{_ : Plain k} {a b : Analysis Δ}
        → (k ⨾ a ∥ k ⨾ b) ≋ᶠ (k ⨾ (a ∥ b))
⨾-fuseᶠ k {q} = ≋ᶠ-sym (⨾-∥ᶠ k {q})

-- A plain step adds no cut sites and renames none, so kernels keep the rows of
-- `a`.
cutSites-⨾ : (k : Step Γ Δ) .{_ : Plain k} (a : Analysis Δ)
           → ∀ p → cutSites p (k ⨾ a) ≡ cutSites p a
cutSites-⨾ empty           {q} a p = ⊥-elim-irr q
cutSites-⨾ (_ ∥ _)         {q} a p = ⊥-elim-irr q
cutSites-⨾ (leaf (inj₁ _)) {q} a p = ⊥-elim-irr q
cutSites-⨾ pass                a p = refl
cutSites-⨾ (act g k)       {q} a p =
  trans (cong (λ s → cutSites (foldl joinPath p s) (k ⨾ a)) (no-path (plainly g (proj₁ q))))
        (cutSites-⨾ k {proj₂ q} a p)
  where
    no-path : ∀ {Γ Δ} {g : Gen Γ Δ} → Plainly g → pathᵍ g ≡ []
    no-path (isKeep _)    = refl
    no-path (isWeigh _ _) = refl
    no-path (isArr _)     = refl

------------------------------------------------------------------------
-- Independent steps commute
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
ArrowFree empty           = ⊥
ArrowFree (_ ∥ _)         = ⊥
ArrowFree (leaf (inj₁ _)) = ⊥
ArrowFree pass            = ⊤
ArrowFree (act g k)       = ArrowFreeGen g × ArrowFree k

ArrowFree-⨾ : (k : Step Γ Δ) (l : Step Δ Θ) → ArrowFree k → ArrowFree l → ArrowFree (k ⨾ l)
ArrowFree-⨾ empty           l () q
ArrowFree-⨾ (_ ∥ _)         l () q
ArrowFree-⨾ (leaf (inj₁ _)) l () q
ArrowFree-⨾ pass            l p       q = q
ArrowFree-⨾ (act g k)       l (x , p) q = x , ArrowFree-⨾ k l p q

arrowFree⇒plain : (k : Step Γ Δ) → ArrowFree k → Plain k
arrowFree⇒plain empty           ()
arrowFree⇒plain (_ ∥ _)         ()
arrowFree⇒plain (leaf (inj₁ _)) ()
arrowFree⇒plain pass            p       = tt
arrowFree⇒plain (act g k)       (x , p) = arrowFree⇒plainᵍ g x , arrowFree⇒plain k p

private
  same-row : (k : Step Γ Δ) (z : ArrowFree k) → ∀ u r
           → _≡_ {A = Σ Schema Row} (Δ , after k {arrowFree⇒plain k z} u r) (Γ , r)
  same-row empty           ()
  same-row (_ ∥ _)         ()
  same-row (leaf (inj₁ _)) ()
  same-row pass            p       u r = refl
  same-row (act g k)       (x , p) u r = trans (same-row k p u _) (unmoved g x u r)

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

⨾-comm : (k l : Step Γ Γ) {x : ArrowFree k} {y : ArrowFree l} (a : Analysis Γ)
         → ((k ⨾ l) ⨾ a) ≋ ((l ⨾ k) ⨾ a)
⨾-comm k l {x} {y} =
  same-≋ (k ⨾ l) (l ⨾ k)
         {arrowFree⇒plain (k ⨾ l) (ArrowFree-⨾ k l x y)}
         {arrowFree⇒plain (l ⨾ k) (ArrowFree-⨾ l k y x)}
         (comm k l x y)

⨾-commᶠ : (k l : Step Γ Γ) {x : ArrowFree k} {y : ArrowFree l} (a : Analysis Γ)
          → ((k ⨾ l) ⨾ a) ≋ᶠ ((l ⨾ k) ⨾ a)
⨾-commᶠ k l {x} {y} =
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
          → (a : Analysis Δ) → ((arrˢ f ⨾ whereˢ c) ⨾ a) ≋ ((whereˢ c′ ⨾ arrˢ f) ⨾ a)
arr-where f c c′ q =
  same-≋ (arrˢ f ⨾ whereˢ c) (whereˢ c′ ⨾ arrˢ f) (arr-where-same f c c′ q)

arr-whereᶠ : (f : Γ ⇒ Δ) (c : Expr Δ bool) (c′ : Expr Γ bool)
           → (∀ u r → evalExpr u r c′ ≡ evalExpr u (⟦ f ⟧⇒ u r) c)
           → (a : Analysis Δ) → ((arrˢ f ⨾ whereˢ c) ⨾ a) ≋ᶠ ((whereˢ c′ ⨾ arrˢ f) ⨾ a)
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
          → (a : Analysis Δ) → ((arrˢ f ⨾ weighˢ s w) ⨾ a) ≋ ((weighˢ s w′ ⨾ arrˢ f) ⨾ a)
arr-weigh s f w w′ q =
  same-≋ (arrˢ f ⨾ weighˢ s w) (weighˢ s w′ ⨾ arrˢ f) (arr-weigh-same s f w w′ q)

arr-weighᶠ : ∀ s (f : Γ ⇒ Δ) (w : Expr Δ num) (w′ : Expr Γ num)
           → (∀ u r → evalExpr u r w′ ≡ evalExpr u (⟦ f ⟧⇒ u r) w)
           → (a : Analysis Δ) → ((arrˢ f ⨾ weighˢ s w) ⨾ a) ≋ᶠ ((weighˢ s w′ ⨾ arrˢ f) ⨾ a)
arr-weighᶠ s f w w′ q =
  same-≋ᶠ (arrˢ f ⨾ weighˢ s w) (weighˢ s w′ ⨾ arrˢ f) (arr-weigh-same s f w w′ q)

------------------------------------------------------------------------
-- Cuts in sequence, and weights
------------------------------------------------------------------------

where-where-same : (p q : Expr Γ bool) → Same (whereˢ p ⨾ whereˢ q) (whereˢ (andB p q))
where-where-same p q =
  same (λ u r → sym (∧-assoc (evalExpr u r p) (evalExpr u r q) true))
       (λ _ _ → refl) (λ _ _ → refl)

where-where : (p q : Expr Γ bool) (a : Analysis Γ)
            → ((whereˢ p ⨾ whereˢ q) ⨾ a) ≋ ((whereˢ (andB p q)) ⨾ a)
where-where p q = same-≋ (whereˢ p ⨾ whereˢ q) (whereˢ (andB p q)) (where-where-same p q)

where-whereᶠ : (p q : Expr Γ bool) (a : Analysis Γ)
             → ((whereˢ p ⨾ whereˢ q) ⨾ a) ≋ᶠ ((whereˢ (andB p q)) ⨾ a)
where-whereᶠ p q = same-≋ᶠ (whereˢ p ⨾ whereˢ q) (whereˢ (andB p q)) (where-where-same p q)

-- Two weights are their product, in any slot `t`: fills do not see slots. A
-- slot is a fact about the syntax, not the meaning
-- (`docs/Language.md`), and the merged step has one slot where there were two, so checks
-- on slots see a different analysis.
weigh-weigh-same : ∀ s s′ t (v w : Expr Γ num)
                 → Same (weighˢ s v ⨾ weighˢ s′ w) (weighˢ t (mul v w))
weigh-weigh-same s s′ t v w =
  same (λ _ _ → refl)
       (λ u r → sym (ℚP.*-assoc (evalExpr u r v) (evalExpr u r w) 1ℚ))
       (λ _ _ → refl)

weigh-weigh : ∀ s s′ t (v w : Expr Γ num) (a : Analysis Γ)
            → ((weighˢ s v ⨾ weighˢ s′ w) ⨾ a) ≋ ((weighˢ t (mul v w)) ⨾ a)
weigh-weigh s s′ t v w =
  same-≋ (weighˢ s v ⨾ weighˢ s′ w) (weighˢ t (mul v w)) (weigh-weigh-same s s′ t v w)

weigh-weighᶠ : ∀ s s′ t (v w : Expr Γ num) (a : Analysis Γ)
             → ((weighˢ s v ⨾ weighˢ s′ w) ⨾ a) ≋ᶠ ((weighˢ t (mul v w)) ⨾ a)
weigh-weighᶠ s s′ t v w =
  same-≋ᶠ (weighˢ s v ⨾ weighˢ s′ w) (weighˢ t (mul v w)) (weigh-weigh-same s s′ t v w)

------------------------------------------------------------------------
-- A conditional scale factor
------------------------------------------------------------------------

-- The step that weighs by a choice, and runs the body once, means what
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

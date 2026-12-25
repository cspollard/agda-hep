{-# OPTIONS --without-K --safe #-}

-- A histogram bin means `binState` (`HEP.Core.Program`): `(Σy, Σy², Σwx)` with
-- `y` the total weight one event puts in the bin. This module proves
--
--   * its `Σy` and `Σwx` are those of the sum over fills, `histState`;
--   * it merges across chunks of events and ignores their order;
--   * multiplying every event weight by `v` multiplies it by `(v, v², v)`;
--   * equivalent analyses have equal bins, and a variation that does not reach
--     a histogram leaves its bins nominal;
--   * its `Σy²` is the sum over events of the square of the event's yield
--     (`HEP.Semantics.Yields`);
--   * the check `HEP.Backend.FillsOnce` is sound, and where it passes, `binState`
--     is `histState`, so a kernel may square each fill.
--
-- `HEP.Semantics.Counters` adds the covariances between bins.
module HEP.Semantics.PerEvent where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; not; if_then_else_)
open import Data.Bool.ListAction using (any)
open import Data.List.Base
  using (List; []; _∷_; [_]; _++_; map; concat; concatMap; foldl; filterᵇ; length; null; deduplicateᵇ)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Properties using (map-++; ++-identityʳ; filter-++; length-++)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties
  using () renaming (map⁺ to ↭-map⁺)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s; _≡ᵇ_)
import Data.Nat.Properties as ℕP
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _*_) renaming (_+_ to _+ℚ_)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
import Data.String.Properties as StrP
open import Algebra.Bundles using (CommutativeMonoid)
import Algebra.Properties.CommutativeSemigroup as CSemigroup
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary.Decidable.Core using (T?; Dec; yes; no; does)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Arrow using (_⇒_)
open import HEP.DSL.Point using (Point; nominal)
open import HEP.DSL.Dependence using (reaches; sameHist; fills; pathsˡ)
open import HEP.DSL.Generators
  using (Gen; Kind; filters; maps; repeats; kindᵍ; pathᵍ; belowᵍ)
open import HEP.Semantics.Constructs
  using (gen-kind; gen-path; GivesKind; holds; payload-hists; fillNames)
open import HEP.Semantics.Generators using (gen)
open import HEP.Semantics.Output using (fillᵖ; tickᵖ; notedᵖ; payloadˡ; place)
import HEP.Semantics.Output as Out
open import HEP.Semantics.Weighted using (W)
open import HEP.DSL.Equality using (_≟ᴱ_)
open import HEP.Category.Fold using (BinMoments; mkMoments; sumw; sumw2; sumwx)
open import HEP.Backend.Eval
open import HEP.Backend.FillsOnce
open import HEP.Semantics using (⟦_⟧; _≋_)
open import HEP.Semantics.Arrow using (⟦_⟧⇒)
open import HEP.Semantics.Dependence using (fillsAt; unfilled)
open import HEP.Semantics.Core using (≋-core; core-unreached)
open import HEP.Semantics.Yields
  using (inHist; module Bin; module Sum; sumw-yield; variance-one-fill)
open import HEP.Core.Reducer
open import HEP.Core.Program
open import HEP.Core.Elaborate using (elaborate)

open FreeAnalyses using (leaf; act)

private
  variable
    Γ : Schema

  _∙_ : BinMoments ℚ → BinMoments ℚ → BinMoments ℚ
  _∙_ = Reducer._∙_ momentsR

  cong₃ : ∀ {a a′ b b′ c c′ : ℚ} → a ≡ a′ → b ≡ b′ → c ≡ c′
        → mkMoments a b c ≡ mkMoments a′ b′ c′
  cong₃ refl refl refl = refl

------------------------------------------------------------------------
-- The linear moments do not see where events end
------------------------------------------------------------------------

binState-sumw : ∀ h b ess → sumw (binState h b ess) ≡ sumw (histState h b (concat ess))
binState-sumw h b []         = refl
binState-sumw h b (es ∷ ess) =
  trans (cong (sumw (histState h b es) +ℚ_) (binState-sumw h b ess))
        (sym (cong sumw (Moments.reduce-++ (pickHist h b) es (concat ess))))

binState-sumwx : ∀ h b ess → sumwx (binState h b ess) ≡ sumwx (histState h b (concat ess))
binState-sumwx h b []         = refl
binState-sumwx h b (es ∷ ess) =
  trans (cong (sumwx (histState h b es) +ℚ_) (binState-sumwx h b ess))
        (sym (cong sumwx (Moments.reduce-++ (pickHist h b) es (concat ess))))

------------------------------------------------------------------------
-- Chunks and order
------------------------------------------------------------------------

binState-++ : ∀ h b ess ess′
            → binState h b (ess ++ ess′) ≡ binState h b ess ∙ binState h b ess′
binState-++ h b = Moments.reduce-++ (λ es → endBin (histState h b es))

binState-↭ : ∀ h b {ess ess′} → ess ↭ ess′ → binState h b ess ≡ binState h b ess′
binState-↭ h b = Moments.reduce-↭ (λ es → endBin (histState h b es))

bin-stream-++
  : ∀ h b u (p : Program Γ) xs ys
  → binState h b (runEvents u p (xs ++ ys))
    ≡ binState h b (runEvents u p xs) ∙ binState h b (runEvents u p ys)
bin-stream-++ h b u p xs ys =
  trans (cong (binState h b) (map-++ (λ e → run u (row e) (weight e) p) xs ys))
        (binState-++ h b (runEvents u p xs) (runEvents u p ys))

bin-stream-↭
  : ∀ h b u (p : Program Γ) {xs ys} → xs ↭ ys
  → binState h b (runEvents u p xs) ≡ binState h b (runEvents u p ys)
bin-stream-↭ h b u p q = binState-↭ h b (↭-map⁺ (λ e → run u (row e) (weight e) p) q)

------------------------------------------------------------------------
-- Weights
------------------------------------------------------------------------

reweight : ℚ → Event Γ → Event Γ
reweight v e = mkEvent (v * weight e) (row e)

private
  scaleBy : ℚ → BinMoments ℚ → BinMoments ℚ
  scaleBy = Reducer.act momentsR

  pick-scale : ∀ h b v e
             → pickHist h b (scaleEmission v e) ≡ scaleBy v (pickHist h b e)
  pick-scale h b v (emission counts _ _ _) = sym (Reducer.act-ε momentsR v)
  pick-scale h b v (emission moments (h′ , _) i x) with sameHist h′ h ∧ (i ≡ᵇ b)
  ... | true  = refl
  ... | false = sym (Reducer.act-ε momentsR v)

  hist-scale : ∀ h b v es
             → histState h b (map (scaleEmission v) es) ≡ scaleBy v (histState h b es)
  hist-scale h b v []       = sym (Reducer.act-ε momentsR v)
  hist-scale h b v (e ∷ es) =
    trans (cong₂ _∙_ (pick-scale h b v e) (hist-scale h b v es))
          (sym (Reducer.act-∙ momentsR v (pickHist h b e) (histState h b es)))

  open CSemigroup
    (CommutativeMonoid.commutativeSemigroup ℚP.*-1-commutativeMonoid)
    using (interchange)

  end-scale : ∀ v y → endBin (scaleBy v y) ≡ scaleBy v (endBin y)
  end-scale v y = cong₃ refl (interchange v (sumw y) v (sumw y)) refl

-- Every event weight times `v`: `Σy` and `Σwx` times `v`, `Σy²` times `v²`.
binState-reweight
  : ∀ h b u (p : Program Γ) v es
  → binState h b (runEvents u p (map (reweight v) es))
    ≡ Reducer.act momentsR v (binState h b (runEvents u p es))
binState-reweight h b u p v []       = sym (Reducer.act-ε momentsR v)
binState-reweight h b u p v (e ∷ es) =
  trans (cong₂ _∙_
           (trans (cong (λ l → endBin (histState h b l))
                        (run-scale u (row e) v (weight e) p))
             (trans (cong endBin (hist-scale h b v (run u (row e) (weight e) p)))
                    (end-scale v (histState h b (run u (row e) (weight e) p)))))
           (binState-reweight h b u p v es))
        (sym (Reducer.act-∙ momentsR v _ _))

------------------------------------------------------------------------
-- Equivalence and dependence: what holds of each event's sum holds of the bin
------------------------------------------------------------------------

private
  -- From a statement about streams, used on the stream of one event.
  event-wise
    : ∀ h b u u′ (p p′ : Program Γ)
    → (∀ es → histState h b (runStream u p es) ≡ histState h b (runStream u′ p′ es))
    → ∀ es → binState h b (runEvents u p es) ≡ binState h b (runEvents u′ p′ es)
  event-wise h b u u′ p p′ q []       = refl
  event-wise h b u u′ p p′ q (e ∷ es) =
    cong₂ _∙_
      (cong endBin
        (trans (cong (histState h b) (sym (++-identityʳ (run u (row e) (weight e) p))))
          (trans (q (e ∷ []))
                 (cong (histState h b) (++-identityʳ (run u′ (row e) (weight e) p′))))))
      (event-wise h b u u′ p p′ q es)

≋-bin : ∀ {a a′ : Analysis Γ} → a ≋ a′ → ∀ u h b es
      → binState h b (runEvents u (elaborate a) es)
        ≡ binState h b (runEvents u (elaborate a′) es)
≋-bin {a = a} {a′} eq u h b =
  event-wise h b u u (elaborate a) (elaborate a′) (≋-core eq u h b)

bin-unreached
  : ∀ (a : Analysis Γ) π h → reaches a π h ≡ false → ∀ b es
  → binState h b (runEvents π (elaborate a) es)
    ≡ binState h b (runEvents nominal (elaborate a) es)
bin-unreached a π h q b =
  event-wise h b π nominal (elaborate a) (elaborate a) (core-unreached a π h q b)

------------------------------------------------------------------------
-- `Σy²` is the sum of the squares of the yields
------------------------------------------------------------------------

binState-sumw2
  : ∀ (a : Analysis Γ) u h b es
  → sumw2 (binState h b (runEvents u (elaborate a) es))
    ≡ Bin.perEvent (inHist h b) a u es
binState-sumw2 a u h b []       = refl
binState-sumw2 a u h b (e ∷ es) =
  cong₂ _+ℚ_ (sym (cong₂ _*_ yield-run yield-run)) (binState-sumw2 a u h b es)
  where
    open Bin (inHist h b)

    this = run u (row e) (weight e) (elaborate a)

    yield-run : yield a u e ≡ sumw (histState h b this)
    yield-run =
      trans (sym (ℚP.+-identityʳ (yield a u e)))
        (trans (sumw-yield a u h b (e ∷ []))
               (cong (λ l → sumw (histState h b l)) (++-identityʳ this)))

------------------------------------------------------------------------
-- The check is sound
------------------------------------------------------------------------

private
  -- The leaves whose cuts an event passes.
  passing : Point → Row Γ → List (List (Expr Γ bool)) → ℕ
  passing u r []         = 0
  passing u r (cs ∷ css) = (if holds u r cs then 1 else 0) + passing u r css

  passing-++ : ∀ u (r : Row Γ) xs ys
             → passing u r (xs ++ ys) ≡ passing u r xs + passing u r ys
  passing-++ u r []       ys = refl
  passing-++ u r (x ∷ xs) ys =
    trans (cong ((if holds u r x then 1 else 0) +_) (passing-++ u r xs ys))
          (sym (ℕP.+-assoc (if holds u r x then 1 else 0) _ _))

  holds-++ : ∀ u (r : Row Γ) cs ds → holds u r cs ≡ true
           → holds u r (cs ++ ds) ≡ holds u r ds
  holds-++ u r []       ds _ = refl
  holds-++ u r (c ∷ cs) ds q with evalExpr u r c
  ... | true = holds-++ u r cs ds q

  passing-under : ∀ u (r : Row Γ) cs → holds u r cs ≡ true
                → ∀ css → passing u r (map (cs ++_) css) ≡ passing u r css
  passing-under u r cs q []         = refl
  passing-under u r cs q (ds ∷ css) =
    cong₂ _+_ (cong (λ x → if x then 1 else 0) (holds-++ u r cs ds q))
              (passing-under u r cs q css)

  not-both : ∀ x → x ≡ true → not x ≡ true → ⊥
  not-both true  _ ()
  not-both false () _

  isNot-excludes : ∀ u (r : Row Γ) c d → isNot c d ≡ true
                 → evalExpr u r c ≡ true → evalExpr u r d ≡ true → ⊥
  isNot-excludes u r c d q x y with negation d
  ... | just (c′ , refl) with c ≟ᴱ c′
  ...   | just refl = not-both (evalExpr u r c) x y
  isNot-excludes u r c d () x y | just (c′ , refl) | nothing
  isNot-excludes u r c d () x y | nothing

  complementary-excludes : ∀ u (r : Row Γ) c d → complementary c d ≡ true
                         → evalExpr u r c ≡ true → evalExpr u r d ≡ true → ⊥
  complementary-excludes u r c d q x y with isNot c d in eq
  ... | true  = isNot-excludes u r c d eq x y
  ... | false = isNot-excludes u r d c q y x

  ∧-true : ∀ x {y} → x ∧ y ≡ true → x ≡ true
  ∧-true true _ = refl

  ∧-trueʳ : ∀ x {y} → x ∧ y ≡ true → y ≡ true
  ∧-trueʳ true q = q

  against-excludes : ∀ u (r : Row Γ) c ds → against c ds ≡ true
                   → evalExpr u r c ≡ true → holds u r ds ≡ true → ⊥
  against-excludes u r c (d ∷ ds) q x y with complementary c d in eq
  ... | true  = complementary-excludes u r c d eq x (∧-true (evalExpr u r d) y)
  ... | false = against-excludes u r c ds q x (∧-trueʳ (evalExpr u r d) y)

  exclusive-excludes : ∀ u (r : Row Γ) cs ds → exclusive cs ds ≡ true
                     → holds u r cs ≡ true → holds u r ds ≡ true → ⊥
  exclusive-excludes u r (c ∷ cs) ds q x y with against c ds in eq
  ... | true  = against-excludes u r c ds eq (∧-true (evalExpr u r c) x) y
  ... | false = exclusive-excludes u r cs ds q (∧-trueʳ (evalExpr u r c) x) y

  none-pass : ∀ u (r : Row Γ) cs → holds u r cs ≡ true
            → ∀ css → exclusiveAll cs css ≡ true → passing u r css ≡ 0
  none-pass u r cs x []         _ = refl
  none-pass u r cs x (ds ∷ dss) q with holds u r ds in eq
  ... | true  = ⊥-elim (exclusive-excludes u r cs ds (∧-true (exclusive cs ds) q) x eq)
  ... | false = none-pass u r cs x dss (∧-trueʳ (exclusive cs ds) q)

  pairwise-once : ∀ u (r : Row Γ) css → pairwise css ≡ true → passing u r css ≤ 1
  pairwise-once u r []         _ = z≤n
  pairwise-once u r (cs ∷ css) q with holds u r cs in eq
  ... | true  =
    s≤s (ℕP.≤-reflexive (none-pass u r cs eq css (∧-true (exclusiveAll cs css) q)))
  ... | false = pairwise-once u r css (∧-trueʳ (exclusiveAll cs css) q)

  ∨-false : ∀ x {y} → x ∨ y ≡ false → x ≡ false
  ∨-false false _ = refl

  ∨-falseʳ : ∀ x {y} → x ∨ y ≡ false → y ≡ false
  ∨-falseʳ false q = q

  not-false : ∀ x → not x ≡ false → x ≡ true
  not-false true _ = refl

  -- Under a `bind` or an arrow the leaves of the body are on another row. They
  -- exclude each other, so the body fills `h` once at most.
  fits : ∀ {Δ} u (r : Row Γ) (r′ : Row Δ) css {n} → n ≤ passing u r′ css
       → pairwise css ≡ true → n ≤ passing u r (if null css then [] else [] ∷ [])
  fits u r r′ []         le _  = le
  fits u r r′ (cs ∷ css) le pw = ℕP.≤-trans le (pairwise-once u r′ (cs ∷ css) pw)

  -- A leaf fills `h` once for each of its names that is `h`.
  leaf-count
    : ∀ h p w u m
    → length (fillsAt h (concatMap (Out.fills u) (map (place [ p ] w) m)))
      ≡ length (filterᵇ (λ q → sameHist q h) (map (joinPath p) (fillNames m)))
  leaf-count h p w u []                = refl
  leaf-count h p w u (tickᵖ _ _ ∷ m)   = leaf-count h p w u m
  leaf-count h p w u (notedᵖ _ _ _ ∷ m) = leaf-count h p w u m
  leaf-count h p w u (fillᵖ n _ _ ∷ m) with sameHist (joinPath p n) h
  ... | true  = cong suc (leaf-count h p w u m)
  ... | false = leaf-count h p w u m

  passing-bare : ∀ u (r : Row Γ) (ys : List String)
               → passing u r (map (λ _ → []) ys) ≡ length ys
  passing-bare u r []       = refl
  passing-bare u r (_ ∷ ys) = cong suc (passing-bare u r ys)

  -- The bound under a generator, for each kind of generator.
  Bounded : ∀ {Δ} → String → Analysis Δ → Set
  Bounded h a = ∀ ctx → loops h (ctxPath ctx) a ≡ false
              → length (fillsAt h (⟦ a ⟧ ctx))
                ≤ passing (ctxVar ctx) (ctxRow ctx) (leaves h (ctxPath ctx) a)

  act-≤
    : ∀ {Δ} h (g : Gen Γ Δ) (a : Analysis Δ) ctx → Bounded h a
    → (k : Kind Γ Δ)
    → GivesKind (ctxVar ctx) (ctxRow ctx) k (gen (ctxVar ctx) g (ctxRow ctx))
    → All (λ y → proj₁ (proj₁ y) ≡ pathᵍ g) (gen (ctxVar ctx) g (ctxRow ctx))
    → let p′ = belowᵍ (ctxPath ctx) g
      in loopsᵏ k (loops h p′ a) (fills h p′ a) (leaves h p′ a) ≡ false
    → length (fillsAt h (⟦ act g a ⟧ ctx))
      ≤ passing (ctxVar ctx) (ctxRow ctx) (leavesᵏ k (leaves h p′ a))
  act-≤ h g a ctx ih (filters cs) (inj₁ none) _ _ =
    subst (λ m → length (fillsAt h (concatMap (λ y → ⟦ a ⟧ (rowCtx ctx y)) m))
                 ≤ passing (ctxVar ctx) (ctxRow ctx)
                     (map (cs ++_) (leaves h (belowᵍ (ctxPath ctx) g) a)))
          (sym none) z≤n
  act-≤ h g a ctx ih (filters cs) (inj₂ (kept , (q , w) , one)) paths once =
    subst (λ m → length (fillsAt h (concatMap (λ y → ⟦ a ⟧ (rowCtx ctx y)) m))
                 ≤ passing u r (map (cs ++_) (leaves h p′ a)))
          (sym one)
          (subst₂ _≤_ (sym (cong (λ l → length (fillsAt h l)) (++-identityʳ (⟦ a ⟧ there′))))
                      (sym (passing-under u r cs kept (leaves h p′ a)))
                      at-p′)
    where
      u  = ctxVar ctx
      r  = ctxRow ctx
      p′ = belowᵍ (ctxPath ctx) g

      path : q ≡ pathᵍ g
      path = All.head (subst (All (λ y → proj₁ (proj₁ y) ≡ pathᵍ g)) one paths)

      there′ = rowCtx ctx ((q , w) , r)

      same : ctxPath there′ ≡ p′
      same = cong (foldl joinPath (ctxPath ctx)) path

      at-p′ : length (fillsAt h (⟦ a ⟧ there′)) ≤ passing u r (leaves h p′ a)
      at-p′ = subst (λ s → length (fillsAt h (⟦ a ⟧ there′)) ≤ passing u r (leaves h s a)) same
                    (ih there′ (trans (cong (λ s → loops h s a) same) once))
  act-≤ h g a ctx ih maps short paths once =
    go (gen (ctxVar ctx) g (ctxRow ctx)) short paths
    where
      u  = ctxVar ctx
      r  = ctxRow ctx
      p′ = belowᵍ (ctxPath ctx) g

      go : ∀ m → length m ≤ 1 → All (λ y → proj₁ (proj₁ y) ≡ pathᵍ g) m
         → length (fillsAt h (concatMap (λ y → ⟦ a ⟧ (rowCtx ctx y)) m))
           ≤ passing u r (if null (leaves h p′ a) then [] else [] ∷ [])
      go []                  _        _          = z≤n
      go (((q , w) , x) ∷ []) _       (path ∷ _) =
        subst (λ n → n ≤ passing u r (if null (leaves h p′ a) then [] else [] ∷ []))
              (sym (cong (λ l → length (fillsAt h l)) (++-identityʳ (⟦ a ⟧ there′))))
              (fits u r x (leaves h p′ a)
                 (subst (λ s → length (fillsAt h (⟦ a ⟧ there′)) ≤ passing u x (leaves h s a)) same
                        (ih there′ (trans (cong (λ s → loops h s a) same)
                                          (∨-false (loops h p′ a) once))))
                 (not-false (pairwise (leaves h p′ a)) (∨-falseʳ (loops h p′ a) once)))
        where
          there′ = rowCtx ctx ((q , w) , x)

          same : ctxPath there′ ≡ p′
          same = cong (foldl joinPath (ctxPath ctx)) path
      go (_ ∷ _ ∷ _)         (s≤s ()) _
  act-≤ h g a ctx ih (repeats _) _ _ unfill =
    subst (λ l → length l ≤ 0) (sym (unfilled h (act g a) ctx unfill)) z≤n

  -- Outside loops, an event fills `h` no more often than it passes leaves of `h`.
  fills-≤-leaves
    : ∀ h (a : Analysis Γ) ctx → loops h (ctxPath ctx) a ≡ false
    → length (fillsAt h (⟦ a ⟧ ctx))
      ≤ passing (ctxVar ctx) (ctxRow ctx) (leaves h (ctxPath ctx) a)
  fills-≤-leaves h empty ctx _ = z≤n
  fills-≤-leaves h (a ∥ b) ctx q =
    subst (_≤ passing u r (leaves h p a ++ leaves h p b))
      (sym (trans (cong length (filter-++ (λ f → T? (sameHist (histPath f) h))
                                          (⟦ a ⟧ ctx) (⟦ b ⟧ ctx)))
                  (length-++ (fillsAt h (⟦ a ⟧ ctx)))))
      (subst (length (fillsAt h (⟦ a ⟧ ctx)) + length (fillsAt h (⟦ b ⟧ ctx)) ≤_)
        (sym (passing-++ u r (leaves h p a) (leaves h p b)))
        (ℕP.+-mono-≤ (fills-≤-leaves h a ctx (∨-false (loops h p a) q))
                     (fills-≤-leaves h b ctx (∨-falseʳ (loops h p a) q))))
    where
      u = ctxVar ctx
      r = ctxRow ctx
      p = ctxPath ctx
  fills-≤-leaves h (leaf l) ctx _ =
    ℕP.≤-reflexive
      (trans (leaf-count h p (ctxWeight ctx) u (payloadˡ u l r))
        (trans (cong (λ ns → length (filterᵇ (λ q → sameHist q h) (map (joinPath p) ns)))
                     (payload-hists u l r))
               (sym (passing-bare u r (filterᵇ (λ q → sameHist q h) (pathsˡ p l))))))
    where
      u = ctxVar ctx
      r = ctxRow ctx
      p = ctxPath ctx
  fills-≤-leaves h (act g a) ctx q =
    act-≤ h g a ctx (fills-≤-leaves h a) (kindᵍ g)
          (gen-kind (ctxVar ctx) g (ctxRow ctx)) (gen-path (ctxVar ctx) g (ctxRow ctx)) q

  -- Fewer fills pass a stronger test. Stated for any tests, so that the binning
  -- is never unfolded.
  filter-mono : ∀ {A : Set} (p q : A → Bool) → (∀ x → p x ≡ true → q x ≡ true)
              → ∀ xs → length (filterᵇ p xs) ≤ length (filterᵇ q xs)
  filter-mono p q imp []       = z≤n
  filter-mono p q imp (x ∷ xs) with p x in eqp | q x in eqq
  ... | true  | true  = s≤s (filter-mono p q imp xs)
  ... | true  | false with () ← trans (sym (imp x eqp)) eqq
  filter-mono p q imp (x ∷ xs) | false | true  = ℕP.m≤n⇒m≤1+n (filter-mono p q imp xs)
  filter-mono p q imp (x ∷ xs) | false | false = filter-mono p q imp xs

  -- A bin is part of its histogram.
  bin-≤-hist : ∀ h b fs
             → length (filterᵇ (inHist h b) fs) ≤ length (fillsAt h fs)
  bin-≤-hist h b =
    filter-mono (inHist h b) (λ f → sameHist (histPath f) h)
                (λ f → ∧-true (sameHist (histPath f) h))

  not-true : ∀ x → not x ≡ true → x ≡ false
  not-true false _ = refl

-- If the check passes for `h`, then at every point, each event fills `h` at
-- most once, in any bin.
fillsOnceAt-once
  : ∀ h (a : Analysis Γ) → fillsOnceAt h a ≡ true → ∀ u (e : Event Γ)
  → length (fillsAt h (⟦ a ⟧ (mkCtx (row e) "" (weight e) u))) ≤ 1
fillsOnceAt-once h a q u e =
  ℕP.≤-trans
    (fills-≤-leaves h a ctx
      (not-true (loops h "" a) (∧-true (not (loops h "" a)) q)))
    (pairwise-once u (row e) (leaves h "" a) (∧-trueʳ (not (loops h "" a)) q))
  where ctx = mkCtx (row e) "" (weight e) u

-- So at most one fill lands in each bin.
fillsOnceAt-sound
  : ∀ h (a : Analysis Γ) → fillsOnceAt h a ≡ true → ∀ u e b
  → length (filterᵇ (inHist h b) (Bin.evaluatedFills (inHist h b) a u e)) ≤ 1
fillsOnceAt-sound h a q u e b =
  ℕP.≤-trans (bin-≤-hist h b (⟦ a ⟧ (mkCtx (row e) "" (weight e) u)))
             (fillsOnceAt-once h a q u e)

-- The check for the whole analysis covers every path.
private
  -- A histogram nothing fills passes.
  none-kept : ∀ (q : String → Bool) ys → any q ys ≡ false → filterᵇ q ys ≡ []
  none-kept q []       _ = refl
  none-kept q (y ∷ ys) e with q y
  ... | false = none-kept q ys e

  leavesᵏ-[] : ∀ {Δ} (k : Kind Γ Δ) → leavesᵏ k [] ≡ []
  leavesᵏ-[] (filters _) = refl
  leavesᵏ-[] maps        = refl
  leavesᵏ-[] (repeats _) = refl

  loopsᵏ-false : ∀ {Δ} (k : Kind Γ Δ) {l f ls} → l ≡ false → f ≡ false → ls ≡ []
               → loopsᵏ k l f ls ≡ false
  loopsᵏ-false (filters _) e _ _       = e
  loopsᵏ-false maps        e _ refl    = cong₂ _∨_ e refl
  loopsᵏ-false (repeats _) _ e _       = e

  unfilled-leaves : ∀ h p (a : Analysis Γ) → fills h p a ≡ false → leaves h p a ≡ []
  unfilled-leaves h p empty     _ = refl
  unfilled-leaves h p (a ∥ b)   q =
    cong₂ _++_ (unfilled-leaves h p a (∨-false (fills h p a) q))
               (unfilled-leaves h p b (∨-falseʳ (fills h p a) q))
  unfilled-leaves h p (leaf l)  q =
    cong (map (λ _ → [])) (none-kept (λ x → sameHist x h) (pathsˡ p l) q)
  unfilled-leaves h p (act g a) q =
    trans (cong (leavesᵏ (kindᵍ g)) (unfilled-leaves h (belowᵍ p g) a q))
          (leavesᵏ-[] (kindᵍ g))

  unfilled-loops : ∀ h p (a : Analysis Γ) → fills h p a ≡ false → loops h p a ≡ false
  unfilled-loops h p empty     _ = refl
  unfilled-loops h p (a ∥ b)   q =
    cong₂ _∨_ (unfilled-loops h p a (∨-false (fills h p a) q))
              (unfilled-loops h p b (∨-falseʳ (fills h p a) q))
  unfilled-loops h p (leaf l)  _ = refl
  unfilled-loops h p (act g a) q =
    loopsᵏ-false (kindᵍ g) (unfilled-loops h (belowᵍ p g) a q) q
                 (unfilled-leaves h (belowᵍ p g) a q)

  -- A histogram something fills is listed.
  Listed : String → List String → Set
  Listed h l = h ∈ l

  holding : ∀ {P : Set} (d : Dec P) → does d ≡ true → P
  holding (yes p) _ = p

  same⇒≡ : ∀ x y → sameHist x y ≡ true → x ≡ y
  same⇒≡ x y = holding (x StrP.≟ y)

  listed : ∀ h ys → any (λ q → sameHist q h) ys ≡ true → Listed h ys
  listed h (y ∷ ys) q with sameHist y h in eq
  ... | true  = here (sym (same⇒≡ y h eq))
  ... | false = there (listed h ys q)

  filled-listed : ∀ h p (a : Analysis Γ) → fills h p a ≡ true → Listed h (paths p a)
  filled-listed h p (a ∥ b)   q with fills h p a in eq
  ... | true  = ∈-++⁺ˡ (filled-listed h p a eq)
  ... | false = ∈-++⁺ʳ (paths p a) (filled-listed h p b q)
  filled-listed h p (leaf l)  q = listed h (pathsˡ p l) q
  filled-listed h p (act g a) q = filled-listed h (belowᵍ p g) a q

  listed-passes : ∀ (ok : String → Bool) {h} l → Listed h l
                → filterᵇ (λ x → not (ok x)) l ≡ [] → ok h ≡ true
  listed-passes ok (x ∷ l) (here refl) q with ok x
  ... | true = refl
  listed-passes ok (x ∷ l) (there m) q with ok x
  ... | true = listed-passes ok l m q

  null-dedup : ∀ (l : List String) → null (deduplicateᵇ sameHist l) ≡ true
             → l ≡ []
  null-dedup [] _ = refl

fillsOnce-at : ∀ (a : Analysis Γ) → fillsOnce a ≡ true → ∀ h → fillsOnceAt h a ≡ true
fillsOnce-at a q h with fills h "" a in eq
... | true  =
  listed-passes (λ x → fillsOnceAt x a) (paths "" a) (filled-listed h "" a eq)
                (null-dedup _ q)
... | false =
  cong₂ _∧_ (cong not (unfilled-loops h "" a eq))
            (cong pairwise (unfilled-leaves h "" a eq))

------------------------------------------------------------------------
-- Where events fill a bin once, the sum over fills is the bin
------------------------------------------------------------------------

binState-once
  : ∀ (a : Analysis Γ) u h b es
  → All (λ e → length (filterᵇ (inHist h b) (Bin.evaluatedFills (inHist h b) a u e)) ≤ 1) es
  → binState h b (runEvents u (elaborate a) es)
    ≡ histState h b (runStream u (elaborate a) es)
binState-once a u h b es once =
  cong₃ (binState-sumw h b (runEvents u (elaborate a) es))
        (trans (binState-sumw2 a u h b es) (variance-one-fill a u h b es once))
        (binState-sumwx h b (runEvents u (elaborate a) es))

binState-checked
  : ∀ (a : Analysis Γ) h → fillsOnceAt h a ≡ true → ∀ u b es
  → binState h b (runEvents u (elaborate a) es)
    ≡ histState h b (runStream u (elaborate a) es)
binState-checked a h q u b es =
  binState-once a u h b es (All.universal (λ e → fillsOnceAt-sound h a q u e b) es)

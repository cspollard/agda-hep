{-# OPTIONS --without-K --safe #-}

-- A histogram is a family of counters, one for each bin. With `y_c(e)` the
-- total weight one event puts in the counter `c`, a sample gives the counts
-- `N_c = Σ y_c` and their covariances `C_cc′ = Σ y_c y_c′`, one term per event.
-- A counter is a histogram path and a bin, so two histograms filled from the
-- same events have covariances too.
--
-- A histogram is uncorrelated in an analysis if `C_bb′ = 0` for every sample
-- and any two of its bins. This module proves
--
--   * the diagonal of `C` is the `Σy²` of `binState`;
--   * `C` is symmetric, adds over chunks, ignores event order, is multiplied
--     by `v²` when every event weight is multiplied by `v`, is equal for
--     equivalent analyses, and is nominal under a variation that reaches
--     neither histogram;
--   * a histogram is uncorrelated exactly when no event puts a non-zero total
--     in two of its bins;
--   * the check `HEP.Backend.FillsOnce` implies it;
--   * then the variance of merged bins is the sum of their `Σy²`, so keeping
--     `(Σy, Σy², Σwx)` per bin loses nothing under merging.
--
-- This is statistical covariance between counters of one universe. It says
-- nothing about how systematic variations move bins together.
module HEP.Semantics.Counters where

open import Algebra.Bundles using (CommutativeMonoid)
import Algebra.Properties.CommutativeSemigroup as CSemigroup
open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_; T)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; map; length; filterᵇ)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Properties using (map-++; ++-identityʳ)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties
  using () renaming (map⁺ to ↭-map⁺)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Maybe.Base using (just; nothing)
open import Data.Nat.Base using (ℕ; suc; _≤_; z≤n; s≤s; _≡ᵇ_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base
  using (ℚ; 0ℚ; 1ℚ; _+_; _*_; 1/_; ≢-nonZero)
import Data.Rational.Properties as ℚP
open import Data.Rational.Solver using (module +-*-Solver)
open import Data.String.Base using (String)
open import Data.Sum.Base as Sum⊎ using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Function.Base using (_∘_)
open import Function.Bundles using (_⇔_; mk⇔)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; ≢-sym)
open import Relation.Nullary.Decidable.Core using (yes; no)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Variations using (Universe)
open import HEP.DSL.Dependence using (reaches; sameHist)
open import HEP.Category.Fold using (sumw; sumw2)
open import HEP.Backend.Eval
open import HEP.Backend.FillsOnce using (fillsOnceAt)
open import HEP.Semantics using (⟦_⟧; _≋_)
open import HEP.Semantics.Dependence using (fillsAt)
open import HEP.Semantics.Yields using (inHist; module Bin; module Sum; sumw-yield)
open import HEP.Semantics.PerEvent
open import HEP.Core.Reducer
open import HEP.Core.Program
open import HEP.Core.Elaborate using (elaborate)

private
  variable
    Γ : Schema

------------------------------------------------------------------------
-- Finite sums
------------------------------------------------------------------------

infix 5 Σ-syntax

-- The sum over a list: `Sum.reduce`, with the list first.
Σ-syntax : {A : Set} → List A → (A → ℚ) → ℚ
Σ-syntax xs f = Sum.reduce f xs

syntax Σ-syntax xs (λ x → t) = Σ[ x ← xs ] t

Σ-* : {A : Set} (xs : List A) (c : ℚ) (f : A → ℚ)
    → c * Sum.reduce f xs ≡ Σ[ x ← xs ] (c * f x)
Σ-* []       c f = ℚP.*-zeroʳ c
Σ-* (x ∷ xs) c f = trans (ℚP.*-distribˡ-+ c _ _) (cong (c * f x +_) (Σ-* xs c f))

private
  Σ-cong-∈ : {A : Set} (xs : List A) {f g : A → ℚ}
           → (∀ x → x ∈ xs → f x ≡ g x) → Sum.reduce f xs ≡ Sum.reduce g xs
  Σ-cong-∈ []       p = refl
  Σ-cong-∈ (x ∷ xs) p =
    cong₂ _+_ (p x (here refl)) (Σ-cong-∈ xs (λ y m → p y (there m)))

------------------------------------------------------------------------
-- Covariances of any counters
------------------------------------------------------------------------

-- `y e i` is what the event `e` adds to the counter `i`.
module Cov {Ev Idx : Set} (y : Ev → Idx → ℚ) where

  cov : List Ev → Idx → Idx → ℚ
  cov es i j = Σ[ e ← es ] (y e i * y e j)

  cov-sym : ∀ es i j → cov es i j ≡ cov es j i
  cov-sym es i j = Sum.reduce-cong (λ e → ℚP.*-comm (y e i) (y e j)) es

  cov-++ : ∀ es es′ i j → cov (es ++ es′) i j ≡ cov es i j + cov es′ i j
  cov-++ es es′ i j = Sum.reduce-++ (λ e → y e i * y e j) es es′

  cov-↭ : ∀ {es es′} → es ↭ es′ → ∀ i j → cov es i j ≡ cov es′ i j
  cov-↭ p i j = Sum.reduce-↭ (λ e → y e i * y e j) p

  lin : List Idx → (Idx → ℚ) → Ev → ℚ
  lin is a e = Σ[ i ← is ] (a i * y e i)

  -- Rebinning, sums, differences and projections are all of this form.
  cov-lin : ∀ es is (a b : Idx → ℚ)
          → Σ[ e ← es ] (lin is a e * lin is b e)
            ≡ Σ[ i ← is ] Σ[ j ← is ] ((a i * b j) * cov es i j)
  cov-lin es is a b =
    trans (Sum.reduce-cong expand es)
      (trans (Sum.reduce-swap (λ e i → Σ[ j ← is ] t e i j) es is)
        (Sum.reduce-cong
          (λ i → trans (Sum.reduce-swap (λ e j → t e i j) es is)
                   (Sum.reduce-cong
                     (λ j → trans (Sum.reduce-cong
                                    (λ e → rearr (a i) (y e i) (b j) (y e j)) es)
                                  (sym (Σ-* es (a i * b j) (λ e → y e i * y e j))))
                     is))
          is))
    where
      open +-*-Solver
      t : Ev → Idx → Idx → ℚ
      t e i j = (a i * y e i) * (b j * y e j)

      rearr : ∀ p q r s → (p * q) * (r * s) ≡ (p * r) * (q * s)
      rearr = solve 4 (λ p q r s → (p :* q) :* (r :* s) := (p :* r) :* (q :* s)) refl

      expand : ∀ e → lin is a e * lin is b e ≡ Σ[ i ← is ] Σ[ j ← is ] t e i j
      expand e =
        trans (ℚP.*-comm (lin is a e) (lin is b e))
          (trans (Σ-* is (lin is b e) (λ i → a i * y e i))
            (Sum.reduce-cong
              (λ i → trans (ℚP.*-comm (lin is b e) (a i * y e i))
                           (Σ-* is (a i * y e i) (λ j → b j * y e j)))
              is))

  -- What one event adds to the counters `is` merged into one.
  merged : List Idx → Ev → ℚ
  merged is e = Σ[ i ← is ] y e i

  -- The variance of a merged counter is the sum of the block of covariances.
  merged-cov
    : ∀ es is
    → Σ[ e ← es ] (merged is e * merged is e) ≡ Σ[ i ← is ] Σ[ j ← is ] cov es i j
  merged-cov es is =
    trans (Sum.reduce-cong (λ e → cong₂ _*_ (unit e) (unit e)) es)
      (trans (cov-lin es is (λ _ → 1ℚ) (λ _ → 1ℚ))
        (Sum.reduce-cong
          (λ i → Sum.reduce-cong (λ j → ℚP.*-identityˡ (cov es i j)) is) is))
    where
      unit : ∀ e → merged is e ≡ lin is (λ _ → 1ℚ) e
      unit e = Sum.reduce-cong (λ i → sym (ℚP.*-identityˡ (y e i))) is

  -- If the block is diagonal, it is the sum of the variances.
  merged-diagonal
    : ∀ es {is} → Unique is
    → (∀ i j → i ∈ is → j ∈ is → i ≢ j → cov es i j ≡ 0ℚ)
    → Σ[ e ← es ] (merged is e * merged is e) ≡ Σ[ i ← is ] cov es i i
  merged-diagonal es {is} unique off =
    trans (merged-cov es is)
      (Σ-cong-∈ is (λ i i∈ →
        Sum.reduce-only (cov es i) unique i∈
          (λ j j∈ j≢i → off i j i∈ j∈ (≢-sym j≢i))))

------------------------------------------------------------------------
-- The counters of histograms
------------------------------------------------------------------------

-- A histogram path and a bin.
Counter : Set
Counter = String × ℕ

-- `y`: the total weight one event's emissions put in a counter.
yieldOf : List Emission → Counter → ℚ
yieldOf es (h , b) = sumw (histState h b es)

-- `cov ess c c′`, over the emissions of each event apart.
open Cov yieldOf public using (cov; cov-sym; cov-++; cov-↭)

emit : Universe → Analysis Γ → Event Γ → List Emission
emit u a e = run u (row e) (weight e) (elaborate a)

sample : Universe → Analysis Γ → List (Event Γ) → List (List Emission)
sample u a = runEvents u (elaborate a)

-- `yieldOf` is the `yield` of `HEP.Semantics.Yields`, read off the bag of the
-- event.
yieldOf-yield
  : ∀ (a : Analysis Γ) u h b e
  → yieldOf (emit u a e) (h , b) ≡ Bin.yield (inHist h b) a u e
yieldOf-yield a u h b e =
  sym (trans (sym (ℚP.+-identityʳ _)) (trans one (ℚP.+-identityʳ _)))
  where
    one : Bin.yield (inHist h b) a u e + 0ℚ
               ≡ yieldOf (emit u a e) (h , b) + 0ℚ
    one =
      trans (sumw-yield a u h b (e ∷ []))
        (trans (cong (λ l → sumw (histState h b l)) (++-identityʳ (emit u a e)))
               (sym (ℚP.+-identityʳ _)))

-- The diagonal is the `Σy²` of the bin.
cov-diagonal : ∀ h b ess → cov ess (h , b) (h , b) ≡ sumw2 (binState h b ess)
cov-diagonal h b []         = refl
cov-diagonal h b (es ∷ ess) =
  cong (yieldOf es (h , b) * yieldOf es (h , b) +_) (cov-diagonal h b ess)

------------------------------------------------------------------------
-- Laws over streams of events
------------------------------------------------------------------------

cov-stream-++
  : ∀ u (a : Analysis Γ) es es′ c c′
  → cov (sample u a (es ++ es′)) c c′
    ≡ cov (sample u a es) c c′ + cov (sample u a es′) c c′
cov-stream-++ u a es es′ c c′ =
  trans (cong (λ l → cov l c c′) (map-++ (emit u a) es es′))
        (cov-++ (sample u a es) (sample u a es′) c c′)

cov-stream-↭
  : ∀ u (a : Analysis Γ) {es es′} → es ↭ es′ → ∀ c c′
  → cov (sample u a es) c c′ ≡ cov (sample u a es′) c c′
cov-stream-↭ u a p = cov-↭ (↭-map⁺ (emit u a) p)

private
  -- Equal bins on every stream give equal yields of every event.
  yield-of-bins
    : ∀ h b u u′ (a a′ : Analysis Γ)
    → (∀ es → binState h b (sample u a es) ≡ binState h b (sample u′ a′ es))
    → ∀ e → yieldOf (emit u a e) (h , b) ≡ yieldOf (emit u′ a′ e) (h , b)
  yield-of-bins h b u u′ a a′ q e =
    trans (sym (ℚP.+-identityʳ _))
      (trans (cong sumw (q (e ∷ []))) (ℚP.+-identityʳ _))

  cov-cong
    : ∀ {A : Set} (f g : A → List Emission) c c′
    → (∀ x → yieldOf (f x) c ≡ yieldOf (g x) c)
    → (∀ x → yieldOf (f x) c′ ≡ yieldOf (g x) c′)
    → ∀ xs → cov (map f xs) c c′ ≡ cov (map g xs) c c′
  cov-cong f g c c′ p q []       = refl
  cov-cong f g c c′ p q (x ∷ xs) =
    cong₂ _+_ (cong₂ _*_ (p x) (q x)) (cov-cong f g c c′ p q xs)

-- Every event weight times `v`: the covariances times `v²`.
cov-reweight
  : ∀ u (a : Analysis Γ) v es c c′
  → cov (sample u a (map (reweight v) es)) c c′
    ≡ (v * v) * cov (sample u a es) c c′
cov-reweight u a v []       c c′ = sym (ℚP.*-zeroʳ (v * v))
cov-reweight u a v (e ∷ es) c c′ =
  trans (cong₂ _+_
           (trans (cong₂ _*_ (scaled c) (scaled c′))
                  (interchange v (yieldOf (emit u a e) c) v (yieldOf (emit u a e) c′)))
           (cov-reweight u a v es c c′))
        (sym (ℚP.*-distribˡ-+ (v * v) _ _))
  where
    open CSemigroup
      (CommutativeMonoid.commutativeSemigroup ℚP.*-1-commutativeMonoid)
      using (interchange)

    scaled : ∀ d → yieldOf (emit u a (reweight v e)) d ≡ v * yieldOf (emit u a e) d
    scaled (h , b) =
      trans (sym (ℚP.+-identityʳ _))
        (trans (cong sumw (binState-reweight h b u (elaborate a) v (e ∷ [])))
               (cong (v *_) (ℚP.+-identityʳ _)))

≋-cov
  : ∀ {a a′ : Analysis Γ} → a ≋ a′ → ∀ u es c c′
  → cov (sample u a es) c c′ ≡ cov (sample u a′ es) c c′
≋-cov {a = a} {a′} eq u es c c′ =
  cov-cong (emit u a) (emit u a′) c c′ (same c) (same c′) es
  where
    same : ∀ d e → yieldOf (emit u a e) d ≡ yieldOf (emit u a′ e) d
    same (h , b) = yield-of-bins h b u u a a′ (≋-bin eq u h b)

cov-unreached
  : ∀ (a : Analysis Γ) v h b h′ b′
  → reaches a v h ≡ false → reaches a v h′ ≡ false → ∀ es
  → cov (sample (just v) a es) (h , b) (h′ , b′)
    ≡ cov (sample nothing a es) (h , b) (h′ , b′)
cov-unreached a v h b h′ b′ q q′ es =
  cov-cong (emit (just v) a) (emit nothing a) (h , b) (h′ , b′)
    (yield-of-bins h b (just v) nothing a a (bin-unreached a v h q b))
    (yield-of-bins h′ b′ (just v) nothing a a (bin-unreached a v h′ q′ b′))
    es

------------------------------------------------------------------------
-- Uncorrelated histograms
------------------------------------------------------------------------

-- `C_bb′ = 0` for any two bins, whatever the sample. It is a property of the
-- analysis: in one sample, weights of both signs can cancel by accident.
Uncorrelated : Universe → Analysis Γ → String → Set
Uncorrelated {Γ} u a h =
  ∀ (es : List (Event Γ)) b b′ → b ≢ b′
  → cov (sample u a es) (h , b) (h , b′) ≡ 0ℚ

-- No event puts a non-zero total in both counters.
Exclusive : Universe → Analysis Γ → Counter → Counter → Set
Exclusive {Γ} u a c c′ =
  ∀ (e : Event Γ) → yieldOf (emit u a e) c ≡ 0ℚ ⊎ yieldOf (emit u a e) c′ ≡ 0ℚ

-- Nor in two bins of `h`.
OneBin : Universe → Analysis Γ → String → Set
OneBin u a h = ∀ b b′ → b ≢ b′ → Exclusive u a (h , b) (h , b′)

private
  no-zero-divisors : ∀ p q → p * q ≡ 0ℚ → p ≡ 0ℚ ⊎ q ≡ 0ℚ
  no-zero-divisors p q pq with p ℚP.≟ 0ℚ
  ... | yes z = inj₁ z
  ... | no nz = inj₂ (trans (sym (ℚP.*-identityˡ q))
                  (trans (cong (_* q) (sym (ℚP.*-inverseˡ p)))
                    (trans (ℚP.*-assoc (1/ p) p q)
                      (trans (cong (1/ p *_) pq) (ℚP.*-zeroʳ (1/ p))))))
    where instance _ = ≢-nonZero nz

  zero-product : ∀ p q → p ≡ 0ℚ ⊎ q ≡ 0ℚ → p * q ≡ 0ℚ
  zero-product p q (inj₁ z) = trans (cong (_* q) z) (ℚP.*-zeroˡ q)
  zero-product p q (inj₂ z) = trans (cong (p *_) z) (ℚP.*-zeroʳ p)

exclusive-cov
  : ∀ u (a : Analysis Γ) c c′ → Exclusive u a c c′
  → ∀ es → cov (sample u a es) c c′ ≡ 0ℚ
exclusive-cov u a c c′ x []       = refl
exclusive-cov u a c c′ x (e ∷ es) =
  cong₂ _+_ (zero-product _ _ (x e)) (exclusive-cov u a c c′ x es)

-- One-event samples are enough.
cov-exclusive
  : ∀ u (a : Analysis Γ) c c′ → (∀ es → cov (sample u a es) c c′ ≡ 0ℚ)
  → Exclusive u a c c′
cov-exclusive u a c c′ z e =
  no-zero-divisors _ _ (trans (sym (ℚP.+-identityʳ _)) (z (e ∷ [])))

uncorrelated⇔oneBin
  : ∀ u (a : Analysis Γ) h → Uncorrelated u a h ⇔ OneBin u a h
uncorrelated⇔oneBin u a h =
  mk⇔ (λ un b b′ ne → cov-exclusive u a (h , b) (h , b′) (λ es → un es b b′ ne))
      (λ one es b b′ ne → exclusive-cov u a (h , b) (h , b′) (one b b′ ne) es)

------------------------------------------------------------------------
-- The static check implies it
------------------------------------------------------------------------

private
  ∧-trueˡ : ∀ x {y} → x ∧ y ≡ true → x ≡ true
  ∧-trueˡ true _ = refl

  ∧-trueʳ : ∀ x {y} → x ∧ y ≡ true → y ≡ true
  ∧-trueʳ true q = q

  ≡ᵇ-unique : ∀ n b b′ → (n ≡ᵇ b) ≡ true → (n ≡ᵇ b′) ≡ true → b ≡ b′
  ≡ᵇ-unique n b b′ p q = trans (sym (eq b p)) (eq b′ q)
    where
      eq : ∀ m → (n ≡ᵇ m) ≡ true → n ≡ m
      eq m r = ℕP.≡ᵇ⇒≡ n m (subst T (sym r) tt)

  absent
    : ∀ {A : Set} (p q : A → Bool) (g : A → ℚ)
    → (∀ x → q x ≡ true → p x ≡ true)
    → ∀ x → p x ≡ false → (if q x then g x else 0ℚ) ≡ 0ℚ
  absent p q g imp x px with q x in qx
  ... | false = refl
  ... | true with () ← trans (sym (imp x qx)) px

  -- A test that implies `p` collects nothing where nothing passes `p`.
  none
    : ∀ {A : Set} (p q : A → Bool) (g : A → ℚ)
    → (∀ x → q x ≡ true → p x ≡ true)
    → ∀ xs → length (filterᵇ p xs) ≤ 0
    → Σ[ x ← xs ] (if q x then g x else 0ℚ) ≡ 0ℚ
  none p q g imp []       _   = refl
  none p q g imp (x ∷ xs) len with p x in px
  none p q g imp (x ∷ xs) () | true
  ... | false =
    trans (cong₂ _+_ (absent p q g imp x px) (none p q g imp xs len))
          (ℚP.+-identityˡ 0ℚ)

  -- If at most one of `xs` passes `p`, two tests that each imply `p`, and never
  -- hold together, do not both collect anything. Stated for any tests, so that
  -- the binning is never unfolded.
  one-of-two
    : ∀ {A : Set} (p q q′ : A → Bool) (g : A → ℚ)
    → (∀ x → q x ≡ true → p x ≡ true) → (∀ x → q′ x ≡ true → p x ≡ true)
    → (∀ x → q x ≡ true → q′ x ≡ true → ⊥)
    → ∀ xs → length (filterᵇ p xs) ≤ 1
    → Σ[ x ← xs ] (if q x then g x else 0ℚ) ≡ 0ℚ
      ⊎ Σ[ x ← xs ] (if q′ x then g x else 0ℚ) ≡ 0ℚ
  one-of-two p q q′ g q⇒p q′⇒p apart []       _   = inj₁ refl
  one-of-two p q q′ g q⇒p q′⇒p apart (x ∷ xs) len with p x in px
  ... | false =
    Sum⊎.map (trans (cong₂ _+_ (absent p q g q⇒p x px) refl) ∘ trans (ℚP.+-identityˡ _))
                      (trans (cong₂ _+_ (absent p q′ g q′⇒p x px) refl) ∘ trans (ℚP.+-identityˡ _))
                      (one-of-two p q q′ g q⇒p q′⇒p apart xs len)
  ... | true with q x in qx | q′ x in q′x | len
  ...   | false | _     | s≤s rest =
    inj₁ (trans (ℚP.+-identityˡ _) (none p q g q⇒p xs rest))
  ...   | true  | false | s≤s rest =
    inj₂ (trans (ℚP.+-identityˡ _) (none p q′ g q′⇒p xs rest))
  ...   | true  | true  | _        = ⊥-elim (apart x qx q′x)

checked-oneBin
  : ∀ (a : Analysis Γ) h → fillsOnceAt h a ≡ true → ∀ u → OneBin u a h
checked-oneBin a h once u b b′ b≢b′ e =
  Sum⊎.map (from b) (from b′)
    (one-of-two (λ f → sameHist (histPath f) h) (inHist h b) (inHist h b′) fillWgt
       (λ f → ∧-trueˡ (sameHist (histPath f) h))
       (λ f → ∧-trueˡ (sameHist (histPath f) h))
       (λ f x y → b≢b′ (≡ᵇ-unique (binOf (fillAxis f) (value f)) b b′
                          (∧-trueʳ (sameHist (histPath f) h) x)
                          (∧-trueʳ (sameHist (histPath f) h) y)))
       (⟦ a ⟧ (mkCtx (row e) "" (weight e) u))
       (fillsOnceAt-once h a once u e))
  where
    from : ∀ d → Sum.reduce (Bin.weightIn (inHist h d))
                            (⟦ a ⟧ (mkCtx (row e) "" (weight e) u)) ≡ 0ℚ
         → yieldOf (emit u a e) (h , d) ≡ 0ℚ
    from d z =
      trans (yieldOf-yield a u h d e)
            (trans (Bin.yield-fills (inHist h d) a u e) z)

-- If the check passes for `h`, `h` is uncorrelated in every universe.
checked-uncorrelated
  : ∀ (a : Analysis Γ) h → fillsOnceAt h a ≡ true → ∀ u → Uncorrelated u a h
checked-uncorrelated a h once u es b b′ b≢b′ =
  exclusive-cov u a (h , b) (h , b′) (checked-oneBin a h once u b b′ b≢b′) es

------------------------------------------------------------------------
-- Merging bins
------------------------------------------------------------------------

-- What one event puts in the bins `bs` of `h` merged into one.
mergedYield : String → List ℕ → List Emission → ℚ
mergedYield h bs es = Σ[ b ← bs ] yieldOf es (h , b)

mergedSumw2 : String → List ℕ → List (List Emission) → ℚ
mergedSumw2 h bs ess = Σ[ es ← ess ] (mergedYield h bs es * mergedYield h bs es)

-- The variance of merged bins is the sum of their block of covariances.
merged-bins-cov
  : ∀ h bs ess
  → mergedSumw2 h bs ess ≡ Σ[ b ← bs ] Σ[ b′ ← bs ] cov ess (h , b) (h , b′)
merged-bins-cov h bs ess =
  Cov.merged-cov (λ es b → yieldOf es (h , b)) ess bs

-- If the covariances between bins vanish in this sample, it is the sum of the
-- bins' `Σy²`: the diagonal is all that merging needs.
merged-bins-diagonal
  : ∀ h {bs} → Unique bs → ∀ ess
  → (∀ b b′ → b ≢ b′ → cov ess (h , b) (h , b′) ≡ 0ℚ)
  → mergedSumw2 h bs ess ≡ Σ[ b ← bs ] sumw2 (binState h b ess)
merged-bins-diagonal h {bs} unique ess off =
  trans (Cov.merged-diagonal (λ es b → yieldOf es (h , b)) ess unique
           (λ b b′ _ _ → off b b′))
        (Sum.reduce-cong (λ b → cov-diagonal h b ess) bs)

uncorrelated-merged
  : ∀ u (a : Analysis Γ) h → Uncorrelated u a h → ∀ {bs} → Unique bs → ∀ es
  → mergedSumw2 h bs (sample u a es)
    ≡ Σ[ b ← bs ] sumw2 (binState h b (sample u a es))
uncorrelated-merged u a h un unique es =
  merged-bins-diagonal h unique (sample u a es) (un es)

{-# OPTIONS --without-K --safe #-}

-- The whole kernel: fill zeroed buffers over any range of iterations, then
-- finalize. Every histogram bin and cutflow row, at every point, then holds
-- what the core says it should: a bin its `binState`, squares per event
-- included, and a row its `cutState`. By `HEP.Semantics.Core` that is what the
-- evaluator and cutflow give.
--
-- The statements are about the model of `HEP.MLIR.Model`: the loop runs the body
-- over its indices, stamping the iterations 1, 2, … in a scratch that starts at
-- zero, and `finalize` is the copy of the listed slots. That this is what the
-- printed text around the body does (the `scf.for` loops, and allocating,
-- zeroing, stamping and passing on the scratch) is tested
-- (`make rt-test`), not proved, as are the text of each operation, the
-- floating-point arithmetic and that indices are in bounds.
module HEP.MLIR.Kernel where

open import Data.Bool.Base using (Bool; true; false; _∧_; not; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; zero; toℕ)
open import Data.List.Base using (List; []; _∷_; _++_; foldl; map; concatMap; allFin)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Properties using (++-identityʳ)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties as AllP
import Data.List.Membership.DecPropositional as DecMembership
open import Data.List.Membership.Propositional.Properties using (∈-allFin)
import Data.List.Relation.Unary.Unique.Propositional.Properties as UniqueP
import Data.Fin.Properties as FinP
import Data.Rational.Solver as ℚS
open import Data.Nat.Base using (ℕ; zero; suc; _≡ᵇ_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Product.Properties using (≡-dec; ,-injective)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _-_; -_)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
import Data.String.Properties as StrP
open import Data.Unit.Base using (⊤; tt)
open import Level using (lift)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable using (Dec; yes; no; does; dec-true; dec-false)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Point using (Point; nominal)
open import HEP.DSL.Variations using (universes; defaultPoints)
open import HEP.DSL.Dependence using (reaches; selects; sameHist)
open import HEP.Backend.StaticProofs using (MemHist)
open import HEP.Backend.FillsOnce using (fillsOnce; fillsOnceAt)
open import HEP.Backend.Plan
open import HEP.Backend.PlanProofs
open import HEP.Category.Fold using (BinMoments; sumw)
open import HEP.Core.Reducer
open import HEP.Core.Program
open import HEP.Core.Elaborate using (elaborate)
open import HEP.Semantics.Core using (core-unselected)
open import HEP.Semantics.PerEvent using (binState-checked; bin-unreached; fillsOnce-at)
open import HEP.MLIR.Sig
open import HEP.MLIR.Model
open import HEP.MLIR.LowerAnalysis
open import HEP.MLIR.Update using (module KernelCtx)
open import HEP.MLIR.Correct

open import Codegen.Correct ΣHEP V using (SetsCC; toS)
open import Syntax.Free.Universal ΣHEP SetsCC V using (⟦_⟧ₒ; module Interpret)
import Codegen.Correct ΣHEP V as CodegenCorrect
import Codegen.CSE ΣHEP eqHEP as CSE
open import Codegen.Functor ΣHEP using (emit)

open DecMembership (≡-dec ℕP._≟_ ℕP._≟_) using () renaming (_∈?_ to _∈²?_)
open DecMembership ℕP._≟_ using (_∈?_)

-- Every histogram has at least one bin.
NonEmptyAxes : ∀ {Γ} → Analysis Γ → Set
NonEmptyAxes a = All (λ s → nonEmpty (proj₂ s) ≡ true) (histSites (elaborate a))

private
  if-same : ∀ b {x y : ℚ} → x ≡ y → b ≡ true → (if b then x else 0ℚ) ≡ y
  if-same true p _ = p

  ≡ᵇ-refl : ∀ n → (n ≡ᵇ n) ≡ true
  ≡ᵇ-refl zero    = refl
  ≡ᵇ-refl (suc n) = ≡ᵇ-refl n

  ≡ᵇ-≢ : ∀ m n → m ≢ n → (m ≡ᵇ n) ≡ false
  ≡ᵇ-≢ zero    zero    d = ⊥-elim (d refl)
  ≡ᵇ-≢ zero    (suc n) d = refl
  ≡ᵇ-≢ (suc m) zero    d = refl
  ≡ᵇ-≢ (suc m) (suc n) d = ≡ᵇ-≢ m n (λ e → d (cong suc e))

  ≡ᵇ-sym : ∀ m n → (m ≡ᵇ n) ≡ (n ≡ᵇ m)
  ≡ᵇ-sym zero    zero    = refl
  ≡ᵇ-sym zero    (suc n) = refl
  ≡ᵇ-sym (suc m) zero    = refl
  ≡ᵇ-sym (suc m) (suc n) = ≡ᵇ-sym m n

  ∧-false : ∀ x → x ∧ false ≡ false
  ∧-false true  = refl
  ∧-false false = refl

  count-+ : ∀ m n → count (m Data.Nat.Base.+ n) ≡ count m + count n
  count-+ zero    n = sym (ℚP.+-identityˡ (count n))
  count-+ (suc m) n =
    trans (cong (1ℚ +_) (count-+ m n)) (sym (ℚP.+-assoc 1ℚ (count m) (count n)))

  momentAt-+ : ∀ k x y → momentAt k (Reducer._∙_ momentsR x y) ≡ momentAt k x + momentAt k y
  momentAt-+ zero                   x y = refl
  momentAt-+ (Fin.suc zero)           x y = refl
  momentAt-+ (Fin.suc (Fin.suc zero)) x y = refl

  momentAt-ε : ∀ k → momentAt k (Reducer.ε momentsR) ≡ 0ℚ
  momentAt-ε zero                   = refl
  momentAt-ε (Fin.suc zero)           = refl
  momentAt-ε (Fin.suc (Fin.suc zero)) = refl

  perFill-ε : ∀ m → perFill m (Reducer.ε momentsR) ≡ Reducer.ε momentsR
  perFill-ε true  = refl
  perFill-ε false = refl

  perFill-+ : ∀ m x y → perFill m (Reducer._∙_ momentsR x y)
                        ≡ Reducer._∙_ momentsR (perFill m x) (perFill m y)
  perFill-+ true  x y = refl
  perFill-+ false x y = refl

  toTotal-ε : ∀ m → toTotal m (Reducer.ε momentsR) ≡ 0ℚ
  toTotal-ε true  = refl
  toTotal-ε false = refl

  toTotal-+ : ∀ m x y → toTotal m (Reducer._∙_ momentsR x y) ≡ toTotal m x + toTotal m y
  toTotal-+ true  x y = refl
  toTotal-+ false x y = refl

  -- Squaring the event's total, wherever its fills were not squared.
  ended : ∀ m k y → (m ≡ false → endBin y ≡ y)
        → momentAt k (perFill m y) + atSquare k (toTotal m y * toTotal m y)
          ≡ momentAt k (endBin y)
  ended true  zero                     y once = ℚP.+-identityʳ _
  ended true  (Fin.suc zero)           y once = ℚP.+-identityˡ _
  ended true  (Fin.suc (Fin.suc zero)) y once = ℚP.+-identityʳ _
  ended false k y once =
    trans (cong (momentAt k y +_) (no-square k))
          (trans (ℚP.+-identityʳ _) (cong (momentAt k) (sym (once refl))))
    where
      no-square : ∀ k → atSquare k (0ℚ * 0ℚ) ≡ 0ℚ
      no-square zero                     = refl
      no-square (Fin.suc zero)           = refl
      no-square (Fin.suc (Fin.suc zero)) = refl

  fieldAt-+ : ∀ f x y → fieldAt f (Reducer._∙_ countsR x y) ≡ fieldAt f x + fieldAt f y
  fieldAt-+ zero                               x y = count-+ (nPass x) (nPass y)
  fieldAt-+ (Fin.suc zero)                     x y = count-+ (nFail x) (nFail y)
  fieldAt-+ (Fin.suc (Fin.suc zero))           x y = refl
  fieldAt-+ (Fin.suc (Fin.suc (Fin.suc zero))) x y = refl

  fieldAt-ε : ∀ f → fieldAt f (Reducer.ε countsR) ≡ 0ℚ
  fieldAt-ε zero                               = refl
  fieldAt-ε (Fin.suc zero)                     = refl
  fieldAt-ε (Fin.suc (Fin.suc zero))           = refl
  fieldAt-ε (Fin.suc (Fin.suc (Fin.suc zero))) = refl

------------------------------------------------------------------------
-- The scratch of one call
------------------------------------------------------------------------

-- As `@name` leaves it before the loop.
blank : ∀ p s → ⟦ ScratchObj p s ⟧ₒ
blank p none           = lift tt
blank p (perEvent _ _) = (λ _ → 0ℚ) , (λ _ → 0)

-- The scratch has a lane for each event of an iteration.
data Fits (w : Width) : Scratch → Set where
  no-scratch : Fits w none
  own-lanes  : ∀ {f} → Fits w (perEvent (lanes w) f)

scratch-fits : ∀ {Γ} w (a : Analysis Γ) → Fits w (scratchOf w a)
scratch-fits w a with fillsOnce a
... | true  = no-scratch
... | false = own-lanes

-- A histogram that squares each fill is one that no event fills twice.
unmarked-once : ∀ {Γ} w (a : Analysis Γ) h
              → marks (scratchOf w a) h ≡ false → fillsOnceAt h a ≡ true
unmarked-once w a h q with fillsOnce a in eq
... | true  = fillsOnce-at a eq h
... | false = not-false (fillsOnceAt h a) q
  where
    not-false : ∀ x → not x ≡ false → x ≡ true
    not-false true _ = refl

private
  -- With no stamp later than `t`, nothing counts for the iteration after it.
  old-total : ∀ {st t} y → st ≤ t → (if st ≡ᵇ suc t then y else 0ℚ) ≡ 0ℚ
  old-total {st} {t} y le =
    cong (λ z → if z then y else 0ℚ) (≡ᵇ-≢ st (suc t) (λ e → ℕP.<⇒≢ (s≤s le) e))

  atSquare-0 : ∀ k → atSquare k 0ℚ ≡ 0ℚ
  atSquare-0 zero                     = refl
  atSquare-0 (Fin.suc zero)           = refl
  atSquare-0 (Fin.suc (Fin.suc zero)) = refl

  settled-start : ∀ {p n} s t (σ : ⟦ StateObj p n s ⟧ₒ) → Past {p} {n} s t σ
                → ∀ c → readAt s (suc t) σ (out c) ≡ read (proj₁ σ) c
  settled-start none t σ past (histCell _) = refl
  settled-start none t σ past (cutCell _)  = refl
  settled-start (perEvent L f) t σ past (cutCell _) = refl
  settled-start (perEvent L f) t ((h , c) , (y , st)) past (histCell (vh , (b , k))) =
    trans (cong (λ q → h (vh , (b , k)) - atSquare k q)
                (Sum.reduce-zero (λ l → cong (λ z → z * z) (old-total (y (l , (vh , b)))
                                                             (past (l , (vh , b)))))
                                 (allFin L)))
      (trans (cong (λ q → h (vh , (b , k)) - q) (atSquare-0 k)) (ℚP.+-identityʳ _))

  total-start : ∀ {p n L f} t (σ : ⟦ StateObj p n (perEvent L f) ⟧ₒ)
              → Past {p} {n} (perEvent L f) t σ
              → ∀ ix → readAt {p} {n} (perEvent L f) (suc t) σ (total ix) ≡ 0ℚ
  total-start t (o , (y , st)) past ix = old-total (y ix) (past ix)

  -- The squares that `readAt` leaves out.
  owed : ∀ {p n} s → ℕ → ⟦ ScratchObj p s ⟧ₒ → Cell p n → ℚ
  owed none           t scr      c                          = 0ℚ
  owed (perEvent L f) t (y , st) (histCell (vh , (b , k))) =
    atSquare k (squares (running t y st) (vh , b))
  owed (perEvent L f) t (y , st) (cutCell _)                = 0ℚ

  settle : ∀ {p n} s t (σ : ⟦ StateObj p n s ⟧ₒ) c
         → read (proj₁ σ) c ≡ readAt s t σ (out c) + owed {p} {n} s t (proj₂ σ) c
  settle none           t σ (histCell _) = sym (ℚP.+-identityʳ _)
  settle none           t σ (cutCell _)  = sym (ℚP.+-identityʳ _)
  settle (perEvent L f) t σ (cutCell _)  = sym (ℚP.+-identityʳ _)
  settle (perEvent L f) t ((h , c) , (y , st)) (histCell (vh , (b , k))) =
    back (h (vh , (b , k))) (atSquare k (squares (running t y st) (vh , b)))
    where
      back : ∀ x q → x ≡ (x - q) + q
      back = solve 2 (λ x q → x := (x :- q) :+ q) refl
        where open ℚS.+-*-Solver

  Past-suc : ∀ {p n} s t (σ : ⟦ StateObj p n s ⟧ₒ) → Past {p} {n} s t σ → Past {p} {n} s (suc t) σ
  Past-suc none           t σ past    = tt
  Past-suc (perEvent _ _) t σ past ix = ℕP.m≤n⇒m≤1+n (past ix)

  blank-past : ∀ {p n} s (o : ⟦ OutObj p n ⟧ₒ) → Past {p} {n} s 0 (o , blank p s)
  blank-past none           o    = tt
  blank-past (perEvent _ _) o ix = z≤n

  own-lane : ∀ w l → laneOf w 0 l ≡ toℕ l
  own-lane one       zero = refl
  own-lane (batch B) l    = refl

  atSquare-reduce : ∀ {A : Set} k (f : A → ℚ) xs
                  → atSquare k (Sum.reduce f xs) ≡ Sum.reduce (λ x → atSquare k (f x)) xs
  atSquare-reduce zero                     f xs = sym (Sum.reduce-zero (λ _ → refl) xs)
  atSquare-reduce (Fin.suc zero)           f xs = refl
  atSquare-reduce (Fin.suc (Fin.suc zero)) f xs = sym (Sum.reduce-zero (λ _ → refl) xs)

-- What the emissions `es` of one event add to a cell of the outputs: what each
-- fill adds, and, for a histogram summed per event, the square of the total.
module _ {p : Plan} {n : ℕ} (needed : (s : Summary) → Site s → Point → Bool)
         (us : List Point) where

  totalOf : Scratch → BinIx (nVarSlots p) (nHistSlots p) (nBinSlots p)
          → (Point → List Emission) → ℚ
  totalOf s b es = Sum.reduce (λ u → Sum.reduce (contribTotal {p} {n} s needed u b) (es u)) us

  squareOf : Cell p n → (BinIx (nVarSlots p) (nHistSlots p) (nBinSlots p) → ℚ) → ℚ
  squareOf (histCell (vh , (b , k))) y = atSquare k (y (vh , b) * y (vh , b))
  squareOf (cutCell _)               y = 0ℚ

  gainedFrom : Scratch → Cell p n → (Point → List Emission) → ℚ
  gainedFrom s c es =
    Sum.reduce (λ u → Sum.reduce (contribOut s needed u c) (es u)) us
    + squareOf c (λ b → totalOf s b es)

  -- An iteration that adds to every part what the emissions of its lanes come
  -- to leaves each output with what every lane's event adds.
  module _ (w : Width) (es : Point → Fin (lanes w) → List Emission) where
    private
      Ls : List (Fin (lanes w))
      Ls = allFin (lanes w)

      added-lanes : ∀ s → Part p n s → ℚ
      added-lanes s c =
        Sum.reduce (λ u → Sum.reduce (λ l → adds s needed u (laneOf w 0 l) c (es u l)) Ls) us

      -- The totals of a lane are those of its own event.
      own-total : ∀ {f} l b
                → added-lanes (perEvent (lanes w) f) (total (l , b))
                  ≡ totalOf (perEvent (lanes w) f) b (λ u → es u l)
      own-total {f} l b = Sum.reduce-cong each-universe us
        where
          s = perEvent (lanes w) f

          part : Point → Fin (lanes w) → ℚ
          part u l′ = adds {p} {n} s needed u (laneOf w 0 l′) (total (l , b)) (es u l′)

          mine : ∀ u → part u l ≡ Sum.reduce (contribTotal {p} {n} s needed u b) (es u l)
          mine u =
            cong (λ x → Sum.reduce (λ e → if x then contribTotal {p} {n} s needed u b e else 0ℚ)
                                   (es u l))
                 (trans (cong (toℕ l ≡ᵇ_) (own-lane w l)) (≡ᵇ-refl (toℕ l)))

          others : ∀ u l′ → l′ ≢ l → part u l′ ≡ 0ℚ
          others u l′ d =
            trans (cong (λ x → Sum.reduce (λ e → if x then contribTotal {p} {n} s needed u b e
                                                else 0ℚ) (es u l′))
                        (trans (cong (toℕ l ≡ᵇ_) (own-lane w l′))
                               (≡ᵇ-≢ (toℕ l) (toℕ l′) (λ e → d (sym (FinP.toℕ-injective e))))))
                  (Sum.reduce-zero (λ _ → refl) (es u l′))

          each-universe : ∀ u → Sum.reduce (part u) Ls
                              ≡ Sum.reduce (contribTotal {p} {n} s needed u b) (es u l)
          each-universe u =
            trans (Sum.reduce-only (part u) (UniqueP.allFin⁺ (lanes w)) (∈-allFin l)
                                   (λ l′ _ → others u l′))
                  (mine u)

    -- Nothing is summed per event if no histogram is marked.
    total-none : ∀ b es′ → totalOf none b es′ ≡ 0ℚ
    total-none b es′ =
      Sum.reduce-zero (λ u → Sum.reduce-zero (nothing-to b u) (es′ u)) us
      where
        gone : ∀ x → (if x then 0ℚ else 0ℚ) ≡ 0ℚ
        gone true  = refl
        gone false = refl

        nothing-to : ∀ b u e → contribTotal {p} {n} none needed u b e ≡ 0ℚ
        nothing-to b u (emission moments _ _ _) = gone _
        nothing-to b u (emission counts _ _ _)  = refl

    end-iteration
      : ∀ {s} → Fits w s → ∀ t (σ₀ σ : ⟦ StateObj p n s ⟧ₒ) → Past {p} {n} s t σ₀
      → (∀ c → readAt s (suc t) σ c ≡ readAt s (suc t) σ₀ c + added-lanes s c)
      → ∀ c → read (proj₁ σ) c
              ≡ read (proj₁ σ₀) c + Sum.reduce (λ l → gainedFrom s c (λ u → es u l)) Ls
    end-iteration {s} fit t σ₀ σ past added c =
      trans (settle s (suc t) σ c)
        (trans (cong₂ _+_
                  (trans (added (out c)) (cong₂ _+_ (settled-start s t σ₀ past c)
                                                    (Sum.reduce-swap fills us Ls)))
                  (squared fit σ₀ σ past added c))
          (trans (ℚP.+-assoc (read (proj₁ σ₀) c) _ _)
                 (cong (read (proj₁ σ₀) c +_)
                       (sym (Sum.reduce-∙ (λ l → Sum.reduce (λ u → fills u l) us)
                                          (λ l → squareOf c (λ b → totalOf s b (λ u → es u l)))
                                          Ls)))))
      where
        fills : Point → Fin (lanes w) → ℚ
        fills u l = Sum.reduce (contribOut s needed u c) (es u l)

        squared
          : ∀ {s} → Fits w s → (σ₀ σ : ⟦ StateObj p n s ⟧ₒ) → Past {p} {n} s t σ₀
          → (∀ c → readAt s (suc t) σ c ≡ readAt s (suc t) σ₀ c + added-lanes s c)
          → ∀ c → owed {p} {n} s (suc t) (proj₂ σ) c
                  ≡ Sum.reduce (λ l → squareOf c (λ b → totalOf s b (λ u → es u l))) Ls
        squared no-scratch σ₀ σ past added (cutCell _) = sym (Sum.reduce-zero (λ _ → refl) Ls)
        squared own-lanes σ₀ σ past added (cutCell _) = sym (Sum.reduce-zero (λ _ → refl) Ls)
        squared no-scratch σ₀ σ past added (histCell (vh , (b , k))) =
          sym (Sum.reduce-zero
                 (λ l → trans (cong (λ y → atSquare k (y * y)) (total-none (vh , b) (λ u → es u l)))
                              (atSquare-0 k)) Ls)
        squared (own-lanes {f}) σ₀ σ past added (histCell (vh , (b , k))) =
          trans (cong (atSquare k) (Sum.reduce-cong (λ l → cong (λ y → y * y) (lane-total l)) Ls))
                (atSquare-reduce k _ Ls)
          where
            S = perEvent (lanes w) f

            lane-total : ∀ l → readAt {p} {n} S (suc t) σ (total (l , (vh , b)))
                               ≡ totalOf S (vh , b) (λ u → es u l)
            lane-total l =
              trans (added (total (l , (vh , b))))
                (trans (cong₂ _+_ (total-start {p} {n} {lanes w} {f} t σ₀ past (l , (vh , b)))
                                  (own-total l (vh , b)))
                       (ℚP.+-identityˡ _))

-- What an event adds does not depend on how many lanes the scratch has.
module _ {p : Plan} {n : ℕ} (needed : (s : Summary) → Site s → Point → Bool)
         (us : List Point) {L L′ : ℕ} {f : String → Bool} where

  lanes-irrelevant
    : ∀ (c : Cell p n) es
    → gainedFrom needed us (perEvent L f) c es ≡ gainedFrom needed us (perEvent L′ f) c es
  lanes-irrelevant (cutCell c) es =
    cong (_+ 0ℚ) (Sum.reduce-cong (λ u → Sum.reduce-cong (same u) (es u)) us)
    where
      same : ∀ u e → contribOut {p} {n} (perEvent L f) needed u (cutCell c) e
                     ≡ contribOut {p} {n} (perEvent L′ f) needed u (cutCell c) e
      same u (emission counts _ _ _)  = refl
      same u (emission moments _ _ _) = refl
  lanes-irrelevant (histCell (vh , (b , k))) es =
    cong₂ (λ x y → x + atSquare k (y * y))
      (Sum.reduce-cong (λ u → Sum.reduce-cong (same (λ m x → momentAt k (perFill m x)) u) (es u)) us)
      (Sum.reduce-cong (λ u → Sum.reduce-cong (same toTotal u) (es u)) us)
    where
      same : ∀ g u e → atBin {p} {n} (perEvent L f) needed u g (vh , b) e
                       ≡ atBin {p} {n} (perEvent L′ f) needed u g (vh , b) e
      same g u (emission counts _ _ _)  = refl
      same g u (emission moments _ _ _) = refl

module _ (env : Env) {Γ : Schema} {event : ℕ → Event Γ} (st : Stores env event)
         (w : Width) (a : Analysis Γ) where
  open Interpret (gens env) using () renaming (⟦_⟧ to sem)
  open Stores st

  private
    p : Plan
    p = planOf a

    n : ℕ
    n = nCuts a

    vs : List Point
    vs = planVars p

    s : Scratch
    s = scratchOf w a

    program : Program Γ
    program = elaborate a

    Ls : List (Fin (lanes w))
    Ls = allFin (lanes w)

    Out : Set
    Out = ⟦ OutObj p n ⟧ₒ

    State′ : Set
    State′ = ⟦ StateObj p n s ⟧ₒ

    emits : Point → Event Γ → List Emission
    emits u e = run u (row e) (weight e) program

    default≢nominal : ∀ {π} → π ∈ vs → nominal ≢ π
    default≢nominal = All.lookup (nominal∉defaultPoints a)

  -- The events that iterations `is` work on.
  events : List ℕ → List (Event Γ)
  events = concatMap (λ i → map (λ l → event (eventAt w i l)) Ls)

  -- The body, iterated from stamp `t`.
  steps : ℕ → State′ → List ℕ → State′
  steps t σ []       = σ
  steps t σ (i ∷ is) = steps (suc t) (sem (updateOf w a) ((i , (t , 0)) , σ)) is

  -- The kernel: the first stamp is 1, and the scratch is the call's own.
  loop : Out → List ℕ → Out
  loop o is = proj₁ (steps 1 (o , blank p s) is)

  -- Copy nominal into the slots the loop leaves empty (`emitFinalize`).
  finalize : Out → Cell p n → ℚ
  finalize (h , c) (histCell ((v , j) , bk)) =
    if does ((toℕ v , toℕ j) ∈²? nominalCopies a) then h ((zero , j) , bk) else h ((v , j) , bk)
  finalize (h , c) (cutCell ((v , k) , f)) =
    if does (toℕ v ∈? cutCopies a) then c ((zero , k) , f) else c ((v , k) , f)

  --------------------------------------------------------------------------
  -- One iteration, then the loop
  --------------------------------------------------------------------------

  -- What one event adds to a cell.
  gained : Cell p n → Event Γ → ℚ
  gained c e = gainedFrom (neededBy a) (universes vs) s c (λ u → emits u e)

  private
    at : ℕ → Fin (lanes w) → Event Γ
    at i l = event (eventAt w i l)

    lanePart : Point → Part p n s → ℕ → Fin (lanes w) → ℚ
    lanePart u c i l = adds s (neededBy a) u (laneOf w 0 l) c (emits u (at i l))

    masked-root : ∀ u i c l → added env st w p n s (neededBy a) program (rootCtx w u) i 0 c l
                            ≡ lanePart u c i l
    masked-root u i c l =
      cong₂ (λ m x → if m then adds s (neededBy a) u (laneOf w 0 l) c
                                    (run u (row (at i l)) x program) else 0ℚ)
            (root-mask w) (trans (root-weight w) (storesWgt _))
      where
        root-mask : ∀ w′ {l′} → maskAt w′ (sem (KernelCtx.kMask (rootCtx w′ u)) i) l′ ≡ true
        root-mask one       = refl
        root-mask (batch B) = refl
        root-weight : ∀ w′ {l′} → numAt w′ (sem (KernelCtx.kWeight (rootCtx w′ u)) i) l′
                                  ≡ Env.wgtCol env (eventAt w′ i l′)
        root-weight one {zero} = refl
        root-weight (batch B)  = refl

    iteration : List Point → Part p n s → ℕ → ℚ
    iteration us c i = Sum.reduce (λ u → Sum.reduce (lanePart u c i) Ls) us

    body-correct
      : ∀ us i t (σ : State′) c
      → readAt s t (sem (lowerUniverses w p n s (neededBy a) program us) ((i , (t , 0)) , σ)) c
        ≡ readAt s t σ c + iteration us c i
    body-correct []       i t σ c = sym (ℚP.+-identityʳ (readAt s t σ c))
    body-correct (u ∷ us) i t σ c =
      trans (body-correct us i t
               (sem (lowerProgram w p n s (neededBy a) program (rootCtx w u)) ((i , (t , 0)) , σ)) c)
        (trans (cong (_+ iteration us c i)
                  (trans (lower-correct env st w p n s (neededBy a) program (rootCtx w u) i t 0 σ c)
                         (cong (readAt s t σ c +_) (Sum.reduce-cong (masked-root u i c) Ls))))
               (ℚP.+-assoc (readAt s t σ c) _ _))

    body-past
      : ∀ us i t (σ : State′) → Past {p} {n} s t σ
      → Past {p} {n} s t (sem (lowerUniverses w p n s (neededBy a) program us) ((i , (t , 0)) , σ))
    body-past []       i t σ past = past
    body-past (u ∷ us) i t σ past =
      body-past us i t _
        (lower-past env st w p n s (neededBy a) program (rootCtx w u) i t 0 σ past)

    step-correct
      : ∀ i t (σ : State′) → Past {p} {n} s t σ → ∀ c
      → read (proj₁ (sem (updateOf w a) ((i , (suc t , 0)) , σ))) c
        ≡ read (proj₁ σ) c + Sum.reduce (λ l → gained c (at i l)) Ls
    step-correct i t σ past =
      end-iteration (neededBy a) (universes vs) w (λ u l → emits u (at i l)) (scratch-fits w a)
        t σ _ past (body-correct (universes vs) i (suc t) σ)

  -- Whatever is in the scratch, if its stamps are earlier, the loop adds to
  -- each cell what each of its events does.
  steps-correct
    : ∀ is t (σ : State′) → Past {p} {n} s t σ → ∀ c
    → read (proj₁ (steps (suc t) σ is)) c
      ≡ read (proj₁ σ) c + Sum.reduce (gained c) (events is)
  steps-correct []       t σ past c = sym (ℚP.+-identityʳ _)
  steps-correct (i ∷ is) t σ past c =
    trans (steps-correct is (suc t) σ′
             (body-past (universes vs) i (suc t) σ (Past-suc s t σ past)) c)
      (trans (cong (_+ Sum.reduce (gained c) (events is)) (step-correct i t σ past c))
        (trans (ℚP.+-assoc (read (proj₁ σ) c) _ _)
               (cong (read (proj₁ σ) c +_) (sym joined))))
    where
      σ′ = sem (updateOf w a) ((i , (suc t , 0)) , σ)

      joined : Sum.reduce (gained c) (events (i ∷ is))
               ≡ Sum.reduce (λ l → gained c (at i l)) Ls + Sum.reduce (gained c) (events is)
      joined = trans (Sum.reduce-++ (gained c) (map (at i) Ls) (events is))
                     (cong (_+ Sum.reduce (gained c) (events is))
                           (Sum.reduce-map (gained c) (at i) Ls))

  loop-correct
    : ∀ is (o : Out) c
    → read (loop o is) c ≡ read o c + Sum.reduce (gained c) (events is)
  loop-correct is o = steps-correct is 0 (o , blank p s) (blank-past s o)

  -- The same holds of the SSA code that is printed: `agda-mlir` proves code
  -- generation and CSE preserve the meaning.
  printed-correct
    : ∀ (i t : ℕ) (σ : State′) (leaves : _)
    → toS leaves ≡ ((i , (t , 0)) , σ)
    → toS (CodegenCorrect.Correct.Sem (gens env) (CSE.cseC (emit (updateOf w a))) leaves)
      ≡ sem (updateOf w a) ((i , (t , 0)) , σ)
  printed-correct i t σ leaves q =
    trans (CSE.Correct.cse-correct V (gens env) (updateOf w a) leaves)
          (cong (sem (updateOf w a)) q)

  --------------------------------------------------------------------------
  -- The kernel and finalize together
  --------------------------------------------------------------------------

  private
    -- What the emissions of an analysis satisfy.
    Planned : String × Axis → Set
    Planned s = MemHist (proj₁ s) (planHists p) × nonEmpty (proj₂ s) ≡ true

    planned : NonEmptyAxes a → ∀ u e → All (OnFill Planned) (emits u e)
    planned ne u e = All.map (λ { {x} q → good x q }) (run-sites program u (row e) (weight e))
      where
        good : ∀ x → OnFill (_∈ histSites program) x → OnFill Planned x
        good (emission moments s i y) m = sites-planned program m , All.lookup ne m
        good (emission counts _ _ _)  _ = tt

    -- Sums that agree emission by emission agree.
    cong-emissions : ∀ {f g : Emission → ℚ} {Q : Emission → Set}
                   → (∀ e → Q e → f e ≡ g e) → ∀ {es} → All Q es
                   → Sum.reduce f es ≡ Sum.reduce g es
    cong-emissions h []       = refl
    cong-emissions h (q ∷ qs) = cong₂ _+_ (h _ q) (cong-emissions h qs)

    -- Only the point whose slot it is contributes to a cell.
    only : ∀ {u} → u ∈ universes vs → (g : Point → ℚ)
         → (∀ u′ → u′ ∈ universes vs → findVarIdx u′ vs ≢ findVarIdx u vs → g u′ ≡ 0ℚ)
         → Sum.reduce g (universes vs) ≡ g u
    only u∈ g other =
      Sum.reduce-only g (universes-unique (nominal∉defaultPoints a) (defaultPoints-unique a)) u∈
        (λ u′ u′∈ d → other u′ u′∈ (λ e → d (slot-injective u′∈ u∈ e)))

    nominal∈ : nominal ∈ universes vs
    nominal∈ = Data.List.Relation.Unary.Any.here refl
      where import Data.List.Relation.Unary.Any

  -- What every cell of `o` holds once the events `es` have been added to
  -- zeroed buffers.
  Filled : Out → List (Event Γ) → Set
  Filled o es = ∀ c → read o c ≡ Sum.reduce (gained c) es

  loop-filled : ∀ (o₀ : Out) → (∀ c → read o₀ c ≡ 0ℚ) → ∀ is → Filled (loop o₀ is) (events is)
  loop-filled o₀ zeroed is c =
    trans (loop-correct is o₀ c)
      (trans (cong (_+ _) (zeroed c)) (ℚP.+-identityˡ _))

  -- `finalize` on any buffers that hold the events `es`, however they were
  -- filled.
  module _ (nonempty : NonEmptyAxes a) (o : Out) (es : List (Event Γ))
           (filled : Filled o es) where

    ------------------------------------------------------------------------
    -- Histograms
    ------------------------------------------------------------------------

    module _ {path ax} (h∈ : (path , ax) ∈ planHists p)
             (j : Fin (nHistSlots p)) (at-j : toℕ j ≡ findHistIdx path (planHists p))
             (b : Fin (nBinSlots p)) (k : Fin 3) where
      private
        member : MemHist path (planHists p)
        member = Data.List.Relation.Unary.Any.map (cong proj₁) h∈
          where import Data.List.Relation.Unary.Any

        cell : Fin (nVarSlots p) → Cell p n
        cell v = histCell ((v , j) , (b , k))

        bins : Point → BinMoments ℚ
        bins u = binState path (toℕ b) (runEvents u program es)

        -- What one event adds up to in the bin.
        bin : Point → Event Γ → BinMoments ℚ
        bin u e = histState path (toℕ b) (emits u e)

        need : Point → Bool
        need u = neededBy a moments (path , ax) u

        need-path : ∀ ax′ u → neededBy a moments (path , ax′) u ≡ need u
        need-path ax′ []      = refl
        need-path ax′ (_ ∷ _) = refl

        marked : Bool
        marked = marks s path

        -- The kernels add several functions of the emissions of a bin: those
        -- of its moments that are summed over fills, and the event's total.
        module Reading (g : Bool → BinMoments ℚ → ℚ)
                       (g-ε : ∀ m → g m (Reducer.ε momentsR) ≡ 0ℚ)
                       (g-+ : ∀ m x y → g m (Reducer._∙_ momentsR x y) ≡ g m x + g m y) where

         reads : Point → Fin (nVarSlots p) → Emission → ℚ
         reads u v = atBin {p} {n} s (neededBy a) u g ((v , j) , b)

         -- One emission, at the cell of this histogram at point `u`.
         one-emission
          : ∀ u v → toℕ v ≡ findVarIdx u vs → ∀ e → OnFill Planned e
          → reads u v e ≡ (if need u then g marked (pickHist path (toℕ b) e) else 0ℚ)
         one-emission u v at-v (emission counts _ _ _) _ = sym (zero-if (need u))
          where
            zero-if : ∀ x → (if x then g marked (Reducer.ε momentsR) else 0ℚ) ≡ 0ℚ
            zero-if true  = g-ε marked
            zero-if false = refl
         one-emission u v at-v (emission moments (q , ax′) i x) (q∈ , ne)
          rewrite ne | at-v | ≡ᵇ-refl (findVarIdx u vs) | at-j
          = split (q StrP.≟ path)
          where
            idx = findHistIdx path (planHists p)

            picked : Bool → ℚ
            picked s = if need u
                       then g marked (if s ∧ (i ≡ᵇ toℕ b) then x else Reducer.ε momentsR)
                       else 0ℚ

            -- The emission is of this histogram, or of one in another slot.
            split : Dec (q ≡ path)
                  → (if neededBy a moments (q , ax′) u
                          ∧ (idx ≡ᵇ findHistIdx q (planHists p)) ∧ (toℕ b ≡ᵇ i)
                     then g (marks s q) x else 0ℚ)
                    ≡ picked (sameHist q path)
            split (yes refl) =
              trans (cong₂ (λ d s → if d ∧ s ∧ (toℕ b ≡ᵇ i) then g marked x else 0ℚ)
                           (need-path ax′ u) (≡ᵇ-refl idx))
                (trans (cong (λ e → if need u ∧ e then g marked x else 0ℚ)
                             (≡ᵇ-sym (toℕ b) i))
                  (trans (hit (need u) (i ≡ᵇ toℕ b))
                         (cong picked (sym (dec-true (q StrP.≟ q) refl)))))
              where
                hit : ∀ d e → (if d ∧ e then g marked x else 0ℚ)
                              ≡ (if d then g marked (if e then x else Reducer.ε momentsR) else 0ℚ)
                hit false e     = refl
                hit true  true  = refl
                hit true  false = sym (g-ε marked)
            split (no q≢path) =
              trans (cong (λ h → if neededBy a moments (q , ax′) u ∧ h ∧ (toℕ b ≡ᵇ i)
                                 then g (marks s q) x else 0ℚ)
                          (≡ᵇ-≢ _ _ (λ e → q≢path (sym (histIdx-injective member q∈ e)))))
                (trans (cong (λ z → if z then g (marks s q) x else 0ℚ)
                             (∧-false (neededBy a moments (q , ax′) u)))
                  (trans (sym (zero-if (need u)))
                         (cong picked (sym (dec-false (q StrP.≟ path) q≢path)))))
              where
                zero-if : ∀ d → (if d then g marked (Reducer.ε momentsR) else 0ℚ) ≡ 0ℚ
                zero-if true  = g-ε marked
                zero-if false = refl

         here-only
          : ∀ u → u ∈ universes vs → ∀ v → toℕ v ≡ findVarIdx u vs → ∀ e
          → Sum.reduce (λ u′ → Sum.reduce (reads u′ v) (emits u′ e)) (universes vs)
            ≡ (if need u then g marked (bin u e) else 0ℚ)
         here-only u u∈ v at-v e =
          trans (only u∈ (λ u′ → Sum.reduce (reads u′ v) (emits u′ e)) elsewhere)
            (trans (cong-emissions (one-emission u v at-v) (planned nonempty u e))
                   (gathered (need u)))
          where
            gathered : ∀ d
              → Sum.reduce (λ e → if d then g marked (pickHist path (toℕ b) e) else 0ℚ) (emits u e)
                ≡ (if d then g marked (bin u e) else 0ℚ)
            gathered false = Sum.reduce-zero (λ _ → refl) (emits u e)
            gathered true  =
              sym (Moments.reduce-hom _+_ 0ℚ (g marked) (g-ε marked) (g-+ marked)
                     (pickHist path (toℕ b)) (emits u e))

            elsewhere : ∀ u′ → u′ ∈ universes vs → findVarIdx u′ vs ≢ findVarIdx u vs
                      → Sum.reduce (reads u′ v) (emits u′ e) ≡ 0ℚ
            elsewhere u′ _ d = Sum.reduce-zero zero-at (emits u′ e)
              where
                zero-at : ∀ e → reads u′ v e ≡ 0ℚ
                zero-at (emission counts _ _ _) = refl
                zero-at (emission moments (q , ax′) i x)
                  rewrite at-v | ≡ᵇ-≢ (findVarIdx u vs) (findVarIdx u′ vs) (λ e → d (sym e))
                        | ∧-false (nonEmpty ax′)
                        | ∧-false (neededBy a moments (q , ax′) u′) = refl

        module Filling = Reading (λ m x → momentAt k (perFill m x))
          (λ m → trans (cong (momentAt k) (perFill-ε m)) (momentAt-ε k))
          (λ m x y → trans (cong (momentAt k) (perFill-+ m x y))
                           (momentAt-+ k (perFill m x) (perFill m y)))
        module Totalling = Reading toTotal toTotal-ε toTotal-+

        -- An event that does not fill the bin twice has the same square either
        -- way.
        once-same : marked ≡ false → ∀ u e → endBin (bin u e) ≡ bin u e
        once-same q u e =
          trans (sym (Moments.identityʳ (endBin (bin u e))))
            (trans (binState-checked a path (unmarked-once w a path q) u (toℕ b) (e ∷ []))
                   (cong (histState path (toℕ b)) (++-identityʳ (emits u e))))

        -- What one event adds to the slot of point `u`: its total, ended.
        one-event
          : ∀ u → u ∈ universes vs → ∀ v → toℕ v ≡ findVarIdx u vs → ∀ e
          → gained (cell v) e ≡ (if need u then momentAt k (endBin (bin u e)) else 0ℚ)
        one-event u u∈ v at-v e =
          trans (cong₂ (λ x y → x + atSquare k (y * y))
                       (Filling.here-only u u∈ v at-v e) (Totalling.here-only u u∈ v at-v e))
                (settling (need u))
          where
            settling : ∀ d
              → (if d then momentAt k (perFill marked (bin u e)) else 0ℚ)
                  + atSquare k ((if d then toTotal marked (bin u e) else 0ℚ)
                                 * (if d then toTotal marked (bin u e) else 0ℚ))
                ≡ (if d then momentAt k (endBin (bin u e)) else 0ℚ)
            settling true  = ended marked k (bin u e) (λ q → once-same q u e)
            settling false = trans (ℚP.+-identityˡ _) (atSquare-0 k)

        -- The loop's value in the slot of point `u`.
        looped
          : ∀ u → u ∈ universes vs → ∀ v → toℕ v ≡ findVarIdx u vs
          → read o (cell v) ≡ (if need u then momentAt k (bins u) else 0ℚ)
        looped u u∈ v at-v =
          trans (filled (cell v))
            (trans (Sum.reduce-cong (one-event u u∈ v at-v) es) (gathered (need u)))
          where
            gathered : ∀ d
              → Sum.reduce (λ e → if d then momentAt k (endBin (bin u e)) else 0ℚ) es
                ≡ (if d then momentAt k (bins u) else 0ℚ)
            gathered false = Sum.reduce-zero (λ _ → refl) es
            gathered true  =
              sym (trans (cong (momentAt k)
                            (Moments.reduce-map (λ xs → endBin (histState path (toℕ b) xs))
                                                (emits u) es))
                         (Moments.reduce-hom _+_ 0ℚ (momentAt k) (momentAt-ε k) (momentAt-+ k)
                            (λ e → endBin (bin u e)) es))

        -- Is the slot one that finalize fills?
        copied : ∀ u → u ∈ universes vs → need u ≡ false
               → (findVarIdx u vs , findHistIdx path (planHists p)) ∈ nominalCopies a
        copied π@(_ ∷ _) u∈ q = nominalCopies-complete a (∈-universes (λ ()) u∈) h∈ q

        not-copied : ∀ u → u ∈ universes vs → need u ≡ true
                   → (findVarIdx u vs , findHistIdx path (planHists p)) ∈ nominalCopies a
                   → Data.Empty.⊥
        not-copied u u∈ q m with nominalCopies-sound a m
        ... | y , (q′ , ax′) , y∈ , h′∈ , miss , same
          with ,-injective same
        ... | at-v , at-h
          with slot-injective {π = u} {π′ = y} u∈ (run∈ y∈) at-v
             | histIdx-injective {k = path} {j = q′} member
                 (Data.List.Relation.Unary.Any.map (cong proj₁) h′∈) at-h
          where
            import Data.List.Relation.Unary.Any
            run∈ : ∀ {y} → y ∈ vs → y ∈ universes vs
            run∈ = Data.List.Relation.Unary.Any.there
        ... | refl | refl
          with trans (sym (needed u (default≢nominal y∈) q)) miss
          where
            needed : ∀ π → nominal ≢ π → need π ≡ true → reaches a π path ≡ true
            needed []      ≢nominal _ = ⊥-elim (≢nominal refl)
            needed (_ ∷ _) _        t = t
        ... | ()

      final-bin
        : ∀ u → u ∈ universes vs → ∀ v → toℕ v ≡ findVarIdx u vs
        → finalize o (cell v) ≡ momentAt k (bins u)
      final-bin u u∈ v at-v =
        choose ((toℕ v , toℕ j) ∈²? nominalCopies a) (need u) refl
        where
          here-slot : (toℕ v , toℕ j) ≡ (findVarIdx u vs , findHistIdx path (planHists p))
          here-slot = cong₂ _,_ at-v at-j

          choose : ∀ (d : Dec ((toℕ v , toℕ j) ∈ nominalCopies a)) x → need u ≡ x
                 → (if does d then proj₁ o ((zero , j) , (b , k))
                    else proj₁ o ((v , j) , (b , k)))
                   ≡ momentAt k (bins u)
          choose (yes m) true q =
            ⊥-elim (not-copied u u∈ q (subst (_∈ nominalCopies a) here-slot m))
          choose (no ¬m) false q =
            ⊥-elim (¬m (subst (_∈ nominalCopies a) (sym here-slot) (copied u u∈ q)))
          choose (no _) true q =
            trans (looped u u∈ v at-v)
                  (cong (λ x → if x then momentAt k (bins u) else 0ℚ) q)
          choose (yes _) false q =
            trans (looped nominal nominal∈ zero refl)
                  (cong (momentAt k) (sym (unreached u q)))
            where
              unreached : ∀ u′ → need u′ ≡ false → bins u′ ≡ bins nominal
              unreached π@(_ ∷ _) miss =
                bin-unreached a π path miss (toℕ b) es

    ------------------------------------------------------------------------
    -- Cutflow
    ------------------------------------------------------------------------

    module _ (j : Fin n) (f : Fin 4) where
      private
        cell : Fin (nVarSlots p) → Cell p n
        cell v = cutCell ((v , j) , f)

        line : Point → Counts
        line u = cutState (toℕ j) (runStream u program es)

        need : Point → Bool
        need u = neededBy a counts 0 u

        need-row : ∀ r u → neededBy a counts r u ≡ need u
        need-row r []      = refl
        need-row r (_ ∷ _) = refl

        one-emission
          : ∀ u v → toℕ v ≡ findVarIdx u vs → ∀ e
          → contribOut s (neededBy a) u (cell v) e
            ≡ (if need u then fieldAt f (pickCut (toℕ j) e) else 0ℚ)
        one-emission u v at-v (emission moments _ _ _) = sym (zero-if (need u))
          where
            zero-if : ∀ x → (if x then fieldAt f (Reducer.ε countsR) else 0ℚ) ≡ 0ℚ
            zero-if true  = fieldAt-ε f
            zero-if false = refl
        one-emission u v at-v (emission counts r i x)
          rewrite need-row r u | at-v | ≡ᵇ-refl (findVarIdx u vs) | ≡ᵇ-sym (toℕ j) r
          = body (need u) (r ≡ᵇ toℕ j)
          where
            body : ∀ d e → (if d ∧ e then fieldAt f x else 0ℚ)
                           ≡ (if d then fieldAt f (if e then x else Reducer.ε countsR) else 0ℚ)
            body false e     = refl
            body true  true  = refl
            body true  false = sym (fieldAt-ε f)

        emitted : Point → Cell p n → List Emission → ℚ
        emitted u c = Sum.reduce (contribOut s (neededBy a) u c)

        one-universe
          : ∀ u v → toℕ v ≡ findVarIdx u vs
          → emitted u (cell v) (runStream u program es)
            ≡ (if need u then fieldAt f (line u) else 0ℚ)
        one-universe u v at-v =
          trans (Sum.reduce-cong (one-emission u v at-v) (runStream u program es))
                (gathered (need u))
          where
            gathered : ∀ d
              → Sum.reduce (λ e → if d then fieldAt f (pickCut (toℕ j) e) else 0ℚ)
                  (runStream u program es)
                ≡ (if d then fieldAt f (line u) else 0ℚ)
            gathered false = Sum.reduce-zero (λ _ → refl) (runStream u program es)
            gathered true  =
              sym (Cuts.reduce-hom _+_ 0ℚ (fieldAt f) (fieldAt-ε f) (fieldAt-+ f)
                     (pickCut (toℕ j)) (runStream u program es))

        -- No square is added to a cutflow cell.
        by-universe
          : ∀ v → Sum.reduce (gained (cell v)) es
                  ≡ Sum.reduce (λ u → emitted u (cell v) (runStream u program es)) (universes vs)
        by-universe v =
          trans (Sum.reduce-cong
                   (λ e → ℚP.+-identityʳ
                            (Sum.reduce (λ u → emitted u (cell v) (emits u e)) (universes vs))) es)
            (trans (Sum.reduce-swap (λ e u → emitted u (cell v) (emits u e)) es (universes vs))
                   (Sum.reduce-cong
                      (λ u → sym (Sum.reduce-concatMap (contribOut s (neededBy a) u (cell v))
                                                       (emits u) es))
                      (universes vs)))

        looped
          : ∀ u → u ∈ universes vs → ∀ v → toℕ v ≡ findVarIdx u vs
          → read o (cell v) ≡ (if need u then fieldAt f (line u) else 0ℚ)
        looped u u∈ v at-v =
          trans (trans (filled (cell v)) (by-universe v))
            (trans (only u∈ (λ u′ → emitted u′ (cell v) (runStream u′ program es)) elsewhere)
                   (one-universe u v at-v))
          where
            elsewhere : ∀ u′ → u′ ∈ universes vs → findVarIdx u′ vs ≢ findVarIdx u vs
                      → emitted u′ (cell v) (runStream u′ program es) ≡ 0ℚ
            elsewhere u′ _ d =
              Sum.reduce-zero zero-at (runStream u′ program es)
              where
                zero-at : ∀ e → contribOut s (neededBy a) u′ (cell v) e ≡ 0ℚ
                zero-at (emission moments _ _ _) = refl
                zero-at (emission counts r i x)
                  rewrite at-v | ≡ᵇ-≢ (findVarIdx u vs) (findVarIdx u′ vs) (λ e → d (sym e))
                        | ∧-false (neededBy a counts r u′) = refl

        copied : ∀ u → u ∈ universes vs → need u ≡ false → findVarIdx u vs ∈ cutCopies a
        copied π@(_ ∷ _) u∈ q = cutCopies-complete a (∈-universes (λ ()) u∈) q

        not-copied : ∀ u → u ∈ universes vs → need u ≡ true
                   → findVarIdx u vs ∈ cutCopies a → Data.Empty.⊥
        not-copied u u∈ q m with cutCopies-sound a m
        ... | y , y∈ , miss , at-v with slot-injective {π = u} {π′ = y} u∈ (run∈ y∈) at-v
          where
            run∈ : ∀ {y} → y ∈ vs → y ∈ universes vs
            run∈ = Data.List.Relation.Unary.Any.there
              where import Data.List.Relation.Unary.Any
        ... | refl with trans (sym (needed u (default≢nominal y∈) q)) miss
          where
            needed : ∀ π → nominal ≢ π → need π ≡ true → selects π a ≡ true
            needed []      ≢nominal _ = ⊥-elim (≢nominal refl)
            needed (_ ∷ _) _        t = t
        ... | ()

      final-cut
        : ∀ u → u ∈ universes vs → ∀ v → toℕ v ≡ findVarIdx u vs
        → finalize o (cell v) ≡ fieldAt f (line u)
      final-cut u u∈ v at-v = choose (toℕ v ∈? cutCopies a) (need u) refl
        where
          choose : ∀ (d : Dec (toℕ v ∈ cutCopies a)) x → need u ≡ x
                 → (if does d then proj₂ o ((zero , j) , f)
                    else proj₂ o ((v , j) , f))
                   ≡ fieldAt f (line u)
          choose (yes m) true q =
            ⊥-elim (not-copied u u∈ q (subst (_∈ cutCopies a) at-v m))
          choose (no ¬m) false q =
            ⊥-elim (¬m (subst (_∈ cutCopies a) (sym at-v) (copied u u∈ q)))
          choose (no _) true q =
            trans (looped u u∈ v at-v)
                  (cong (λ x → if x then fieldAt f (line u) else 0ℚ) q)
          choose (yes _) false q =
            trans (looped nominal nominal∈ zero refl)
                  (cong (fieldAt f) (sym (unselected u q)))
            where
              unselected : ∀ u′ → need u′ ≡ false → line u′ ≡ line nominal
              unselected π@(_ ∷ _) miss = core-unselected a π miss (toℕ j) es

  --------------------------------------------------------------------------
  -- One loop over zeroed buffers
  --------------------------------------------------------------------------

  module _ (nonempty : NonEmptyAxes a) (o₀ : Out) (zeroed : ∀ c → read o₀ c ≡ 0ℚ)
           (is : List ℕ) where

    module _ {path ax} (h∈ : (path , ax) ∈ planHists p)
             (j : Fin (nHistSlots p)) (at-j : toℕ j ≡ findHistIdx path (planHists p))
             (b : Fin (nBinSlots p)) (k : Fin 3) where

      -- Every cell of a histogram is that of its bin, squares per event
      -- included, whatever the analysis.
      kernel-bin
        : ∀ u → u ∈ universes vs → ∀ v → toℕ v ≡ findVarIdx u vs
        → finalize (loop o₀ is) (histCell ((v , j) , (b , k)))
          ≡ momentAt k (binState path (toℕ b) (runEvents u program (events is)))
      kernel-bin =
        final-bin nonempty (loop o₀ is) (events is) (loop-filled o₀ zeroed is) h∈ j at-j b k

    module _ (j : Fin n) (f : Fin 4) where

      kernel-cut
        : ∀ u → u ∈ universes vs → ∀ v → toℕ v ≡ findVarIdx u vs
        → finalize (loop o₀ is) (cutCell ((v , j) , f))
          ≡ fieldAt f (cutState (toℕ j) (runStream u program (events is)))
      kernel-cut =
        final-cut nonempty (loop o₀ is) (events is) (loop-filled o₀ zeroed is) j f

------------------------------------------------------------------------
-- Two kernels on the same buffers
------------------------------------------------------------------------

-- A harness runs the kernel of one width over part of the events and that of
-- another, say the scalar one, over the rest. The buffers then hold all of them.
module _ (env : Env) {Γ : Schema} {event : ℕ → Event Γ} (st : Stores env event)
         (a : Analysis Γ) (w w′ : Width) where

  loop-split
    : ∀ o₀ → (∀ c → read o₀ c ≡ 0ℚ) → ∀ is is′
    → Filled env st w a (loop env st w′ a (loop env st w a o₀ is) is′)
             (events env st w a is ++ events env st w′ a is′)
  loop-split o₀ zeroed is is′ c =
    trans (loop-correct env st w′ a is′ (loop env st w a o₀ is) c)
      (trans (cong₂ _+_ (loop-filled env st w a o₀ zeroed is c)
                        (Sum.reduce-cong (same-gain (fillsOnce a)) (events env st w′ a is′)))
             (sym (Sum.reduce-++ (gained env st w a c)
                                 (events env st w a is) (events env st w′ a is′))))
    where
      -- What an event adds does not depend on the lane it is in.
      same-gain
        : ∀ b e
        → gainedFrom (neededBy a) (universes (planVars (planOf a)))
            (if b then none else perEvent (lanes w′) (λ h → not (fillsOnceAt h a))) c
            (λ u → run u (row e) (weight e) (elaborate a))
          ≡ gainedFrom (neededBy a) (universes (planVars (planOf a)))
              (if b then none else perEvent (lanes w) (λ h → not (fillsOnceAt h a))) c
              (λ u → run u (row e) (weight e) (elaborate a))
      same-gain true  e = refl
      same-gain false e =
        lanes-irrelevant (neededBy a) (universes (planVars (planOf a)))
          {lanes w′} {lanes w} {λ h → not (fillsOnceAt h a)} c
          (λ u → run u (row e) (weight e) (elaborate a))

{-# OPTIONS --without-K --safe #-}

-- Pure lemmas for `HEP.MLIR.Trial.Correct`:
--   * `sameHist` / `sameKind` / `_≡ᵇ_` reflection;
--   * `sumsOf`, `sumSame`, and the `pairSum` loop lemma;
--   * `allSlots` properties (`bins-fold-place`, `slot-how`), `keptBy` bounds
--     from `HEP.Semantics.Bounded`, and `find` / `alive` soundness.
module HEP.MLIR.Trial.CorrectHelpers where

open import Axiom.UniquenessOfIdentityProofs using (module Decidable⇒UIP)
open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
import Data.Fin.Properties as FinP
open import Data.List.Base
  using (List; []; _∷_; [_]; _++_; map; concatMap; foldl; length; filterᵇ; applyUpTo)
import Data.List.Properties as LP
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _<_; _≤_; _≡ᵇ_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃)
open import Data.Rational.Base using (ℚ; 0ℚ) renaming (_+_ to _+ℚ_; _*_ to _*ℚ_)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
import Data.String.Properties as StrP
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Vec.Base using (Vec; []; _∷_; replicate; zipWith) renaming (lookup to lookupV)
import Data.Vec.Properties as VecP
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂; inspect) renaming ([_] to ⟦_⟧ⁱ)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Relation.Nullary.Decidable using (dec-true; dec-false)
open import Relation.Nullary.Negation.Core using (contradiction)

open import Syntax.Ty using (f64; index)
open import HEP.DSL.Types hiding (objects)
open import HEP.DSL.Analysis using (Analysis; empty; _∥_; module FreeAnalyses)
open import HEP.DSL.Dependence using (sameHist)
open import HEP.DSL.Generators
open import HEP.DSL.Output
  using (Outputˢ; Written; Cells; Condition; inputs; sums; keeps; cells; asWritten; histᵒ; tallyᵒ; foldᵒ)
open import HEP.DSL.Point using (Point)
open import HEP.DSL.Sites using (_≟ᵏ_)
open import HEP.Backend.Accumulation
  using (Kindᵒ; binsᵏ; rowᵏ; foldᵏ; kindᵒ; sameKind; Way; direct; carried; paired
        ; keepsOnce; counted; valuesAtMost; way)
open import HEP.Backend.Plan using (planOf; planHists)
open import HEP.DSL.Sites using (cutSites)
open import HEP.Semantics.Bounded
  using (filled-atMost; ticked-atMost; kept-atMost; filled-once; ticked-once; kept-once)
open import HEP.Semantics.Constructs using (gen-path)
open import HEP.Semantics.Expr using (evalExprs)
open import HEP.Semantics.Generators using (gen)
open import HEP.Semantics.Meaning using (meaning; meaning-none; meaning-∥; meaning-leaf; meaning-act)
open import HEP.Semantics.Output using (Record; keptʳ; ticked; at)
open import HEP.Semantics.Weighted using (_·_)
open import HEP.Semantics.Specification using (meaningEvent; filledAt; tickedAt; keptAt)
open import HEP.Semantics.Written using (size; cellOf; eachOf; inCell; sumsOf)
open import Data.List.Relation.Unary.All as All using (All)
open import Function.Base using (_∘_)
open import HEP.MLIR.Trial.Model using () renaming (at to cell)
open import HEP.MLIR.Trial.Lower
open import HEP.MLIR.Trial.Statement
  using (keptBy; LeafAt; hereˡ; leftˡ; rightˡ; underˡ; slotKey; Distinct; Checked)
open import HEP.MLIR.Trial.LayoutProps using (capOf)

open FreeAnalyses using (leaf; act)
open Slot

------------------------------------------------------------------------
-- Booleans, strings, kinds, and numbers
------------------------------------------------------------------------

sameHist-refl : ∀ s → sameHist s s ≡ true
sameHist-refl s = dec-true (s StrP.≟ s) refl

sameHist-sound : ∀ {s t} → sameHist s t ≡ true → s ≡ t
sameHist-sound {s} {t} p = go (s StrP.≟ t) p
  where
    go : ∀ {P : Set} (d : _) → Relation.Nullary.Decidable.Core.does d ≡ true → P
    go (yes x) _  = x
    go (no  _) ()

sameHist-false : ∀ {s t} → s ≢ t → sameHist s t ≡ false
sameHist-false {s} {t} ne = dec-false (s StrP.≟ t) ne

sameKind-refl : ∀ k → sameKind k k ≡ true
sameKind-refl binsᵏ = refl
sameKind-refl rowᵏ  = refl
sameKind-refl foldᵏ = refl

sameKind-sound : ∀ {k₁ k₂} → sameKind k₁ k₂ ≡ true → k₁ ≡ k₂
sameKind-sound {binsᵏ} {binsᵏ} _ = refl
sameKind-sound {rowᵏ}  {rowᵏ}  _ = refl
sameKind-sound {foldᵏ} {foldᵏ} _ = refl

sameKind-false : ∀ {k₁ k₂} → k₁ ≢ k₂ → sameKind k₁ k₂ ≡ false
sameKind-false {binsᵏ} {binsᵏ} ne = ⊥-elim (ne refl)
sameKind-false {rowᵏ}  {rowᵏ}  ne = ⊥-elim (ne refl)
sameKind-false {foldᵏ} {foldᵏ} ne = ⊥-elim (ne refl)
sameKind-false {binsᵏ} {rowᵏ}  _  = refl
sameKind-false {binsᵏ} {foldᵏ} _  = refl
sameKind-false {rowᵏ}  {binsᵏ} _  = refl
sameKind-false {rowᵏ}  {foldᵏ} _  = refl
sameKind-false {foldᵏ} {binsᵏ} _  = refl
sameKind-false {foldᵏ} {rowᵏ}  _  = refl

∧-true : ∀ {a b} → a ∧ b ≡ true → a ≡ true × b ≡ true
∧-true {true} p = refl , p

eqᵇ-true : ∀ {a b} → a ≡ b → (a ≡ᵇ b) ≡ true
eqᵇ-true {zero}  refl = refl
eqᵇ-true {suc a} refl = eqᵇ-true {a} refl

eqᵇ-false : ∀ {a b} → a ≢ b → (a ≡ᵇ b) ≡ false
eqᵇ-false {zero}  {zero}  ne = ⊥-elim (ne refl)
eqᵇ-false {zero}  {suc _} _  = refl
eqᵇ-false {suc _} {zero}  _  = refl
eqᵇ-false {suc a} {suc b} ne = eqᵇ-false (λ p → ne (cong suc p))

cell-idx-< : ∀ {sz K c} (j : Fin K) → c < sz → c * K + toℕ j < sz * K
cell-idx-< {sz} {K} {c} j c<sz =
  ℕP.<-≤-trans (ℕP.+-monoʳ-< (c * K) (FinP.toℕ<n j))
    (subst (_≤ sz * K) (ℕP.+-comm K (c * K)) (ℕP.*-monoˡ-≤ K c<sz))

∈-filter-⇒ : ∀ {A : Set} (p : A → Bool) {x xs} → x ∈ filterᵇ p xs → x ∈ xs
∈-filter-⇒ p {xs = y ∷ xs} m with p y
... | true  with m
...   | here eq  = here eq
...   | there m′ = there (∈-filter-⇒ p m′)
∈-filter-⇒ p {xs = y ∷ xs} m | false = there (∈-filter-⇒ p m)

∈-allSlots-computed : ∀ {Γ} (a : Analysis Γ) {v u o} → o ∈ Kernel.computed a v u → o ∈ Kernel.allSlots a
∈-allSlots-computed a {zero}  m = m
∈-allSlots-computed a {suc _} m = ∈-filter-⇒ _ m

distinct-filter : ∀ (f : Slot → Bool) {os} → Distinct os → Distinct (filterᵇ f os)
distinct-filter f {[]}     tt          = tt
distinct-filter f {o ∷ os} (dj , rest) with f o
... | true  = (λ o′ m → dj o′ (∈-filter-⇒ f m)) , distinct-filter f rest
... | false = distinct-filter f rest

distinct-computed : ∀ {Γ} (a : Analysis Γ) {v u} → Distinct (Kernel.allSlots a) → Distinct (Kernel.computed a v u)
distinct-computed a {zero}  d = d
distinct-computed a {suc _} d = distinct-filter _ d

------------------------------------------------------------------------
-- Vectors, `sumsOf`, `sumSame`, and the `pairSum` loop
------------------------------------------------------------------------

replicate-lookup : ∀ {n} (v : ℚ) (j : Fin n) → lookupV (replicate n v) j ≡ v
replicate-lookup v zero    = refl
replicate-lookup v (suc j) = replicate-lookup v j

zipWith-lookup : ∀ {n} (u v : Vec ℚ n) (j : Fin n)
               → lookupV (zipWith _+ℚ_ u v) j ≡ lookupV u j +ℚ lookupV v j
zipWith-lookup (a ∷ u) (b ∷ v) zero    = refl
zipWith-lookup (a ∷ u) (b ∷ v) (suc j) = zipWith-lookup u v j

lookup-subst-vec : ∀ {A : Set} {xs ys : List A} (p : xs ≡ ys) (v : Vec ℚ (length xs)) (j : Fin (length ys))
                 → lookupV (subst (λ zs → Vec ℚ (length zs)) p v) j
                   ≡ lookupV v (subst (λ zs → Fin (length zs)) (sym p) j)
lookup-subst-vec refl v j = refl

sumsOf-snoc : ∀ {ys} (W : Written ys) θ (xs : List (ℚ × ORow ys)) x c
            → sumsOf W θ (xs ++ [ x ]) c ≡ zipWith _+ℚ_ (sumsOf W θ xs c) (inCell W θ c x)
sumsOf-snoc W θ []       x c =
  trans (VecP.zipWith-identityʳ ℚP.+-identityʳ _) (sym (VecP.zipWith-identityˡ ℚP.+-identityˡ _))
sumsOf-snoc W θ (y ∷ xs) x c =
  trans (cong (zipWith _+ℚ_ (inCell W θ c y)) (sumsOf-snoc W θ xs x c))
        (sym (VecP.zipWith-assoc ℚP.+-assoc _ _ _))

inCell-≡ : ∀ {ys} (W : Written ys) θ c x → cellOf (cells W) (proj₂ x) ≡ c
         → inCell W θ c x ≡ eachOf W θ x
inCell-≡ W θ c x eq rewrite eqᵇ-true eq = refl

inCell-≢ : ∀ {ys} (W : Written ys) θ c x → cellOf (cells W) (proj₂ x) ≢ c
         → inCell W θ c x ≡ replicate _ 0ℚ
inCell-≢ W θ c x ne rewrite eqᵇ-false ne = refl

sumsOf-snoc-≢ : ∀ {ys} (W : Written ys) θ (xs : List (ℚ × ORow ys)) x c
              → cellOf (cells W) (proj₂ x) ≢ c
              → sumsOf W θ (xs ++ [ x ]) c ≡ sumsOf W θ xs c
sumsOf-snoc-≢ W θ xs x c ne =
  trans (sumsOf-snoc W θ xs x c)
        (trans (cong (zipWith _+ℚ_ (sumsOf W θ xs c)) (inCell-≢ W θ c x ne))
               (VecP.zipWith-identityʳ ℚP.+-identityʳ _))

sumsOf-snoc-≡ : ∀ {ys} (W : Written ys) θ (xs : List (ℚ × ORow ys)) x c
              → cellOf (cells W) (proj₂ x) ≡ c
              → sumsOf W θ (xs ++ [ x ]) c ≡ zipWith _+ℚ_ (sumsOf W θ xs c) (eachOf W θ x)
sumsOf-snoc-≡ W θ xs x c eq =
  trans (sumsOf-snoc W θ xs x c) (cong (zipWith _+ℚ_ (sumsOf W θ xs c)) (inCell-≡ W θ c x eq))

nthL : ∀ {A : Set} (xs : List A) q → q < length xs → A
nthL (x ∷ xs) zero    (s≤s _)  = x
nthL (x ∷ xs) (suc q) (s≤s lt) = nthL xs q lt

nthL-snoc-old : ∀ {A : Set} (xs : List A) x q (lt : q < length xs) (lt′ : q < length (xs ++ [ x ]))
              → nthL (xs ++ [ x ]) q lt′ ≡ nthL xs q lt
nthL-snoc-old (y ∷ xs) x zero    (s≤s _)  (s≤s _)  = refl
nthL-snoc-old (y ∷ xs) x (suc q) (s≤s lt) (s≤s lt′) = nthL-snoc-old xs x q lt lt′

nthL-snoc-last : ∀ {A : Set} (xs : List A) x (lt : length xs < length (xs ++ [ x ]))
               → nthL (xs ++ [ x ]) (length xs) lt ≡ x
nthL-snoc-last []       x (s≤s _)  = refl
nthL-snoc-last (y ∷ xs) x (s≤s lt) = nthL-snoc-last xs x lt

sumSame : ∀ {ys} (C : Cells ys) (f : ℚ × ORow ys → ℚ) (c : ℕ) → List (ℚ × ORow ys) → ℚ
sumSame C f c []       = 0ℚ
sumSame C f c (x ∷ xs) = (if cellOf C (proj₂ x) ≡ᵇ c then f x else 0ℚ) +ℚ sumSame C f c xs

pairSum-loop : ∀ {ys np} (C : Cells ys) (f : ℚ × ORow ys → ℚ) (c : ℕ)
                 (pc : Fin np → ℕ) (pw : Fin np → ℚ)
                 (k : ℕ) (xs : List (ℚ × ORow ys)) (acc : ℚ)
             → (∀ q (lt : q < length xs) →
                  cell {np} {index} pc (k + q) ≡ cellOf C (proj₂ (nthL xs q lt))
                × cell {np} {f64}   pw (k + q) ≡ f (nthL xs q lt))
             → foldl (λ s j → s +ℚ (if cell {np} {index} pc j ≡ᵇ c then cell {np} {f64} pw j else 0ℚ))
                     acc (applyUpTo (k +_) (length xs))
               ≡ acc +ℚ sumSame C f c xs
pairSum-loop C f c pc pw k [] acc _ = sym (ℚP.+-identityʳ acc)
pairSum-loop {np = np} C f c pc pw k (x ∷ xs) acc h =
  trans (cong (λ l → foldl step (step acc (k + 0)) l) (upTo-cong (λ r → ℕP.+-suc k r) (length xs)))
    (trans (pairSum-loop C f c pc pw (suc k) xs (step acc (k + 0)) ht)
      (trans (cong (λ v → (acc +ℚ v) +ℚ sumSame C f c xs)
                   (trans (cong (λ m → if cell {np} {index} pc m ≡ᵇ c then cell {np} {f64} pw m else 0ℚ) eq0)
                          hd))
             (ℚP.+-assoc acc _ (sumSame C f c xs))))
  where
    step = λ s j → s +ℚ (if cell {np} {index} pc j ≡ᵇ c then cell {np} {f64} pw j else 0ℚ)
    h0   = h 0 (s≤s z≤n)
    eq0  = ℕP.+-identityʳ k
    e1   = subst (λ m → cell {np} {index} pc m ≡ cellOf C (proj₂ x)) eq0 (proj₁ h0)
    e2   = subst (λ m → cell {np} {f64}   pw m ≡ f x) eq0 (proj₂ h0)
    hd : (if cell {np} {index} pc k ≡ᵇ c then cell {np} {f64} pw k else 0ℚ)
         ≡ (if cellOf C (proj₂ x) ≡ᵇ c then f x else 0ℚ)
    hd rewrite e1 | e2 = refl
    ht : ∀ q (lt : q < length xs) →
           cell {np} {index} pc (suc k + q) ≡ cellOf C (proj₂ (nthL xs q lt))
         × cell {np} {f64}   pw (suc k + q) ≡ f (nthL xs q lt)
    ht q lt = subst (λ m → cell {np} {index} pc m ≡ cellOf C (proj₂ (nthL xs q lt))
                         × cell {np} {f64}   pw m ≡ f (nthL xs q lt))
                    (ℕP.+-suc k q) (h (suc q) (s≤s lt))
    upTo-cong : ∀ {A : Set} {g₁ g₂ : ℕ → A} → (∀ r → g₁ r ≡ g₂ r) → ∀ n → applyUpTo g₁ n ≡ applyUpTo g₂ n
    upTo-cong eq zero    = refl
    upTo-cong eq (suc n) = cong₂ _∷_ (eq 0) (upTo-cong (λ r → eq (suc r)) n)

sumSame-sumsOf : ∀ {ys} (W : Written ys) θ {s rs} (ps : sums W ≡ s ∷ rs) c xs
               → let f = λ x → lookupV (subst (λ ns → Vec ℚ (length ns)) ps (eachOf W θ x)) zero in
                 lookupV (subst (λ ns → Vec ℚ (length ns)) ps (sumsOf W θ xs c)) zero
                 ≡ sumSame (cells W) f c xs
sumSame-sumsOf W θ ps c [] =
  trans (lookup-subst-vec ps (replicate (length (sums W)) 0ℚ) zero) (replicate-lookup {length (sums W)} 0ℚ _)
sumSame-sumsOf W θ ps c (x ∷ xs) =
  trans (lookup-subst-vec ps (zipWith _+ℚ_ (inCell W θ c x) (sumsOf W θ xs c)) zero)
    (trans (zipWith-lookup (inCell W θ c x) (sumsOf W θ xs c) _) (cong₂ _+ℚ_ hd tl))
  where
    hd : lookupV (inCell W θ c x) (subst (λ zs → Fin (length zs)) (sym ps) zero)
         ≡ (if cellOf (cells W) (proj₂ x) ≡ᵇ c
            then lookupV (subst (λ ns → Vec ℚ (length ns)) ps (eachOf W θ x)) zero else 0ℚ)
    hd with cellOf (cells W) (proj₂ x) ≡ᵇ c
    ... | true  = sym (lookup-subst-vec ps (eachOf W θ x) zero)
    ... | false = replicate-lookup {length (sums W)} 0ℚ _
    tl = trans (sym (lookup-subst-vec ps (sumsOf W θ xs c) zero)) (sumSame-sumsOf W θ ps c xs)

------------------------------------------------------------------------
-- Properties of `allSlots`, `keptBy`, `find`, and `alive`
------------------------------------------------------------------------

module _ {Γ} (a : Analysis Γ) where
  open Kernel a

  private
    p = planOf a

  bins-fold-place : ∀ {o} → o ∈ allSlots → (kind o ≡ binsᵏ ⊎ kind o ≡ foldᵏ) → place o ≡ ""
  bins-fold-place m k = goH 0 (planHists p) _ _ (goR 0 (cutSites "" a) _ _ (goW 0 0 (Layout.written′ a) _ [] (λ ()))) m k
    where
      goW : ∀ i θ xs z os → (∀ {s} → s ∈ os → (kind s ≡ binsᵏ ⊎ kind s ≡ foldᵏ) → place s ≡ "")
          → ∀ {s} → s ∈ proj₂ (Layout.ws a i θ xs (z , os))
          → (kind s ≡ binsᵏ ⊎ kind s ≡ foldᵏ) → place s ≡ ""
      goW i θ []       z os ih m′ k′ = ih m′ k′
      goW i θ (x ∷ xs) z os ih (here refl) _  = refl
      goW i θ (x ∷ xs) z os ih (there m′)  k′ = goW _ _ xs z os ih m′ k′
      goR : ∀ i xs z os → (∀ {s} → s ∈ os → (kind s ≡ binsᵏ ⊎ kind s ≡ foldᵏ) → place s ≡ "")
          → ∀ {s} → s ∈ proj₂ (Layout.rs a i xs (z , os))
          → (kind s ≡ binsᵏ ⊎ kind s ≡ foldᵏ) → place s ≡ ""
      goR i []       z os ih m′ k′ = ih m′ k′
      goR i (_ ∷ xs) z os ih (here refl) (inj₁ ())
      goR i (_ ∷ xs) z os ih (here refl) (inj₂ ())
      goR i (_ ∷ xs) z os ih (there m′)  k′ = goR (suc i) xs z os ih m′ k′
      goH : ∀ i xs z os → (∀ {s} → s ∈ os → (kind s ≡ binsᵏ ⊎ kind s ≡ foldᵏ) → place s ≡ "")
          → ∀ {s} → s ∈ proj₂ (Layout.hs a i xs (z , os))
          → (kind s ≡ binsᵏ ⊎ kind s ≡ foldᵏ) → place s ≡ ""
      goH i []       z os ih m′ k′ = ih m′ k′
      goH i (_ ∷ xs) z os ih (here refl) _  = refl
      goH i (_ ∷ xs) z os ih (there m′)  k′ = goH (suc i) xs z os ih m′ k′

  slot-how : ∀ {o} → o ∈ allSlots → how o ≡ way (kind o) (path o) (size (cells (what o))) a
  slot-how m = goH 0 (planHists p) _ _ (goR 0 (cutSites "" a) _ _ (goW 0 0 (Layout.written′ a) _ [] (λ ()))) m
    where
      goW : ∀ i θ xs z os → (∀ {s} → s ∈ os → how s ≡ way (kind s) (path s) (size (cells (what s))) a)
          → ∀ {s} → s ∈ proj₂ (Layout.ws a i θ xs (z , os))
          → how s ≡ way (kind s) (path s) (size (cells (what s))) a
      goW i θ []       z os ih m′ = ih m′
      goW i θ (x ∷ xs) z os ih (here refl) = refl
      goW i θ (x ∷ xs) z os ih (there m′)  = goW _ _ xs z os ih m′
      goR : ∀ i xs z os → (∀ {s} → s ∈ os → how s ≡ way (kind s) (path s) (size (cells (what s))) a)
          → ∀ {s} → s ∈ proj₂ (Layout.rs a i xs (z , os))
          → how s ≡ way (kind s) (path s) (size (cells (what s))) a
      goR i []       z os ih m′ = ih m′
      goR i (_ ∷ xs) z os ih (here refl) = refl
      goR i (_ ∷ xs) z os ih (there m′)  = goR (suc i) xs z os ih m′
      goH : ∀ i xs z os → (∀ {s} → s ∈ os → how s ≡ way (kind s) (path s) (size (cells (what s))) a)
          → ∀ {s} → s ∈ proj₂ (Layout.hs a i xs (z , os))
          → how s ≡ way (kind s) (path s) (size (cells (what s))) a
      goH i []       z os ih m′ = ih m′
      goH i (_ ∷ xs) z os ih (here refl) = refl
      goH i (_ ∷ xs) z os ih (there m′)  = goH (suc i) xs z os ih m′

  private
    keptBy-≤-pick : ∀ {A : Set} (o : Slot) (pick : Record → List A)
                  → (∀ r → length (keptBy o r) ≤ length (pick r))
                  → ∀ rs → length (concatMap (keptBy o) rs) ≤ length (concatMap pick rs)
    keptBy-≤-pick o pick le []       = z≤n
    keptBy-≤-pick o pick le (r ∷ rs) =
      subst₂ _≤_ (sym (LP.length-++ (keptBy o r))) (sym (LP.length-++ (pick r)))
        (ℕP.+-mono-≤ (le r) (keptBy-≤-pick o pick le rs))

    keptBy-≤-filled : ∀ {o} → kind o ≡ binsᵏ → place o ≡ "" → ∀ r
                    → length (keptBy o r) ≤ length (filledAt (path o) r)
    keptBy-≤-filled {o} hk hp (keptʳ q n {zs} o′ y w) with zs ≟ᶠˢ fields o
    ... | no _ = z≤n
    ... | yes refl with o′ | hk | hp | y
    ...   | histᵒ _ | refl | refl | (_ ORow.∷ ORow.[]) with sameHist (joinPath (at q) n) (label o)
    ...     | true  = s≤s z≤n
    ...     | false = z≤n
    keptBy-≤-filled {o} hk hp (keptʳ _ _ _ _ _) | yes refl | tallyᵒ  | refl | refl | _ = z≤n
    keptBy-≤-filled {o} hk hp (keptʳ _ _ _ _ _) | yes refl | foldᵒ _ | refl | refl | _ = z≤n

    headCond : ORow Condition → Bool
    headCond (b ORow.∷ ORow.[]) = b

    keptBy-≤-ticked : ∀ {o} → kind o ≡ rowᵏ → ∀ r
                    → length (keptBy o r) ≤ length (tickedAt (place o , label o) r)
    keptBy-≤-ticked {o} hk (keptʳ q n {zs} o′ y w) with zs ≟ᶠˢ fields o
    ... | no _ = z≤n
    ... | yes refl with o′ | hk | y
    ...   | histᵒ _ | refl | _ = z≤n
    ...   | foldᵒ _ | refl | _ = z≤n
    ...   | tallyᵒ  | refl | (b ORow.∷ ORow.[]) = go (sameHist (at q) (place o)) (sameHist n (label o)) refl refl
      where
        go : ∀ b₁ b₂ → sameHist (at q) (place o) ≡ b₁ → sameHist n (label o) ≡ b₂
           → length (if b₁ ∧ b₂ then (w , (b ORow.∷ ORow.[])) ∷ [] else [])
             ≤ length (tickedAt (place o , label o) (ticked q n b w))
        go false _     _  _  = z≤n
        go true  false _  _  = z≤n
        go true  true  p₁ p₂ with (at q , n) ≟ᵏ (place o , label o)
        ... | yes _ = s≤s z≤n
        ... | no ne = ⊥-elim (ne (cong₂ _,_ (sameHist-sound p₁) (sameHist-sound p₂)))

    keptBy-≤-kept : ∀ {o} → kind o ≡ foldᵏ → place o ≡ "" → ∀ r
                  → length (keptBy o r) ≤ length (keptAt (path o) (fields o) r)
    keptBy-≤-kept {o} hk hp (keptʳ q n {zs} o′ y w) with zs ≟ᶠˢ fields o
    ... | no _ = z≤n
    ... | yes refl with o′ | hk | hp
    ...   | histᵒ _ | refl | refl = z≤n
    ...   | tallyᵒ  | refl | refl = z≤n
    ...   | foldᵒ _ | refl | refl with zs ≟ᶠˢ zs
    ...     | no ne = ⊥-elim (ne refl)
    ...     | yes eq′ rewrite Decidable⇒UIP.≡-irrelevant _≟ᶠˢ_ eq′ refl with sameHist (joinPath (at q) n) (label o)
    ...       | true  = s≤s z≤n
    ...       | false = z≤n

  keptBy-atMost : ∀ {o} → o ∈ allSlots → ∀ u e
                → length (concatMap (keptBy o) (meaningEvent u a e)) ≤ capOf a o
  keptBy-atMost {o} m u e = go (kind o) refl
    where
      go : ∀ k → kind o ≡ k → length (concatMap (keptBy o) (meaningEvent u a e)) ≤ capOf a o
      go binsᵏ hk =
        let hp = bins-fold-place m (inj₁ hk) in
        subst (λ k → length (concatMap (keptBy o) (meaningEvent u a e)) ≤ valuesAtMost (path o) "" (counted k a)) (sym hk)
          (ℕP.≤-trans (keptBy-≤-pick o (filledAt (path o)) (keptBy-≤-filled hk hp) (meaningEvent u a e))
                      (filled-atMost (path o) u a e))
      go rowᵏ hk =
        subst (λ k → length (concatMap (keptBy o) (meaningEvent u a e)) ≤ valuesAtMost (path o) "" (counted k a)) (sym hk)
          (ℕP.≤-trans (keptBy-≤-pick o (tickedAt (place o , label o)) (keptBy-≤-ticked hk) (meaningEvent u a e))
                      (ticked-atMost (place o) (label o) u a e))
      go foldᵏ hk =
        let hp = bins-fold-place m (inj₂ hk) in
        subst (λ k → length (concatMap (keptBy o) (meaningEvent u a e)) ≤ valuesAtMost (path o) "" (counted k a)) (sym hk)
          (ℕP.≤-trans (keptBy-≤-pick o (keptAt (path o) (fields o)) (keptBy-≤-kept hk hp) (meaningEvent u a e))
                      (kept-atMost (path o) (fields o) u a e))

  keptBy-once : ∀ {o} → o ∈ allSlots → how o ≡ direct → ∀ u e
              → length (concatMap (keptBy o) (meaningEvent u a e)) ≤ 1
  keptBy-once {o} m hd u e =
    go (kind o) refl (once-of (keepsOnce (kind o) (path o) a) (trans (sym (slot-how m)) hd))
    where
      once-of : ∀ b → (if b then direct else (if size (cells (what o)) ≡ᵇ 1 then carried else paired)) ≡ direct → b ≡ true
      once-of true  _ = refl
      once-of false q with size (cells (what o)) ≡ᵇ 1
      ... | true  = ⊥-elim (contradiction q (λ ()))
      ... | false = ⊥-elim (contradiction q (λ ()))
      go : ∀ k → kind o ≡ k → keepsOnce k (path o) a ≡ true
         → length (concatMap (keptBy o) (meaningEvent u a e)) ≤ 1
      go binsᵏ hk q =
        let hp = bins-fold-place m (inj₁ hk) in
        ℕP.≤-trans (keptBy-≤-pick o (filledAt (path o)) (keptBy-≤-filled hk hp) (meaningEvent u a e))
                   (filled-once (path o) u a q e)
      go rowᵏ hk q =
        ℕP.≤-trans (keptBy-≤-pick o (tickedAt (place o , label o)) (keptBy-≤-ticked hk) (meaningEvent u a e))
                   (ticked-once (place o) (label o) u a q e)
      go foldᵏ hk q =
        let hp = bins-fold-place m (inj₂ hk) in
        ℕP.≤-trans (keptBy-≤-pick o (keptAt (path o) (fields o)) (keptBy-≤-kept hk hp) (meaningEvent u a e))
                   (kept-once (path o) (fields o) u a q e)

------------------------------------------------------------------------
-- `AtPoint.find` and `AtPoint.alive`
------------------------------------------------------------------------

module _ {Γ} (a : Analysis Γ) where
  open Kernel a

  find-key-≡ : ∀ {z u v live k q l o} → AtPoint.find z u v live k q l ≡ just o
             → o ∈ live × slotKey o ≡ (k , (if sameKind k rowᵏ then q else "") , (if sameKind k rowᵏ then l else joinPath q l))
  find-key-≡ {z} {u} {v} {live = o ∷ os} {k} {q} {l} {o′} p =
    go (sameKind k (kind o) ∧ sameHist (place o) (if sameKind k rowᵏ then q else "")
          ∧ sameHist (label o) (if sameKind k rowᵏ then l else joinPath q l)) refl p
    where
      go : ∀ b → (sameKind k (kind o) ∧ sameHist (place o) (if sameKind k rowᵏ then q else "")
                    ∧ sameHist (label o) (if sameKind k rowᵏ then l else joinPath q l)) ≡ b
         → (if b then just o else AtPoint.find z u v os k q l) ≡ just o′
         → o′ ∈ (o ∷ os) × slotKey o′ ≡ (k , (if sameKind k rowᵏ then q else "") , (if sameKind k rowᵏ then l else joinPath q l))
      go true  eq refl with ∧-true eq
      ... | ek , er with ∧-true er
      ...   | ep , el = here refl , cong₂ _,_ (sym (sameKind-sound ek)) (cong₂ _,_ (sameHist-sound ep) (sameHist-sound el))
      go false _  p′ = let m , ke = find-key-≡ {z} {u} {v} {os} p′ in there m , ke

  find-none-≢ : ∀ {z u v live k q l} → AtPoint.find z u v live k q l ≡ nothing
              → ∀ {o} → o ∈ live
              → slotKey o ≢ (k , (if sameKind k rowᵏ then q else "") , (if sameKind k rowᵏ then l else joinPath q l))
  find-none-≢ {z} {u} {v} {live = o ∷ os} {k} {q} {l} p m =
    go (sameKind k (kind o) ∧ sameHist (place o) (if sameKind k rowᵏ then q else "")
          ∧ sameHist (label o) (if sameKind k rowᵏ then l else joinPath q l)) refl p m
    where
      go : ∀ b → (sameKind k (kind o) ∧ sameHist (place o) (if sameKind k rowᵏ then q else "")
                    ∧ sameHist (label o) (if sameKind k rowᵏ then l else joinPath q l)) ≡ b
         → (if b then just o else AtPoint.find z u v os k q l) ≡ nothing
         → ∀ {s} → s ∈ (o ∷ os)
         → slotKey s ≢ (k , (if sameKind k rowᵏ then q else "") , (if sameKind k rowᵏ then l else joinPath q l))
      go true  _  () _
      go false eq _  (here refl) ke with cong proj₁ ke | cong (proj₁ ∘ proj₂) ke | cong (proj₂ ∘ proj₂) ke
      ... | ek | ep | el rewrite ek | ep | el | sameKind-refl k | sameHist-refl (if sameKind k rowᵏ then q else "") | sameHist-refl (if sameKind k rowᵏ then l else joinPath q l) with eq
      ...   | ()
      go false _  p′ (there m′) = find-none-≢ {z} {u} {v} {os} p′ m′

  private
    pair≡ : ∀ {a₁ a₂ b₁ b₂ : String} → a₁ ≡ a₂ → b₁ ≡ b₂ → _≡_ {A = String × String} (a₁ , b₁) (a₂ , b₂)
    pair≡ refl refl = refl

    key≡ : ∀ {k₁ k₂ : Kindᵒ} {p₁ p₂ l₁ l₂ : String}
         → k₁ ≡ k₂ → p₁ ≡ p₂ → l₁ ≡ l₂ → _≡_ {A = Kindᵒ × String × String} (k₁ , p₁ , l₁) (k₂ , p₂ , l₂)
    key≡ refl refl refl = refl

    chk1 : (o : Slot) (p : List String) (l : String) (y : ORow (fields o)) (w : ℚ) (k : Kindᵒ)
         → (sameHist (joinPath (at p) l) (label o) ≡ true → _≡_ {A = Kindᵒ × String × String} (k , place o , label o) (k , "" , joinPath (at p) l))
         → (_≢_ {A = Kindᵒ × String × String} (k , place o , label o) (k , "" , joinPath (at p) l))
         → (if_then_else_ {A = List (ℚ × ORow (fields o))} (sameHist (joinPath (at p) l) (label o)) ((w , y) ∷ []) []) ≡ []
    chk1 o p l y w k sound ne′ = aux (sameHist (joinPath (at p) l) (label o)) refl
      where
        aux : ∀ b → sameHist (joinPath (at p) l) (label o) ≡ b
            → (if_then_else_ {A = List (ℚ × ORow (fields o))} b ((w , y) ∷ []) []) ≡ []
        aux false _  = refl
        aux true  el = ⊥-elim (ne′ (sound el))

    chkR : (o : Slot) (p : List String) (l : String) (y : ORow (fields o)) (w : ℚ)
         → (_≢_ {A = Kindᵒ × String × String} (rowᵏ , place o , label o) (rowᵏ , at p , l))
         → (sameHist (at p) (place o) ≡ true → sameHist l (label o) ≡ true → _≡_ {A = String × String} (place o , label o) (at p , l))
         → (if_then_else_ {A = List (ℚ × ORow (fields o))} (sameHist (at p) (place o) ∧ sameHist l (label o)) ((w , y) ∷ []) []) ≡ []
    chkR o p l y w ne′ sound = aux (sameHist (at p) (place o)) (sameHist l (label o)) refl refl
      where
        aux : ∀ b₁ b₂ → sameHist (at p) (place o) ≡ b₁ → sameHist l (label o) ≡ b₂
            → (if_then_else_ {A = List (ℚ × ORow (fields o))} (b₁ ∧ b₂) ((w , y) ∷ []) []) ≡ []
        aux false _     _  _  = refl
        aux true  false _  _  = refl
        aux true  true  ep el = ⊥-elim (ne′ (cong (λ q → rowᵏ , q) (sound ep el)))

  keptBy-mismatch : ∀ (o : Slot) (p : List String) (l : String) {ys} (o′ : Outputˢ ys) (y : ORow ys) (w : ℚ)
                  → slotKey o ≢ (kindᵒ o′ , (if sameKind (kindᵒ o′) rowᵏ then at p else "")
                                          , (if sameKind (kindᵒ o′) rowᵏ then l else joinPath (at p) l))
                  → (kind o ≡ binsᵏ ⊎ kind o ≡ foldᵏ → place o ≡ "")
                  → keptBy o (keptʳ p l o′ y w) ≡ []
  keptBy-mismatch o@(record { kind = k ; place = pl ; label = lb ; fields = fs }) p l {ys} o′ y w ne hp
    with ys ≟ᶠˢ fs
  ... | no _     = refl
  ... | yes refl with o′ | k
  ...   | histᵒ _ | binsᵏ =
    chk1 o p l y w binsᵏ (λ el → key≡ refl (hp (inj₁ refl)) (sym (sameHist-sound el))) ne
  ...   | histᵒ _ | rowᵏ  = refl
  ...   | histᵒ _ | foldᵏ = refl
  ...   | tallyᵒ  | binsᵏ = refl
  ...   | tallyᵒ  | rowᵏ  =
    chkR o p l y w ne (λ ep el → pair≡ (sym (sameHist-sound ep)) (sym (sameHist-sound el)))
  ...   | tallyᵒ  | foldᵏ = refl
  ...   | foldᵒ _ | binsᵏ = refl
  ...   | foldᵒ _ | rowᵏ  = refl
  ...   | foldᵒ _ | foldᵏ =
    chk1 o p l y w foldᵏ (λ el → key≡ refl (hp (inj₂ refl)) (sym (sameHist-sound el))) ne

  alive-false : ∀ {Δ z u v live} (b : Analysis Δ) p
              → AtPoint.alive z u v live (at p) b ≡ false
              → (∀ {o} → o ∈ live → (kind o ≡ binsᵏ ⊎ kind o ≡ foldᵏ → place o ≡ ""))
              → ∀ {o} → o ∈ live → ∀ w r
              → concatMap (keptBy o) (meaning u b (p , w) r) ≡ []
  alive-false {u = u} empty p _ hp m w r rewrite meaning-none u (p , w) r = refl
  alive-false {Δ} {z} {u} {v} {live} (b₁ ∥ b₂) p al hp {o} m w r =
    go (AtPoint.alive z u v live (at p) b₁) refl al
    where
      go : ∀ b → AtPoint.alive z u v live (at p) b₁ ≡ b
         → (if b then true else AtPoint.alive z u v live (at p) b₂) ≡ false
         → concatMap (keptBy o) (meaning u (b₁ ∥ b₂) (p , w) r) ≡ []
      go true  _  ()
      go false e₁ e₂ =
        trans (cong (concatMap (keptBy o)) (meaning-∥ u b₁ b₂ (p , w) r))
          (trans (LP.concatMap-++ (keptBy o) (meaning u b₁ (p , w) r) (meaning u b₂ (p , w) r))
            (cong₂ _++_ (alive-false {Δ} {z} {u} {v} {live} b₁ p e₁ hp m w r) (alive-false {Δ} {z} {u} {v} {live} b₂ p e₂ hp m w r)))
  alive-false {Δ} {z} {u} {v} {live} (leaf (observeᵍ l o′ es)) p al hp {o} m w r =
    go (AtPoint.slotˡ z u v live (at p) o′ l) refl al
    where
      go : ∀ ms → AtPoint.slotˡ z u v live (at p) o′ l ≡ ms
         → Data.Maybe.Base.is-just ms ≡ false
         → concatMap (keptBy o) (meaning u (leaf (observeᵍ l o′ es)) (p , w) r) ≡ []
      go (just _)  _  ()
      go nothing   eq _ =
        trans (cong (concatMap (keptBy o)) (meaning-leaf u (observeᵍ l o′ es) (p , w) r))
          (trans (LP.++-identityʳ _) (keptBy-mismatch o p l o′ (evalExprs u r es) w (find-none-≢ {z} {u} {v} {live} eq m) (hp m)))
  alive-false {Δ} {z} {u} {v} {live} (act g b) p al hp {o} m w r =
    trans (cong (concatMap (keptBy o)) (meaning-act u g b (p , w) r))
      (trans (nested (gen u g r)) (empty-all (gen u g r) (gen-path u g r)))
    where
      nested : ∀ xs → concatMap (keptBy o) (concatMap (λ (v′ , x) → meaning u b ((p , w) · v′) x) xs)
                    ≡ concatMap (λ (v′ , x) → concatMap (keptBy o) (meaning u b ((p , w) · v′) x)) xs
      nested []       = refl
      nested ((v′ , x) ∷ xs) =
        trans (LP.concatMap-++ (keptBy o) (meaning u b ((p , w) · v′) x) (concatMap (λ (v″ , y) → meaning u b ((p , w) · v″) y) xs))
              (cong (concatMap (keptBy o) (meaning u b ((p , w) · v′) x) ++_) (nested xs))

      empty-all : ∀ xs → All (λ y → proj₁ (proj₁ y) ≡ pathᵍ g) xs
                → concatMap (λ (v′ , x) → concatMap (keptBy o) (meaning u b ((p , w) · v′) x)) xs ≡ []
      empty-all [] All.[] = refl
      empty-all (((q′ , w′) , x) ∷ xs) (pq All.∷ ps) =
        let atEq : at (p ++ q′) ≡ belowᵍ (at p) g
            atEq = trans (LP.foldl-++ joinPath "" p q′) (cong (foldl joinPath (at p)) pq)
        in trans (cong (_++ concatMap (λ (v′ , x) → concatMap (keptBy o) (meaning u b ((p , w) · v′) x)) xs)
                       (alive-false {_} {z} {u} {v} {live} b (p ++ q′) (subst (λ s → AtPoint.alive z u v live s b ≡ false) (sym atEq) al) hp m (w *ℚ w′) x))
                 (empty-all xs ps)

{-# OPTIONS --without-K --safe #-}

-- State invariant and single-step (`keep`, `endSlots`) correctness lemmas for
-- `HEP.MLIR.Trial.Correct`. Kept separate from the traversal proof so each
-- module stays small and checks quickly.
module HEP.MLIR.Trial.CorrectState where

open import Axiom.UniquenessOfIdentityProofs using (module Decidable⇒UIP)
open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
import Data.Fin.Properties as FinP
open import Data.List.Base
  using (List; []; _∷_; [_]; _++_; map; concatMap; foldl; length; upTo; zip; applyUpTo)
import Data.List.Properties as LP
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _<_; _≤_; _≡ᵇ_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ) renaming (_+_ to _+ℚ_; _*_ to _*ℚ_)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
import Data.String.Properties as StrP
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
import Level
import Data.Unit.Base as Unit
open import Data.Vec.Base using (Vec; []; _∷_; replicate; zipWith) renaming (lookup to lookupV)
import Data.Vec.Properties as VecP
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Relation.Nullary.Negation.Core using (contradiction)

open import Syntax.Ty using (Obj; Scalar; f64; index; scalar; ‵_; 𝟙) renaming (_×_ to _×ₒ_)
open import HEP.DSL.Types hiding (objects)
open import HEP.DSL.Analysis using (Analysis)
open import HEP.DSL.Dependence using (sameHist)
open import HEP.DSL.Output using (Outputˢ; Written; nums; inputs; sums; keeps; cells; asWritten; histᵒ; tallyᵒ; foldᵒ)
open import HEP.DSL.Point using (Point; nominal)
open import HEP.Backend.Accumulation
  using (Kindᵒ; binsᵏ; rowᵏ; foldᵏ; kindᵒ; sameKind; Way; direct; carried; paired; way; keepsOnce)
open import HEP.Backend.Plan using (planOf; nVarSlots)
open import HEP.Core.Ragged using () renaming (range to rangeʳ)
open import HEP.Semantics.Bounded using (Binned; cellOf-<)
open import HEP.Semantics.Output using (Record; keptʳ; at)
open import HEP.Semantics.Run using (of)
open import HEP.Semantics.Written using (output; size; cellOf; eachOf; endOf; sumsOf; end-zero; toVec)
open import HEP.MLIR.Model using (Env; V; tupVal)
open import HEP.MLIR.Sig using (F64; I1; IDX; TupObj; addF; mulF; selectF)
open import HEP.MLIR.Trial.Sig using (Op; Array; _⇒_; id; _∘_; gen; ⟨_,_⟩; !; π₁; π₂; get; set; eqI; loop; old)
open import Codegen.Correct Op V using (SetsCC)
open import Syntax.Free.Universal Op SetsCC V using (⟦_⟧ₒ)
open import HEP.MLIR.Trial.Model using (sem) renaming (at to cell)
open import HEP.MLIR.Trial.Lower
open import HEP.MLIR.Trial.Scopes using (cellₖ-correct; +ᵢ-correct)
open import HEP.MLIR.Trial.Statement
  using (keptBy; inputsFrom; PairedForm; paired1; paired2; slotKey; Distinct; Checked)
import HEP.MLIR.Trial.ModelProps as MP
open MP using (lookupList; tabulateF; at-set-≡; at-set-≢; paired-step-ℚ)
open import HEP.MLIR.Trial.LayoutProps
  using (Disjoint; disjoint-≢; slotOutSize; capOf; Placed; carryBound; pairBound; counterBound
        ; carryDisj; pairDisj; counterDisj)
open import HEP.MLIR.Trial.CorrectHelpers
  using (sameHist-refl; sameHist-sound; sameKind-refl; sameKind-sound; ∧-true; eqᵇ-true
        ; cell-idx-<; replicate-lookup; zipWith-lookup; lookup-subst-vec
        ; sumsOf-snoc-≡; sumsOf-snoc-≢; nthL; nthL-snoc-old; nthL-snoc-last
        ; pairSum-loop; sumSame-sumsOf)

open Slot
open Sizes

------------------------------------------------------------------------
-- Small pure helpers
------------------------------------------------------------------------

eqᵇ-sound : ∀ a b → (a ≡ᵇ b) ≡ true → a ≡ b
eqᵇ-sound zero    zero    _ = refl
eqᵇ-sound (suc a) (suc b) p = cong suc (eqᵇ-sound a b p)

cell-slice-out : ∀ {b K c₁ c₂} (j : Fin K) → c₁ ≢ c₂
               → (b + c₁ * K + toℕ j < b + c₂ * K) ⊎ (b + c₂ * K + K ≤ b + c₁ * K + toℕ j)
cell-slice-out {b} {K} {c₁} {c₂} j ne with ℕP.<-cmp c₁ c₂
... | tri< lt _ _ =
  inj₁ (subst (_< b + c₂ * K) (sym (ℕP.+-assoc b (c₁ * K) (toℕ j)))
    (ℕP.+-monoʳ-< b
      (ℕP.<-≤-trans (ℕP.+-monoʳ-< (c₁ * K) (FinP.toℕ<n j))
        (subst (_≤ c₂ * K) (ℕP.+-comm K (c₁ * K)) (ℕP.*-monoˡ-≤ K lt)))))
... | tri≈ _ e _ = ⊥-elim (ne e)
... | tri> _ _ gt =
  inj₂ (ℕP.≤-trans
    (subst (_≤ b + c₁ * K) (sym (ℕP.+-assoc b (c₂ * K) K))
      (ℕP.+-monoʳ-≤ b (subst (_≤ c₁ * K) (ℕP.+-comm K (c₂ * K)) (ℕP.*-monoˡ-≤ K gt))))
    (ℕP.m≤m+n (b + c₁ * K) (toℕ j)))

in-disj-out : ∀ {b₁ m₁ b₂ m₂ k} → Disjoint b₁ m₁ b₂ m₂ → b₁ ≤ k → k < b₁ + m₁
            → (k < b₂) ⊎ (b₂ + m₂ ≤ k)
in-disj-out (inj₁ p) _   k< = inj₁ (ℕP.<-≤-trans k< p)
in-disj-out (inj₂ p) b≤k _  = inj₂ (ℕP.≤-trans p b≤k)

distinct-≡ : ∀ {os o₁ o₂} → Distinct os → o₁ ∈ os → o₂ ∈ os → slotKey o₁ ≡ slotKey o₂ → o₁ ≡ o₂
distinct-≡ {o ∷ os} (dj , _)   (here refl) (here refl) _  = refl
distinct-≡ {o ∷ os} (dj , _)   (here refl) (there m₂)  eq = ⊥-elim (dj _ m₂ eq)
distinct-≡ {o ∷ os} (dj , _)   (there m₁)  (here refl) eq = ⊥-elim (dj _ m₁ (sym eq))
distinct-≡ {o ∷ os} (_ , rest) (there m₁)  (there m₂)  eq = distinct-≡ rest m₁ m₂ eq

dec-slot-eq : ∀ {live o₁ o₂} → Distinct live → o₁ ∈ live → o₂ ∈ live → o₁ ≡ o₂ ⊎ o₁ ≢ o₂
dec-slot-eq {o₁ = o₁} {o₂ = o₂} dj m₁ m₂ = go _ refl
  where
    go : ∀ b → (sameKind (kind o₁) (kind o₂) ∧ sameHist (place o₁) (place o₂) ∧ sameHist (label o₁) (label o₂)) ≡ b
       → o₁ ≡ o₂ ⊎ o₁ ≢ o₂
    go true q with ∧-true q
    ... | ek , qr with ∧-true qr
    ...   | ep , el =
      inj₁ (distinct-≡ dj m₁ m₂
              (cong₂ _,_ (sameKind-sound ek) (cong₂ _,_ (sameHist-sound ep) (sameHist-sound el))))
    go false q = inj₂ λ { refl →
      let t = cong₂ _∧_ (sameKind-refl (kind o₁)) (cong₂ _∧_ (sameHist-refl (place o₁)) (sameHist-refl (label o₁)))
      in contradiction (trans (sym t) q) (λ ()) }

at-tup : ∀ {s n} → ⟦ Tup s n ⟧ₒ → (i : ℕ) → i < n → ⟦ ‵ scalar s ⟧ₒ
at-tup {s} {suc n} (v , _) zero    (s≤s _)  = v
at-tup {s} {suc n} (_ , t) (suc i) (s≤s lt) = at-tup t i lt

at-tup-cong : ∀ {s n} (t : ⟦ Tup s n ⟧ₒ) {i j} (e : i ≡ j) (l₁ : i < n) (l₂ : j < n)
            → at-tup t i l₁ ≡ at-tup t j l₂
at-tup-cong {n = suc n} (v , _) {zero}  refl (s≤s _)  (s≤s _)  = refl
at-tup-cong {n = suc n} (_ , t) {suc i} refl (s≤s l₁) (s≤s l₂) = at-tup-cong t refl l₁ l₂

lookup-of-zero : ∀ {ys} (W : Written ys) θ c j → lookupV (of (output W θ) [] c) j ≡ 0ℚ
lookup-of-zero W θ c j =
  trans (cong (λ v → lookupV v j) (end-zero W θ)) (replicate-lookup 0ℚ j)

carried-size-1 : ∀ {Γ} (a : Analysis Γ) {k h n} → way k h n a ≡ carried → n ≡ 1
carried-size-1 a {k} {h} {n} eq = aux (keepsOnce k h a) eq
  where
    aux2 : ∀ t → (n ≡ᵇ 1) ≡ t → (if t then carried else paired) ≡ carried → n ≡ 1
    aux2 true  q _ = eqᵇ-sound n 1 q
    aux2 false _ ()
    aux : ∀ b → (if b then direct else (if n ≡ᵇ 1 then carried else paired)) ≡ carried → n ≡ 1
    aux true  ()
    aux false p = aux2 (n ≡ᵇ 1) refl p

concatMap-single : ∀ {A B : Set} (f : A → List B) (x : A) → concatMap f (x ∷ []) ≡ f x
concatMap-single f x = LP.++-identityʳ (f x)

length-≤-++-left : ∀ {A : Set} (xs ys : List A) {n} → length (xs ++ ys) ≤ n → length xs ≤ n
length-≤-++-left xs ys le =
  ℕP.≤-trans (ℕP.m≤m+n (length xs) (length ys)) (subst (_≤ _) (LP.length-++ xs) le)

length-≤-++-right : ∀ {A : Set} (xs ys : List A) {n} → length (xs ++ ys) ≤ n → length ys ≤ n
length-≤-++-right xs ys le =
  ℕP.≤-trans (ℕP.m≤n+m (length ys) (length xs)) (subst (_≤ _) (LP.length-++ xs) le)

keptBy-match : ∀ (o : Slot) (p : List String) (l : String) {ys} (o′ : Outputˢ ys) (y : ORow ys) (w : ℚ)
             → kind o ≡ kindᵒ o′
             → place o ≡ (if sameKind (kindᵒ o′) rowᵏ then at p else "")
             → label o ≡ (if sameKind (kindᵒ o′) rowᵏ then l else joinPath (at p) l)
             → (e : ys ≡ fields o)
             → keptBy o (keptʳ p l o′ y w) ≡ (w , subst ORow e y) ∷ []
keptBy-match (record { kind = k ; place = pl ; label = lb ; fields = fs }) p l o′ y w ek ep el refl
  with fs ≟ᶠˢ fs
... | no ne = ⊥-elim (ne refl)
... | yes e′ with Decidable⇒UIP.≡-irrelevant _≟ᶠˢ_ e′ refl
...   | refl with o′ | k | ek
...     | histᵒ _ | binsᵏ | _    rewrite el | sameHist-refl (joinPath (at p) l) = refl
...     | histᵒ _ | rowᵏ  | ()
...     | histᵒ _ | foldᵏ | ()
...     | tallyᵒ  | binsᵏ | ()
...     | tallyᵒ  | rowᵏ  | _    rewrite ep | el | sameHist-refl (at p) | sameHist-refl l = refl
...     | tallyᵒ  | foldᵏ | ()
...     | foldᵒ _ | binsᵏ | ()
...     | foldᵒ _ | rowᵏ  | ()
...     | foldᵒ _ | foldᵏ | _    rewrite el | sameHist-refl (joinPath (at p) l) = refl

toℕ-subst : ∀ {m n} (p : m ≡ n) (j : Fin m) → toℕ (subst Fin p j) ≡ toℕ j
toℕ-subst refl j = refl

nthL-cong : ∀ {A : Set} {l₁ l₂ : List A} (e : l₁ ≡ l₂) q (l₁′ : q < length l₁) (l₂′ : q < length l₂)
          → nthL l₁ q l₁′ ≡ nthL l₂ q l₂′
nthL-cong {l₁ = _ ∷ _}  refl zero    (s≤s _)   (s≤s _)   = refl
nthL-cong {l₁ = _ ∷ xs} refl (suc q) (s≤s l₁′) (s≤s l₂′) = nthL-cong {l₁ = xs} refl q l₁′ l₂′

vec-ext-tab : ∀ ns (f : ℕ → ℚ) {vv : Vec ℚ (length ns)}
            → (∀ (j : Fin (length ns)) → f (toℕ j) ≡ lookupV vv j)
            → tabulateF ns f ≡ vv
vec-ext-tab []       f {[]}     _ = refl
vec-ext-tab (_ ∷ ns) f {a ∷ vv} p =
  cong₂ _∷_ (p zero) (vec-ext-tab ns (λ k → f (suc k)) (λ j → p (suc j)))

subst-sym-cancel : ∀ {A : Set} {B : A → Set} {x y : A} (p : x ≡ y) (v : B x)
                 → subst B (sym p) (subst B p v) ≡ v
subst-sym-cancel refl v = refl

vec-head : ∀ {A : Set} {xs : List A} {x : A} {more : List A} (p : xs ≡ x ∷ more) (v : Vec ℚ (length xs)) → ℚ
vec-head p v = lookupV (subst (λ ns → Vec ℚ (length ns)) p v) zero

vec-head-snoc : ∀ {A : Set} {xs : List A} {x : A} {more : List A} (p : xs ≡ x ∷ more)
                  (u v : Vec ℚ (length xs))
              → vec-head p (zipWith _+ℚ_ u v) ≡ vec-head p u +ℚ vec-head p v
vec-head-snoc p u v =
  trans (lookup-subst-vec p (zipWith _+ℚ_ u v) zero)
    (trans (zipWith-lookup u v _)
           (cong₂ _+ℚ_ (sym (lookup-subst-vec p u zero)) (sym (lookup-subst-vec p v zero))))

vec-second-snoc : ∀ {A : Set} {xs : List A} {x y : A} {more : List A} (p : xs ≡ x ∷ y ∷ more)
                    (u v : Vec ℚ (length xs))
                → lookupV (subst (λ ns → Vec ℚ (length ns)) p (zipWith _+ℚ_ u v)) (suc zero)
                  ≡ lookupV (subst (λ ns → Vec ℚ (length ns)) p u) (suc zero)
                    +ℚ lookupV (subst (λ ns → Vec ℚ (length ns)) p v) (suc zero)
vec-second-snoc p u v =
  trans (lookup-subst-vec p (zipWith _+ℚ_ u v) (suc zero))
    (trans (zipWith-lookup u v _)
           (cong₂ _+ℚ_ (sym (lookup-subst-vec p u (suc zero))) (sym (lookup-subst-vec p v (suc zero)))))

lookup-head-of-2 : ∀ {k₁ k₂ k₃ : String} {rs : List String} (pk : rs ≡ k₁ ∷ k₂ ∷ k₃ ∷ [])
                     (a b c : ℚ) (j : Fin (length rs))
                 → lookupV (subst (λ ns → Vec ℚ (length ns)) (sym pk) (a ∷ b ∷ c ∷ [])) j
                   ≡ (if toℕ j ≡ᵇ 0 then a else (if toℕ j ≡ᵇ 1 then b else c))
lookup-head-of-2 refl a b c zero             = refl
lookup-head-of-2 refl a b c (suc zero)       = refl
lookup-head-of-2 refl a b c (suc (suc zero)) = refl

lookup-head-of-2′ : ∀ {k₁ k₂ : String} {rs : List String} (pk : rs ≡ k₁ ∷ k₂ ∷ [])
                      (a b : ℚ) (j : Fin (length rs))
                  → lookupV (subst (λ ns → Vec ℚ (length ns)) (sym pk) (a ∷ b ∷ [])) j
                    ≡ (if toℕ j ≡ᵇ 0 then a else b)
lookup-head-of-2′ refl a b zero       = refl
lookup-head-of-2′ refl a b (suc zero) = refl

of-paired1 : ∀ {ys} (W : Written ys) θ {s k₁ k₂}
               (ps : sums W ≡ s ∷ []) (pk : keeps W ≡ k₁ ∷ k₂ ∷ [])
             → (∀ θ′ y → subst (λ ns → Vec ℚ (length ns)) pk
                           (endOf W θ′ (subst (λ ns → Vec ℚ (length ns)) (sym ps) (y ∷ [])))
                         ≡ y ∷ (y *ℚ y) ∷ [])
             → ∀ xs c (j : Fin (length (keeps W)))
             → let sv = vec-head ps (sumsOf W θ xs c) in
               lookupV (of (output W θ) xs c) j
               ≡ (if toℕ j ≡ᵇ 0 then sv else sv *ℚ sv)
of-paired1 W θ {s} ps pk endEq xs c j =
  trans (cong (λ v → lookupV v j) eqE) (lookup-head-of-2′ pk sv (sv *ℚ sv) j)
  where
    sv = vec-head ps (sumsOf W θ xs c)
    v1-ext : ∀ {x : String} (v : Vec ℚ (length (x ∷ []))) → v ≡ lookupV v zero ∷ []
    v1-ext (a ∷ []) = refl
    eqS = trans (sym (subst-sym-cancel ps (sumsOf W θ xs c)))
                (cong (subst (λ ns → Vec ℚ (length ns)) (sym ps)) (v1-ext {s} (subst (λ ns → Vec ℚ (length ns)) ps (sumsOf W θ xs c))))
    eqE = trans (cong (endOf W θ) eqS)
            (trans (sym (subst-sym-cancel pk (endOf W θ (subst (λ ns → Vec ℚ (length ns)) (sym ps) (sv ∷ [])))))
                   (cong (subst (λ ns → Vec ℚ (length ns)) (sym pk)) (endEq θ sv)))

of-paired2 : ∀ {ys} (W : Written ys) θ {s₁ s₂ k₁ k₂ k₃}
               (ps : sums W ≡ s₁ ∷ s₂ ∷ []) (pk : keeps W ≡ k₁ ∷ k₂ ∷ k₃ ∷ [])
             → (∀ θ′ y m → subst (λ ns → Vec ℚ (length ns)) pk
                             (endOf W θ′ (subst (λ ns → Vec ℚ (length ns)) (sym ps) (y ∷ m ∷ [])))
                           ≡ y ∷ (y *ℚ y) ∷ m ∷ [])
             → ∀ xs c (j : Fin (length (keeps W)))
             → let sv = lookupV (subst (λ ns → Vec ℚ (length ns)) ps (sumsOf W θ xs c)) zero
                   mv = lookupV (subst (λ ns → Vec ℚ (length ns)) ps (sumsOf W θ xs c)) (suc zero) in
               lookupV (of (output W θ) xs c) j
               ≡ (if toℕ j ≡ᵇ 0 then sv else (if toℕ j ≡ᵇ 1 then sv *ℚ sv else mv))
of-paired2 W θ {s₁} {s₂} ps pk endEq xs c j =
  trans (cong (λ v → lookupV v j) eqE) (lookup-head-of-2 pk sv (sv *ℚ sv) mv j)
  where
    t  = subst (λ ns → Vec ℚ (length ns)) ps (sumsOf W θ xs c)
    sv = lookupV t zero ; mv = lookupV t (suc zero)
    v2-ext : ∀ {x y : String} (v : Vec ℚ (length (x ∷ y ∷ []))) → v ≡ lookupV v zero ∷ lookupV v (suc zero) ∷ []
    v2-ext (a ∷ b ∷ []) = refl
    eqS = trans (sym (subst-sym-cancel ps (sumsOf W θ xs c)))
                (cong (subst (λ ns → Vec ℚ (length ns)) (sym ps)) (v2-ext {s₁} {s₂} t))
    eqE = trans (cong (endOf W θ) eqS)
            (trans (sym (subst-sym-cancel pk (endOf W θ (subst (λ ns → Vec ℚ (length ns)) (sym ps) (sv ∷ mv ∷ [])))))
                   (cong (subst (λ ns → Vec ℚ (length ns)) (sym pk)) (endEq θ sv mv)))

paired-out-1 : ∀ (o0 s v : ℚ) (t : ℕ)
             → (o0 +ℚ (if t ≡ᵇ 0 then s else s *ℚ s))
               +ℚ (if t ≡ᵇ 0 then v else v *ℚ (v +ℚ (s +ℚ s)))
               ≡ o0 +ℚ (if t ≡ᵇ 0 then s +ℚ v else (s +ℚ v) *ℚ (s +ℚ v))
paired-out-1 o0 s v zero    = ℚP.+-assoc o0 s v
paired-out-1 o0 s v (suc _) = trans (ℚP.+-assoc o0 (s *ℚ s) _) (cong (o0 +ℚ_) (paired-step-ℚ s v))

paired-out-2 : ∀ (o0 s m v m′ : ℚ) (t : ℕ)
             → (o0 +ℚ (if t ≡ᵇ 0 then s else (if t ≡ᵇ 1 then s *ℚ s else m)))
               +ℚ (if t ≡ᵇ 0 then v else (if t ≡ᵇ 1 then v *ℚ (v +ℚ (s +ℚ s)) else m′))
               ≡ o0 +ℚ (if t ≡ᵇ 0 then s +ℚ v else (if t ≡ᵇ 1 then (s +ℚ v) *ℚ (s +ℚ v) else m +ℚ m′))
paired-out-2 o0 s m v m′ zero          = ℚP.+-assoc o0 s v
paired-out-2 o0 s m v m′ (suc zero)    = trans (ℚP.+-assoc o0 (s *ℚ s) _) (cong (o0 +ℚ_) (paired-step-ℚ s v))
paired-out-2 o0 s m v m′ (suc (suc _)) = ℚP.+-assoc o0 m m′

upTo-eq : ∀ {A : Set} {g₁ g₂ : ℕ → A} → (∀ r → g₁ r ≡ g₂ r) → ∀ n → applyUpTo g₁ n ≡ applyUpTo g₂ n
upTo-eq _ zero    = refl
upTo-eq p (suc n) = cong₂ _∷_ (p 0) (upTo-eq (λ r → p (suc r)) n)

upTo-suc : ∀ m n → applyUpTo (λ r → m + suc r) n ≡ applyUpTo (suc m +_) n
upTo-suc m n = upTo-eq (ℕP.+-suc m) n

foldl-shift : ∀ {np} (pc : Fin np → ℕ) (pw : Fin np → ℚ) c₀ k m n acc
            → foldl (λ s j → s +ℚ (if cell {np} {index} pc (j + k) ≡ᵇ c₀
                                    then cell {np} {f64} pw (j + k) else 0ℚ))
                    acc (applyUpTo (m +_) n)
              ≡ foldl (λ s j → s +ℚ (if cell {np} {index} pc j ≡ᵇ c₀
                                      then cell {np} {f64} pw j else 0ℚ))
                      acc (applyUpTo ((k + m) +_) n)
foldl-shift pc pw c₀ k m zero    acc = refl
foldl-shift {np} pc pw c₀ k m (suc n) acc =
  let eq = trans (cong (_+ k) (ℕP.+-identityʳ m))
                 (trans (ℕP.+-comm m k) (sym (ℕP.+-identityʳ (k + m))))
      step = λ (s : ℚ) (j : ℕ) → s +ℚ (if cell {np} {index} pc j ≡ᵇ c₀ then cell {np} {f64} pw j else 0ℚ)
      acc₁ = acc +ℚ (if cell {np} {index} pc (m + 0 + k) ≡ᵇ c₀ then cell {np} {f64} pw (m + 0 + k) else 0ℚ)
      acc₂ = acc +ℚ (if cell {np} {index} pc (k + m + 0) ≡ᵇ c₀ then cell {np} {f64} pw (k + m + 0) else 0ℚ)
      hd  = cong (λ z → acc +ℚ (if cell {np} {index} pc z ≡ᵇ c₀ then cell {np} {f64} pw z else 0ℚ)) eq
      tl1 = cong (foldl (λ s j → s +ℚ (if cell {np} {index} pc (j + k) ≡ᵇ c₀ then cell {np} {f64} pw (j + k) else 0ℚ)) acc₁)
                 (upTo-eq (λ r → ℕP.+-suc m r) n)
      tl2 = cong (foldl step acc₂) (upTo-eq (λ r → trans (ℕP.+-suc (k + m) r) (cong (_+ r) (sym (ℕP.+-suc k m)))) n)
  in trans tl1
       (trans (cong (λ a → foldl (λ s j → s +ℚ (if cell {np} {index} pc (j + k) ≡ᵇ c₀ then cell {np} {f64} pw (j + k) else 0ℚ)) a (applyUpTo (suc m +_) n)) hd)
         (trans (foldl-shift pc pw c₀ k (suc m) n acc₂) (sym tl2)))

foldl-add-zero : ∀ {np} (pc : Fin np → ℕ) (pw : Fin np → ℚ) c₀ k n
               → foldl (λ s j → s +ℚ (if cell {np} {index} pc (j + k) ≡ᵇ c₀ then cell {np} {f64} pw (j + k) else 0ℚ))
                       0ℚ (rangeʳ 0 n)
                 ≡ foldl (λ s j → s +ℚ (if cell {np} {index} pc j ≡ᵇ c₀ then cell {np} {f64} pw j else 0ℚ))
                         0ℚ (applyUpTo (k +_) n)
foldl-add-zero pc pw c₀ k n =
  subst (λ m → foldl (λ s j → s +ℚ (if cell pc (j + k) ≡ᵇ c₀ then cell pw (j + k) else 0ℚ)) 0ℚ (applyUpTo (0 +_) n)
               ≡ foldl (λ s j → s +ℚ (if cell pc j ≡ᵇ c₀ then cell pw j else 0ℚ)) 0ℚ (applyUpTo (m +_) n))
        (ℕP.+-identityʳ k)
        (foldl-shift pc pw c₀ k 0 n 0ℚ)

zip-upTo-bound : ∀ {A : Set} k (xs : List A) {v x}
               → (v , x) ∈ zip (applyUpTo (k +_) (length xs)) xs
               → k ≤ v × v < k + length xs
zip-upTo-bound k (y ∷ ys) (here refl) =
  subst (k ≤_) (sym (ℕP.+-identityʳ k)) ℕP.≤-refl
  , subst (_< k + suc (length ys)) (sym (ℕP.+-identityʳ k))
          (subst (_≤ k + suc (length ys)) (ℕP.+-comm k 1) (ℕP.+-monoʳ-≤ k (s≤s z≤n)))
zip-upTo-bound k (y ∷ ys) {v} {x} (there m) =
  let m′ = subst (λ l → (v , x) ∈ zip l ys) (upTo-suc k (length ys)) m
      lo , hi = zip-upTo-bound (suc k) ys m′
  in ℕP.≤-trans (ℕP.n≤1+n k) lo , subst (v <_) (sym (ℕP.+-suc k (length ys))) hi

------------------------------------------------------------------------
-- Runtime state & slot invariants (parameterized by `a₀`, `chk`, `env`, `θ`)
------------------------------------------------------------------------

module StateFor {Γ₀} (a₀ : Analysis Γ₀) (env : Env) (θ : ℕ → ℚ)
                (z : Sizes) (allSlots : List Slot) (V₀ : ℕ)
                (pPl : Placed a₀ z allSlots)
                (inOuts : ∀ {o v} → o ∈ allSlots → v < V₀ → from o + v * span o + slotOutSize o ≤ outs z)
                (diffDisj : ∀ {o₁ o₂} → o₁ ∈ allSlots → o₂ ∈ allSlots → o₁ ≢ o₂ → ∀ {v₁ v₂} → v₁ < V₀ → v₂ < V₀
                          → Disjoint (from o₁ + v₁ * span o₁) (slotOutSize o₁) (from o₂ + v₂ * span o₂) (slotOutSize o₂))
                (binned : ∀ {o} → o ∈ allSlots → Binned (cells (what o)))
                (pairedOk : ∀ {o} → o ∈ allSlots → how o ≡ paired → PairedForm (what o))
                (howEq : ∀ {o} → o ∈ allSlots → how o ≡ way (kind o) (path o) (size (cells (what o))) a₀)
                where

  NO  = outs z
  N   = carries z
  NP  = pairs z
  NC  = counters z

  ⟪_⟫ : ∀ {A B} → A ⇒ B → ⟦ A ⟧ₒ → ⟦ B ⟧ₒ
  ⟪ f ⟫ = sem env θ f

  θOf : (o : Slot) → ORow (inputs (what o))
  θOf o = inputsFrom θ (inputs (what o)) (θ₀ o)

  baseAt : ℕ → Slot → ℕ
  baseAt v o = from o + v * span o

  slotVec : (o : Slot) → List Record → List (ℚ × ORow (fields o))
  slotVec o rs = concatMap (keptBy o) rs

  headSum′ : ∀ (o : Slot) {s more} → sums (what o) ≡ s ∷ more → ℚ × ORow (fields o) → ℚ
  headSum′ o ps x = lookupV (subst (λ ns → Vec ℚ (length ns)) ps (eachOf (what o) (θOf o) x)) zero

  St : Obj
  St = AtPoint.State z nominal 0 []

  stCar : ⟦ St ⟧ₒ → ⟦ Tup f64 N ⟧ₒ
  stCar s = proj₁ (proj₁ s)

  stCnt : ⟦ St ⟧ₒ → ⟦ Tup index NC ⟧ₒ
  stCnt s = proj₂ (proj₁ s)

  stOut : ⟦ St ⟧ₒ → Fin NO → ℚ
  stOut s = proj₁ (proj₂ s)

  stPC : ⟦ St ⟧ₒ → Fin NP → ℕ
  stPC s = proj₁ (proj₂ (proj₂ s))

  stPW : ⟦ St ⟧ₒ → Fin NP → ℚ
  stPW s = proj₂ (proj₂ (proj₂ s))

  private
    at-addAt-out : ∀ {I} n k (i : I ⇒ IDX) (xs : List (I ⇒ F64)) (t : I ⇒ Array n f64) x j
                 → (j < ⟪ i ⟫ x + k) ⊎ (⟪ i ⟫ x + k + length xs ≤ j)
                 → cell {n} {f64} (⟪ addAt n k i xs t ⟫ x) j ≡ cell {n} {f64} (⟪ t ⟫ x) j
    at-addAt-out = MP.at-addAt-out env θ
    at-addAt-in : ∀ {I} n k (i : I ⇒ IDX) (xs : List (I ⇒ F64)) (t : I ⇒ Array n f64) x (m : Fin (length xs))
                → ⟪ i ⟫ x + k + toℕ m < n
                → cell {n} {f64} (⟪ addAt n k i xs t ⟫ x) (⟪ i ⟫ x + k + toℕ m)
                  ≡ cell {n} {f64} (⟪ t ⟫ x) (⟪ i ⟫ x + k + toℕ m) +ℚ ⟪ lookupList xs m ⟫ x
    at-addAt-in = MP.at-addAt-in env θ
    len-numbers : ∀ {I} (ns : List String) (t : I ⇒ TupObj (nums ns)) → length (numbers ns t) ≡ length ns
    len-numbers = MP.len-numbers env θ
    lookup-numbers : ∀ {I} (ns : List String) (t : I ⇒ TupObj (nums ns)) x (j : Fin (length ns))
                   → ⟪ lookupList (numbers ns t) (subst Fin (sym (len-numbers ns t)) j) ⟫ x
                     ≡ lookupV (toVec ns (tupVal (nums ns) (⟪ t ⟫ x))) j
    lookup-numbers = MP.lookup-numbers env θ
    tupVal-tuple : ∀ {I} (ns : List String) (f : ℕ → I ⇒ F64) x
                 → toVec ns (tupVal (nums ns) (⟪ tuple ns f ⟫ x)) ≡ tabulateF ns (λ k → ⟪ f k ⟫ x)
    tupVal-tuple = MP.tupVal-tuple env θ
    sem-eachₖ : ∀ {I ys} (W : Written ys) θ₀ (w : I ⇒ F64) (y : I ⇒ TupObj ys) x
              → toVec (sums W) (tupVal (nums (sums W)) (⟪ eachₖ W θ₀ w y ⟫ x))
                ≡ eachOf W (inputsFrom θ (inputs W) θ₀) (⟪ w ⟫ x , tupVal ys (⟪ y ⟫ x))
    sem-eachₖ = MP.sem-eachₖ env θ
    sem-endₖ : ∀ {ys} (W : Written ys) θ₀ {I} (t : I ⇒ TupObj (nums (sums W))) x
             → toVec (keeps W) (tupVal (nums (keeps W)) (⟪ endₖ W θ₀ t ⟫ x))
               ≡ endOf W (inputsFrom θ (inputs W) θ₀) (toVec (sums W) (tupVal (nums (sums W)) (⟪ t ⟫ x)))
    sem-endₖ W θ₀ t x = MP.sem-endₖ env θ W θ₀ t x

  nth-is-at : ∀ {I s n} (t : I ⇒ Tup s n) x i (d : I ⇒ ‵ scalar s) (lt : i < n)
            → ⟪ nth n i d t ⟫ x ≡ at-tup (⟪ t ⟫ x) i lt
  nth-is-at {n = suc n} t x zero    d (s≤s _)  = refl
  nth-is-at {n = suc n} t x (suc i) d (s≤s lt) = nth-is-at (π₂ ∘ t) x i d lt

  at-constant : ∀ {I s n} (v : I ⇒ ‵ scalar s) x i (lt : i < n)
              → at-tup (⟪ constant n v ⟫ x) i lt ≡ ⟪ v ⟫ x
  at-constant {n = suc n} v x zero    (s≤s _)  = refl
  at-constant {n = suc n} v x (suc i) (s≤s lt) = at-constant v x i lt

  at-put-≡ : ∀ {I s n} (v : I ⇒ ‵ scalar s) (t : I ⇒ Tup s n) x i (lt : i < n)
           → at-tup (⟪ put n i v t ⟫ x) i lt ≡ ⟪ v ⟫ x
  at-put-≡ {n = suc n} v t x zero    (s≤s _)  = refl
  at-put-≡ {n = suc n} v t x (suc i) (s≤s lt) = at-put-≡ v (π₂ ∘ t) x i lt

  at-put-≢ : ∀ {I s n} (v : I ⇒ ‵ scalar s) (t : I ⇒ Tup s n) x i j (lt : j < n)
           → j ≢ i → at-tup (⟪ put n i v t ⟫ x) j lt ≡ at-tup (⟪ t ⟫ x) j lt
  at-put-≢ {n = suc n} v t x zero    zero    (s≤s _)  ne = ⊥-elim (ne refl)
  at-put-≢ {n = suc n} v t x zero    (suc j) (s≤s lt) _  = refl
  at-put-≢ {n = suc n} v t x (suc i) zero    (s≤s _)  _  = refl
  at-put-≢ {n = suc n} v t x (suc i) (suc j) (s≤s lt) ne =
    at-put-≢ v (π₂ ∘ t) x i j lt (λ p → ne (cong suc p))

  at-adds-out : ∀ {X : Obj} j (xs : List ((X ×ₒ Tup f64 N) ⇒ F64)) x t k (lt : k < N)
              → (k < j ⊎ j + length xs ≤ k)
              → at-tup (⟪ adds N j xs ⟫ (x , t)) k lt ≡ at-tup t k lt
  at-adds-out j []       x t k lt _ = refl
  at-adds-out j (v ∷ xs) x t k lt d =
    trans (at-adds-out (suc j) xs x _ k lt (step d)) (at-put-≢ _ π₂ (x , t) j k lt (ne d))
    where
      step : k < j ⊎ j + suc (length xs) ≤ k → k < suc j ⊎ suc j + length xs ≤ k
      step (inj₁ k<j) = inj₁ (ℕP.<-trans k<j (ℕP.n<1+n j))
      step (inj₂ le)  = inj₂ (subst (_≤ k) (ℕP.+-suc j (length xs)) le)
      ne : k < j ⊎ j + suc (length xs) ≤ k → k ≢ j
      ne (inj₁ k<j) eq = ℕP.<-irrefl eq k<j
      ne (inj₂ le)  eq =
        ℕP.<-irrefl (sym eq)
          (ℕP.≤-trans (subst (_≤ j + suc (length xs)) (ℕP.+-comm j 1)
                             (ℕP.+-monoʳ-≤ j (s≤s z≤n))) le)

  private
    adds-cong : ∀ {X : Obj} j (xs ys : List ((X ×ₒ Tup f64 N) ⇒ F64)) (x : ⟦ X ⟧ₒ) (t : ⟦ Tup f64 N ⟧ₒ)
              → length xs ≡ length ys
              → (∀ (t′ : ⟦ Tup f64 N ⟧ₒ) (m : Fin (length xs)) (m′ : Fin (length ys)) → toℕ m ≡ toℕ m′ → ⟪ lookupList xs m ⟫ (x , t′) ≡ ⟪ lookupList ys m′ ⟫ (x , t′))
              → ⟪ adds N j xs ⟫ (x , t) ≡ ⟪ adds N j ys ⟫ (x , t)
    adds-cong j [] [] _ _ _ _ = refl
    adds-cong {X} j (u ∷ xs) (v ∷ ys) x t len eq =
      let h = eq t zero zero refl
          t′ = ⟪ put N j (two addF (nth N j zeroF π₂) u) π₂ ⟫ (x , t)
          eT = put-cong N j _ _ π₂ (x , t) (cong (⟪ nth N j zeroF π₂ ⟫ (x , t) +ℚ_) h)
      in trans (adds-cong (suc j) xs ys x t′ (ℕP.suc-injective len)
                 (λ t″ m m′ p → eq t″ (suc m) (suc m′) (cong suc p)))
               (cong (λ tt → ⟪ adds N (suc j) ys ⟫ (x , tt)) eT)
      where
        put-cong : ∀ n i (a b : (X ×ₒ Tup f64 N) ⇒ ‵ scalar f64) (tt : (X ×ₒ Tup f64 N) ⇒ Tup f64 n) z → ⟪ a ⟫ z ≡ ⟪ b ⟫ z → ⟪ put n i a tt ⟫ z ≡ ⟪ put n i b tt ⟫ z
        put-cong zero    _       _ _ _  _ _ = refl
        put-cong (suc n) zero    a b tt z p = cong (_, ⟪ π₂ ∘ tt ⟫ z) p
        put-cong (suc n) (suc i) a b tt z p = cong (⟪ π₁ ∘ tt ⟫ z ,_) (put-cong n i a b (π₂ ∘ tt) z p)

  at-adds-in-numbers : ∀ {X : Obj} j (ns : List String) (t₀ : X ⇒ TupObj (nums ns))
                         x t (m : Fin (length ns)) (lt : j + toℕ m < N)
                     → at-tup (⟪ adds N j (numbers ns (t₀ ∘ π₁)) ⟫ (x , t)) (j + toℕ m) lt
                       ≡ at-tup t (j + toℕ m) lt +ℚ lookupV (toVec ns (tupVal (nums ns) (⟪ t₀ ⟫ x))) m
  at-adds-in-numbers j (nm ∷ ns) t₀ x t zero lt =
    let eq = ℕP.+-identityʳ j
        lt′ = subst (_< N) eq lt
        t′ = ⟪ put N j (two addF (nth N j zeroF π₂) (π₁ ∘ t₀ ∘ π₁)) π₂ ⟫ (x , t)
        eN = nth-is-at π₂ (x , t) j zeroF lt′
    in trans (at-tup-cong (⟪ adds N (suc j) (numbers ns (π₂ ∘ (t₀ ∘ π₁))) ⟫ (x , t′)) eq lt lt′)
         (trans (at-adds-out (suc j) (numbers ns (π₂ ∘ (t₀ ∘ π₁))) x t′ j lt′ (inj₁ (ℕP.n<1+n j)))
           (trans (at-put-≡ _ π₂ (x , t) j lt′)
             (trans (cong (_+ℚ _) eN)
                    (cong (_+ℚ _) (at-tup-cong t (sym eq) lt′ lt)))))
  at-adds-in-numbers j (nm ∷ ns) t₀ x t (suc m) lt =
    trans (cong (λ tt → at-tup tt (j + suc (toℕ m)) lt) eqA)
      (trans (at-tup-cong (⟪ adds N (suc j) (numbers ns ((π₂ ∘ t₀) ∘ π₁)) ⟫ (x , t′)) eq lt lt′)
        (trans (at-adds-in-numbers (suc j) ns (π₂ ∘ t₀) x t′ m lt′)
          (trans (cong (_+ℚ _) (at-put-≢ _ π₂ (x , t) j (suc j + toℕ m) lt′ ne))
                 (cong (_+ℚ _) (at-tup-cong t (sym eq) lt′ lt)))))
    where
      eq = ℕP.+-suc j (toℕ m)
      lt′ = subst (_< N) eq lt
      t′ = ⟪ put N j (two addF (nth N j zeroF π₂) (π₁ ∘ t₀ ∘ π₁)) π₂ ⟫ (x , t)
      ne : suc j + toℕ m ≢ j
      ne p = ℕP.<-irrefl (sym (trans eq p))
               (subst (_≤ j + suc (toℕ m)) (ℕP.+-comm j 1) (ℕP.+-monoʳ-≤ j (s≤s z≤n)))
      aux : ∀ ms (u₁ u₂ : _ ⇒ TupObj (nums ms)) t″ → ⟪ u₁ ⟫ (x , t″) ≡ ⟪ u₂ ⟫ (x , t″)
          → ∀ a b → toℕ a ≡ toℕ b → ⟪ lookupList (numbers ms u₁) a ⟫ (x , t″) ≡ ⟪ lookupList (numbers ms u₂) b ⟫ (x , t″)
      aux (_ ∷ ms) u₁ u₂ t″ eu zero    zero    _ = cong proj₁ eu
      aux (_ ∷ ms) u₁ u₂ t″ eu (suc a) (suc b) p = aux ms (π₂ ∘ u₁) (π₂ ∘ u₂) t″ (cong proj₂ eu) a b (ℕP.suc-injective p)
      eqA = adds-cong (suc j) (numbers ns (π₂ ∘ (t₀ ∘ π₁))) (numbers ns ((π₂ ∘ t₀) ∘ π₁)) x t′
              (trans (len-numbers ns _) (sym (len-numbers ns _)))
              (λ t″ a b p → aux ns (π₂ ∘ (t₀ ∘ π₁)) ((π₂ ∘ t₀) ∘ π₁) t″ refl a b p)

  at-adds-in-π₁ : ∀ j (ns : List String) (x : ⟦ TupObj (nums ns) ⟧ₒ) t (m : Fin (length ns)) (lt : j + toℕ m < N)
                → at-tup (⟪ adds N j (numbers ns π₁) ⟫ (x , t)) (j + toℕ m) lt
                  ≡ at-tup t (j + toℕ m) lt +ℚ lookupV (toVec ns (tupVal (nums ns) x)) m
  at-adds-in-π₁ j ns x t m lt =
    trans (cong (λ tt → at-tup tt (j + toℕ m) lt)
                (adds-cong j (numbers ns π₁) (numbers ns (id ∘ π₁)) x t
                  (trans (len-numbers ns _) (sym (len-numbers ns _)))
                  (λ t″ a b p → aux ns π₁ (id ∘ π₁) t″ refl a b p)))
          (at-adds-in-numbers j ns id x t m lt)
    where
      aux : ∀ ms (u₁ u₂ : (TupObj (nums ns) ×ₒ Tup f64 N) ⇒ TupObj (nums ms)) t″ → ⟪ u₁ ⟫ (x , t″) ≡ ⟪ u₂ ⟫ (x , t″)
          → ∀ a b → toℕ a ≡ toℕ b → ⟪ lookupList (numbers ms u₁) a ⟫ (x , t″) ≡ ⟪ lookupList (numbers ms u₂) b ⟫ (x , t″)
      aux (_ ∷ ms) u₁ u₂ t″ eu zero    zero    _ = cong proj₁ eu
      aux (_ ∷ ms) u₁ u₂ t″ eu (suc a) (suc b) p = aux ms (π₂ ∘ u₁) (π₂ ∘ u₂) t″ (cong proj₂ eu) a b (ℕP.suc-injective p)

  -- Invariants.
  SlotOK : ℕ → (Fin NO → ℚ) → ⟦ St ⟧ₒ → List Record → (o : Slot) → Set
  SlotOK v out₀ st rs o =
    let W  = what o ; xs = slotVec o rs ; K = length (keeps W) ; b = baseAt v o
    in (how o ≡ direct →
         length xs ≤ 1
       × (∀ c → c < size (cells W) → ∀ (j : Fin K) →
            cell {NO} {f64} (stOut st) (b + c * K + toℕ j)
            ≡ cell {NO} {f64} out₀ (b + c * K + toℕ j) +ℚ lookupV (of (output W (θOf o)) xs c) j))
     × (how o ≡ carried →
         (∀ c → c < size (cells W) → ∀ (j : Fin K) →
            cell {NO} {f64} (stOut st) (b + c * K + toℕ j) ≡ cell {NO} {f64} out₀ (b + c * K + toℕ j))
       × (∀ (j : Fin (length (sums W))) (lt : sums₀ o + toℕ j < N) →
            at-tup (stCar st) (sums₀ o + toℕ j) lt ≡ lookupV (sumsOf W (θOf o) xs 0) j))
     × (how o ≡ paired →
         (∀ (lt : counter₀ o < NC) → at-tup (stCnt st) (counter₀ o) lt ≡ length xs)
       × (∀ c → c < size (cells W) → ∀ (j : Fin K) →
            cell {NO} {f64} (stOut st) (b + c * K + toℕ j)
            ≡ cell {NO} {f64} out₀ (b + c * K + toℕ j) +ℚ lookupV (of (output W (θOf o)) xs c) j)
       × (∀ {s more} (ps : sums W ≡ s ∷ more) q (lt : q < length xs) →
            cell {NP} {index} (stPC st) (pairs₀ o + q) ≡ cellOf (cells W) (proj₂ (nthL xs q lt))
          × cell {NP} {f64}   (stPW st) (pairs₀ o + q) ≡ headSum′ o ps (nthL xs q lt)))

  slot-idx-in : ∀ {v o c} → c < size (cells (what o)) → ∀ (j : Fin (length (keeps (what o))))
              → baseAt v o ≤ baseAt v o + c * length (keeps (what o)) + toℕ j
              × baseAt v o + c * length (keeps (what o)) + toℕ j < baseAt v o + slotOutSize o
  slot-idx-in {v} {o} {c} c< j =
    let b = baseAt v o ; K = length (keeps (what o))
    in subst (b ≤_) (sym (ℕP.+-assoc b (c * K) (toℕ j))) (ℕP.m≤m+n b (c * K + toℕ j))
     , subst (_< b + slotOutSize o) (sym (ℕP.+-assoc b (c * K) (toℕ j))) (ℕP.+-monoʳ-< b (cell-idx-< j c<))

  slot-out-≢ : ∀ {v live o₁ o₂} → v < V₀ → (∀ {s} → s ∈ live → s ∈ allSlots)
             → o₁ ∈ live → o₂ ∈ live → o₁ ≢ o₂
             → ∀ c → c < size (cells (what o₁)) → ∀ (j : Fin (length (keeps (what o₁))))
             → let k = baseAt v o₁ + c * length (keeps (what o₁)) + toℕ j
               in k < baseAt v o₂ ⊎ baseAt v o₂ + slotOutSize o₂ ≤ k
  slot-out-≢ {v} {o₁ = o₁} {o₂} v<V sub m₁ m₂ ne c c< j =
    let lo , hi = slot-idx-in {v} {o₁} c< j
    in in-disj-out (diffDisj (sub m₁) (sub m₂) ne v<V v<V) lo hi

  budget : Slot → List Record → Set
  budget o rs =
      (how o ≡ direct → length (slotVec o rs) ≤ 1)
    × (how o ≡ paired → length (slotVec o rs) ≤ capOf a₀ o)

  budget-left : ∀ {o rs₁ rs₂} → budget o (rs₁ ++ rs₂) → budget o rs₁
  budget-left {o} {rs₁} {rs₂} (hD , hP) =
      (λ hd → length-≤-++-left (slotVec o rs₁) (slotVec o rs₂)
                (subst (λ l → length l ≤ 1) (LP.concatMap-++ (keptBy o) rs₁ rs₂) (hD hd)))
    , (λ hp → length-≤-++-left (slotVec o rs₁) (slotVec o rs₂)
                (subst (λ l → length l ≤ capOf a₀ o) (LP.concatMap-++ (keptBy o) rs₁ rs₂) (hP hp)))

  ------------------------------------------------------------------------
  -- One point `(u, v, live, out₀)`
  ------------------------------------------------------------------------

  module AtPt (u : Point) (v : ℕ) (v<V : v < V₀) (live : List Slot)
              (sub : ∀ {s} → s ∈ live → s ∈ allSlots) (dj : Distinct live)
              (out₀ : Fin NO → ℚ) where

    record StateOK (st : ⟦ St ⟧ₒ) (rs : List Record) : Set where
      field
        outside : ∀ k → (∀ {o} → o ∈ live → k < baseAt v o ⊎ baseAt v o + slotOutSize o ≤ k)
                → cell {NO} {f64} (stOut st) k ≡ cell {NO} {f64} out₀ k
        slotsOK : ∀ {o} → o ∈ live → SlotOK v out₀ st rs o

    open StateOK public

    initSt : (Fin NP → ℕ) → (Fin NP → ℚ) → ⟦ St ⟧ₒ
    initSt pc pw = (⟪ constant {𝟙} N zeroF ⟫ (Level.lift Unit.tt) , ⟪ constant {𝟙} NC (idx 0) ⟫ (Level.lift Unit.tt)) , (out₀ , (pc , pw))

    stateOK-init : ∀ pc pw → StateOK (initSt pc pw) []
    stateOK-init pc pw = record
      { outside = λ k _ → refl
      ; slotsOK = λ {o} _ →
          (λ _ → z≤n , λ c _ j → trans (sym (ℚP.+-identityʳ _))
                                       (cong (cell {NO} {f64} out₀ _ +ℚ_) (sym (lookup-of-zero (what o) (θOf o) c j))))
        , (λ _ → (λ c _ j → refl)
               , λ j lt → trans (at-constant zeroF _ _ lt) (sym (replicate-lookup 0ℚ j)))
        , (λ _ → (λ lt → at-constant (idx 0) _ _ lt)
               , (λ c _ j → trans (sym (ℚP.+-identityʳ _))
                                  (cong (cell {NO} {f64} out₀ _ +ℚ_) (sym (lookup-of-zero (what o) (θOf o) c j))))
               , λ _ _ ()) }

    stateOK-cong : ∀ {st rs₁ rs₂}
                 → (∀ {o} → o ∈ live → slotVec o rs₁ ≡ slotVec o rs₂)
                 → StateOK st rs₁ → StateOK st rs₂
    stateOK-cong {st} {rs₁} {rs₂} eq S = record
      { outside = outside S
      ; slotsOK = λ {o} m → go o (eq m) (slotsOK S m) }
      where
        go : ∀ o → slotVec o rs₁ ≡ slotVec o rs₂ → SlotOK v out₀ st rs₁ o → SlotOK v out₀ st rs₂ o
        go o p (hD , hC , hP) =
            (λ hd → subst (λ xs → length xs ≤ 1
                                × (∀ c → c < size (cells (what o)) → ∀ j →
                                     cell {NO} {f64} (stOut st) _ ≡ cell {NO} {f64} out₀ _
                                       +ℚ lookupV (of (output (what o) (θOf o)) xs c) j)) p (hD hd))
          , (λ hc → subst (λ xs → _ × (∀ j lt → at-tup (stCar st) (sums₀ o + toℕ j) lt
                                                ≡ lookupV (sumsOf (what o) (θOf o) xs 0) j)) p (hC hc))
          , (λ hp → subst (λ xs → (∀ lt → at-tup (stCnt st) (counter₀ o) lt ≡ length xs)
                                × (∀ c → c < size (cells (what o)) → ∀ j →
                                     cell {NO} {f64} (stOut st) _ ≡ cell {NO} {f64} out₀ _
                                       +ℚ lookupV (of (output (what o) (θOf o)) xs c) j)
                                × (∀ {s more} ps q lt →
                                     cell {NP} {index} (stPC st) (pairs₀ o + q) ≡ cellOf (cells (what o)) (proj₂ (nthL xs q lt))
                                   × cell {NP} {f64}   (stPW st) (pairs₀ o + q) ≡ headSum′ o ps (nthL xs q lt))) p (hP hp))

    same-vec-mis : ∀ {o rs r} → (∀ {o′} → o′ ∈ live → o′ ≢ o → keptBy o′ r ≡ [])
                 → ∀ {o′} → o′ ∈ live → o′ ≢ o → slotVec o′ (rs ++ [ r ]) ≡ slotVec o′ rs
    same-vec-mis {rs = rs} {r} mis {o′} m′ ne =
      trans (LP.concatMap-++ (keptBy o′) rs [ r ])
            (trans (cong (slotVec o′ rs ++_) (trans (concatMap-single (keptBy o′) r) (mis m′ ne)))
                   (LP.++-identityʳ (slotVec o′ rs)))

    -- Direct step (`how o ≡ direct`): proved on the already-reduced `addAt` term.
    direct-ok : ∀ {I} (o : Slot) (c : I ⇒ I1) (w : I ⇒ F64) (y : I ⇒ TupObj (fields o))
                  (s : I ⇒ St) (x : ⟦ I ⟧ₒ) (rs : List Record) (r : Record)
              → o ∈ live → how o ≡ direct → ⟪ c ⟫ x ≡ true
              → keptBy o r ≡ (⟪ w ⟫ x , tupVal (fields o) (⟪ y ⟫ x)) ∷ []
              → (∀ {o′} → o′ ∈ live → o′ ≢ o → keptBy o′ r ≡ [])
              → length (slotVec o (rs ++ [ r ])) ≤ 1
              → StateOK (⟪ s ⟫ x) rs
              → StateOK (⟪ AtPoint.keep z u v live (what o) o c w y s ⟫ x) (rs ++ [ r ])
    direct-ok o@(record { how = carried }) _ _ _ _ _ _ _ _ () _ _ _ _ _
    direct-ok o@(record { how = paired })  _ _ _ _ _ _ _ _ () _ _ _ _ _
    direct-ok o@(record { how = direct }) c w y s x rs r m hd hc match mis le1 S =
      subst (λ t → StateOK t (rs ++ [ r ])) (sym st′-eq) body-ok
      where
        W = what o ; K = length (keeps W) ; b = baseAt v o
        w₀ = ⟪ w ⟫ x ; y₀ = tupVal (fields o) (⟪ y ⟫ x) ; c₀ = cellOf (cells W) y₀
        xs = slotVec o rs ; c₀< = cellOf-< (cells W) (binned (sub m)) y₀ ; st₀ = ⟪ s ⟫ x
        Q : Obj
        Q = (IDX ×ₒ TupObj (nums (keeps W))) ×ₒ Array NO f64
        qArg : ⟦ Q ⟧ₒ
        qArg = (⟪ times K (cellₖ (cells W) y) +ᵢ b ⟫ x , ⟪ endₖ W (θ₀ o) (eachₖ W (θ₀ o) w y) ⟫ x) , stOut st₀
        out′ : Fin NO → ℚ
        out′ = ⟪ addAt NO 0 (π₁ ∘ π₁) (numbers (keeps W) (π₂ ∘ π₁)) π₂ ⟫ qArg
        st′ : ⟦ St ⟧ₒ
        st′ = (stCar st₀ , stCnt st₀) , (out′ , (stPC st₀ , stPW st₀))
        st′-eq : ⟪ AtPoint.keep z u v live W o c w y s ⟫ x ≡ st′
        st′-eq rewrite hc = refl
        xs-eq : slotVec o (rs ++ [ r ]) ≡ xs ++ [ (w₀ , y₀) ]
        xs-eq = trans (LP.concatMap-++ (keptBy o) rs [ r ])
                      (cong (xs ++_) (trans (concatMap-single (keptBy o) r) match))
        xs-empty : xs ≡ []
        xs-empty = aux xs (subst (λ l → length l ≤ 1) xs-eq le1)
          where
            aux : ∀ l → length (l ++ [ (w₀ , y₀) ]) ≤ 1 → l ≡ []
            aux []      _       = refl
            aux (_ ∷ l) (s≤s q) = ⊥-elim (aux0 l q)
              where
                aux0 : ∀ l′ → length (l′ ++ [ (w₀ , y₀) ]) ≤ 0 → ⊥
                aux0 []      ()
                aux0 (_ ∷ _) ()
        piQ : Q ⇒ IDX
        piQ = π₁ ∘ π₁
        idx-eq : ⟪ piQ ⟫ qArg ≡ b + c₀ * K
        idx-eq = trans (+ᵢ-correct env θ (times K (cellₖ (cells W) y)) b x)
                   (trans (cong (λ ci → ci * K + b) (cellₖ-correct env θ (cells W) y x))
                          (ℕP.+-comm (c₀ * K) b))
        lenK : length (numbers {Q} (keeps W) (π₂ ∘ π₁)) ≡ K
        lenK = len-numbers {Q} (keeps W) (π₂ ∘ π₁)
        hOut : ∀ k → (k < b ⊎ b + slotOutSize o ≤ k) → cell {NO} {f64} out′ k ≡ cell {NO} {f64} (stOut st₀) k
        hOut k out =
          at-addAt-out {Q} NO 0 (π₁ ∘ π₁) (numbers (keeps W) (π₂ ∘ π₁)) π₂ qArg k
            (subst (λ iv → k < iv + 0 ⊎ iv + 0 + length (numbers {Q} (keeps W) (π₂ ∘ π₁)) ≤ k)
                   (sym idx-eq) (step out))
          where
            step : k < b ⊎ b + slotOutSize o ≤ k
                 → k < b + c₀ * K + 0 ⊎ b + c₀ * K + 0 + length (numbers {Q} (keeps W) (π₂ ∘ π₁)) ≤ k
            step (inj₁ lt) = inj₁ (subst (k <_) (sym (ℕP.+-identityʳ _)) (ℕP.<-≤-trans lt (ℕP.m≤m+n b (c₀ * K))))
            step (inj₂ le) = inj₂ (ℕP.≤-trans
              (subst (_≤ b + slotOutSize o)
                (sym (trans (cong (_+ length (numbers {Q} (keeps W) (π₂ ∘ π₁))) (ℕP.+-identityʳ (b + c₀ * K)))
                            (cong (b + c₀ * K +_) lenK)))
                (subst (_≤ b + size (cells W) * K) (sym (ℕP.+-assoc b (c₀ * K) K))
                  (ℕP.+-monoʳ-≤ b (subst (_≤ size (cells W) * K) (ℕP.+-comm K (c₀ * K)) (ℕP.*-monoˡ-≤ K c₀<))))) le)
        goCell : ∀ c′ → c′ < size (cells W) → ∀ (j : Fin K)
               → cell {NO} {f64} (stOut st₀) (b + c′ * K + toℕ j)
                 ≡ cell {NO} {f64} out₀ (b + c′ * K + toℕ j) +ℚ lookupV (of (output W (θOf o)) xs c′) j
               → cell {NO} {f64} out′ (b + c′ * K + toℕ j)
                 ≡ cell {NO} {f64} out₀ (b + c′ * K + toℕ j) +ℚ lookupV (of (output W (θOf o)) (slotVec o (rs ++ [ r ])) c′) j
        goCell c′ c′< j oldV with c′ ℕP.≟ c₀
        ... | yes refl =
          let m′ = subst Fin (sym lenK) j
              ltNO = ℕP.<-≤-trans (proj₂ (slot-idx-in {v} {o} c₀< j)) (inOuts (sub m) v<V)
              idxK = trans (cong (λ iv → iv + 0 + toℕ m′) idx-eq)
                       (trans (cong (_+ toℕ m′) (ℕP.+-identityʳ (b + c₀ * K)))
                              (cong (b + c₀ * K +_) (toℕ-subst (sym lenK) j)))
              inAt = at-addAt-in {Q} NO 0 (π₁ ∘ π₁) (numbers (keeps W) (π₂ ∘ π₁)) π₂ qArg m′ (subst (_< NO) (sym idxK) ltNO)
              valEq = trans (lookup-numbers {Q} (keeps W) (π₂ ∘ π₁) qArg j)
                        (cong (λ vv → lookupV vv j)
                          (trans (sem-endₖ W (θ₀ o) (eachₖ W (θ₀ o) w y) x)
                            (cong (endOf W (θOf o))
                              (trans (sem-eachₖ W (θ₀ o) w y x)
                                     (sym (trans (sumsOf-snoc-≡ W (θOf o) [] (w₀ , y₀) c₀ refl)
                                                 (VecP.zipWith-identityˡ ℚP.+-identityˡ _)))))))
              eqS = trans xs-eq (cong (_++ [ (w₀ , y₀) ]) xs-empty)
              old0 = trans oldV (trans (cong (cell {NO} {f64} out₀ (b + c₀ * K + toℕ j) +ℚ_)
                                             (trans (cong (λ l → lookupV (of (output W (θOf o)) l c₀) j) xs-empty)
                                                    (lookup-of-zero W (θOf o) c₀ j)))
                                       (ℚP.+-identityʳ (cell {NO} {f64} out₀ (b + c₀ * K + toℕ j))))
          in trans (subst (λ k → cell {NO} {f64} out′ k ≡ cell {NO} {f64} (stOut st₀) k +ℚ ⟪ lookupList (numbers {Q} (keeps W) (π₂ ∘ π₁)) m′ ⟫ qArg) idxK inAt)
               (trans (cong₂ _+ℚ_ old0 valEq)
                      (cong (λ l → cell {NO} {f64} out₀ (b + c₀ * K + toℕ j) +ℚ lookupV (of (output W (θOf o)) l c₀) j) (sym eqS)))
        ... | no ne =
          let outC = at-addAt-out {Q} NO 0 (π₁ ∘ π₁) (numbers (keeps W) (π₂ ∘ π₁)) π₂ qArg (b + c′ * K + toℕ j)
                       (subst (λ iv → b + c′ * K + toℕ j < iv + 0 ⊎ iv + 0 + length (numbers {Q} (keeps W) (π₂ ∘ π₁)) ≤ b + c′ * K + toℕ j)
                              (sym idx-eq)
                              (subst (λ l → b + c′ * K + toℕ j < b + c₀ * K + 0 ⊎ b + c₀ * K + 0 + l ≤ b + c′ * K + toℕ j)
                                     (sym lenK)
                                     (subst₂ _⊎_ (cong (b + c′ * K + toℕ j <_) (sym (ℕP.+-identityʳ _)))
                                                 (cong (λ zz → zz + K ≤ b + c′ * K + toℕ j) (sym (ℕP.+-identityʳ _)))
                                                 (cell-slice-out j ne))))
              eqS = trans xs-eq (cong (_++ [ (w₀ , y₀) ]) xs-empty)
              zEq = trans (cong (λ l → lookupV (of (output W (θOf o)) l c′) j) eqS)
                      (trans (cong (λ vv → lookupV (endOf W (θOf o) vv) j)
                                   (sumsOf-snoc-≢ W (θOf o) [] (w₀ , y₀) c′ (λ p → ne (sym p))))
                             (lookup-of-zero W (θOf o) c′ j))
              old0 = trans oldV (cong (cell {NO} {f64} out₀ _ +ℚ_)
                                      (trans (cong (λ l → lookupV (of (output W (θOf o)) l c′) j) xs-empty)
                                             (lookup-of-zero W (θOf o) c′ j)))
          in trans outC (trans old0 (cong (cell {NO} {f64} out₀ _ +ℚ_) (sym zEq)))
        newOk : SlotOK v out₀ st′ (rs ++ [ r ]) o
        newOk =
            (λ _ → le1 , λ c′ c′< j → goCell c′ c′< j (proj₂ (proj₁ (slotsOK S m) hd) c′ c′< j))
          , (λ hc′ → ⊥-elim (contradiction (trans (sym hd) hc′) (λ ())))
          , (λ hp′ → ⊥-elim (contradiction (trans (sym hd) hp′) (λ ())))
        goSlot : ∀ o′ → o′ ∈ live → o′ ≡ o ⊎ o′ ≢ o → SlotOK v out₀ st′ (rs ++ [ r ]) o′
        goSlot o′ _  (inj₁ refl) = newOk
        goSlot o′ m′ (inj₂ ne)   =
          let eqV = sym (same-vec-mis {o = o} {rs = rs} {r = r} mis m′ ne) ; ok′ = slotsOK S m′
              keepO = λ c′ c′< j → hOut _ (slot-out-≢ v<V sub m′ m ne c′ c′< j)
              ok″ : SlotOK v out₀ st′ rs o′
              ok″ = (λ hd′ → proj₁ (proj₁ ok′ hd′) , λ c′ c′< j → trans (keepO c′ c′< j) (proj₂ (proj₁ ok′ hd′) c′ c′< j))
                  , (λ hc′ → (λ c′ c′< j → trans (keepO c′ c′< j) (proj₁ (proj₁ (proj₂ ok′) hc′) c′ c′< j))
                           , proj₂ (proj₁ (proj₂ ok′) hc′))
                  , (λ hp′ → proj₁ (proj₂ (proj₂ ok′) hp′)
                           , (λ c′ c′< j → trans (keepO c′ c′< j) (proj₁ (proj₂ (proj₂ (proj₂ ok′) hp′)) c′ c′< j))
                           , proj₂ (proj₂ (proj₂ (proj₂ ok′) hp′)))
          in subst (λ xs′ →
               let W′ = what o′ ; K′ = length (keeps W′) ; b′ = baseAt v o′
               in (how o′ ≡ direct → length xs′ ≤ 1 × (∀ c′ → c′ < size (cells W′) → ∀ (j : Fin K′) → cell {NO} {f64} (stOut st′) (b′ + c′ * K′ + toℕ j) ≡ cell {NO} {f64} out₀ (b′ + c′ * K′ + toℕ j) +ℚ lookupV (of (output W′ (θOf o′)) xs′ c′) j))
                × (how o′ ≡ carried → (∀ c′ → c′ < size (cells W′) → ∀ (j : Fin K′) → cell {NO} {f64} (stOut st′) (b′ + c′ * K′ + toℕ j) ≡ cell {NO} {f64} out₀ (b′ + c′ * K′ + toℕ j))
                                    × (∀ (j : Fin (length (sums W′))) (lt : sums₀ o′ + toℕ j < N) → at-tup (stCar st′) (sums₀ o′ + toℕ j) lt ≡ lookupV (sumsOf W′ (θOf o′) xs′ 0) j))
                × (how o′ ≡ paired → (∀ (lt : counter₀ o′ < NC) → at-tup (stCnt st′) (counter₀ o′) lt ≡ length xs′)
                                   × (∀ c′ → c′ < size (cells W′) → ∀ (j : Fin K′) → cell {NO} {f64} (stOut st′) (b′ + c′ * K′ + toℕ j) ≡ cell {NO} {f64} out₀ (b′ + c′ * K′ + toℕ j) +ℚ lookupV (of (output W′ (θOf o′)) xs′ c′) j)
                                   × (∀ {s more} (ps : sums W′ ≡ s ∷ more) q (lt : q < length xs′) → cell {NP} {index} (stPC st′) (pairs₀ o′ + q) ≡ cellOf (cells W′) (proj₂ (nthL xs′ q lt)) × cell {NP} {f64} (stPW st′) (pairs₀ o′ + q) ≡ headSum′ o′ ps (nthL xs′ q lt))))
               eqV ok″
        body-ok : StateOK st′ (rs ++ [ r ])
        body-ok = record
          { outside = λ k outAll → trans (hOut k (outAll m)) (outside S k outAll)
          ; slotsOK = λ {o′} m′ → goSlot o′ m′ (dec-slot-eq dj m′ m) }

    -- Carried step (`how o ≡ carried`).
    carried-ok : ∀ {I} (o : Slot) (c : I ⇒ I1) (w : I ⇒ F64) (y : I ⇒ TupObj (fields o))
                   (s : I ⇒ St) (x : ⟦ I ⟧ₒ) (rs : List Record) (r : Record)
               → o ∈ live → how o ≡ carried → ⟪ c ⟫ x ≡ true
               → keptBy o r ≡ (⟪ w ⟫ x , tupVal (fields o) (⟪ y ⟫ x)) ∷ []
               → (∀ {o′} → o′ ∈ live → o′ ≢ o → keptBy o′ r ≡ [])
               → StateOK (⟪ s ⟫ x) rs
               → StateOK (⟪ AtPoint.keep z u v live (what o) o c w y s ⟫ x) (rs ++ [ r ])
    carried-ok (record { how = direct })  _ _ _ _ _ _ _ _ () _ _ _ _
    carried-ok (record { how = paired })  _ _ _ _ _ _ _ _ () _ _ _ _
    carried-ok o@(record { how = carried }) c w y s x rs r m hc hd match mis S =
      subst (λ t → StateOK t (rs ++ [ r ])) (sym st′-eq) body-ok
      where
        W = what o ; w₀ = ⟪ w ⟫ x ; y₀ = tupVal (fields o) (⟪ y ⟫ x) ; xs = slotVec o rs
        sz1 = carried-size-1 a₀ (trans (sym (howEq (sub m))) hc)
        c0 : cellOf (cells W) y₀ ≡ 0
        c0 = aux (cellOf (cells W) y₀) (subst (cellOf (cells W) y₀ <_) sz1 (cellOf-< (cells W) (binned (sub m)) y₀))
          where
            aux : ∀ k → k < 1 → k ≡ 0
            aux zero    _ = refl
            aux (suc _) (s≤s ())
        xs-eq : slotVec o (rs ++ [ r ]) ≡ xs ++ [ (w₀ , y₀) ]
        xs-eq = trans (LP.concatMap-++ (keptBy o) rs [ r ])
                      (cong (xs ++_) (trans (concatMap-single (keptBy o) r) match))
        st₀ = ⟪ s ⟫ x
        car′ : ⟦ Tup f64 N ⟧ₒ
        car′ = ⟪ adds N (sums₀ o) (numbers (sums W) π₁) ⟫ (⟪ eachₖ W (θ₀ o) w y ⟫ x , stCar st₀)
        st′ : ⟦ St ⟧ₒ
        st′ = (car′ , stCnt st₀) , (stOut st₀ , (stPC st₀ , stPW st₀))
        st′-eq : ⟪ AtPoint.keep z u v live W o c w y s ⟫ x ≡ st′
        st′-eq rewrite hd = refl
        newOk : SlotOK v out₀ st′ (rs ++ [ r ]) o
        newOk =
            (λ hd′ → ⊥-elim (contradiction (trans (sym hc) hd′) (λ ())))
          , (λ _ → proj₁ (proj₁ (proj₂ (slotsOK S m)) hc)
                 , λ j lt →
                     let oldV = proj₂ (proj₁ (proj₂ (slotsOK S m)) hc) j lt
                         upd = at-adds-in-π₁ (sums₀ o) (sums W) (⟪ eachₖ W (θ₀ o) w y ⟫ x) (stCar st₀) j lt
                         val = cong (λ vv → lookupV vv j) (sem-eachₖ W (θ₀ o) w y x)
                         sEq = sumsOf-snoc-≡ W (θOf o) xs (w₀ , y₀) 0 c0
                     in trans upd
                          (trans (cong₂ _+ℚ_ oldV val)
                            (trans (sym (zipWith-lookup (sumsOf W (θOf o) xs 0) (eachOf W (θOf o) (w₀ , y₀)) j))
                                   (trans (cong (λ vv → lookupV vv j) (sym sEq))
                                          (cong (λ l → lookupV (sumsOf W (θOf o) l 0) j) (sym xs-eq))))))
          , (λ hp′ → ⊥-elim (contradiction (trans (sym hc) hp′) (λ ())))
        goSlot : ∀ o′ → o′ ∈ live → o′ ≡ o ⊎ o′ ≢ o → SlotOK v out₀ st′ (rs ++ [ r ]) o′
        goSlot o′ _  (inj₁ refl) = newOk
        goSlot o′ m′ (inj₂ ne)   =
          let eqV = sym (same-vec-mis {o = o} {rs = rs} {r = r} mis m′ ne) ; ok′ = slotsOK S m′
              ok″ : SlotOK v out₀ st′ rs o′
              ok″ = proj₁ ok′
                  , (λ hc′ → proj₁ (proj₁ (proj₂ ok′) hc′)
                           , λ j lt →
                               let outD = in-disj-out (carryDisj pPl (sub m′) (sub m) hc′ hc ne)
                                            (ℕP.m≤m+n (sums₀ o′) (toℕ j)) (ℕP.+-monoʳ-< (sums₀ o′) (FinP.toℕ<n j))
                                   outD′ = subst (λ ln → sums₀ o′ + toℕ j < sums₀ o ⊎ sums₀ o + ln ≤ sums₀ o′ + toℕ j)
                                                 (sym (len-numbers (sums (what o)) π₁)) outD
                               in trans (at-adds-out (sums₀ o) (numbers (sums (what o)) π₁) _ (stCar st₀) (sums₀ o′ + toℕ j) lt outD′)
                                        (proj₂ (proj₁ (proj₂ ok′) hc′) j lt))
                  , proj₂ (proj₂ ok′)
          in subst (λ xs′ →
               let W′ = what o′ ; K′ = length (keeps W′) ; b′ = baseAt v o′
               in (how o′ ≡ direct → length xs′ ≤ 1 × (∀ c′ → c′ < size (cells W′) → ∀ (j : Fin K′) → cell {NO} {f64} (stOut st′) (b′ + c′ * K′ + toℕ j) ≡ cell {NO} {f64} out₀ (b′ + c′ * K′ + toℕ j) +ℚ lookupV (of (output W′ (θOf o′)) xs′ c′) j))
                × (how o′ ≡ carried → (∀ c′ → c′ < size (cells W′) → ∀ (j : Fin K′) → cell {NO} {f64} (stOut st′) (b′ + c′ * K′ + toℕ j) ≡ cell {NO} {f64} out₀ (b′ + c′ * K′ + toℕ j))
                                    × (∀ (j : Fin (length (sums W′))) (lt : sums₀ o′ + toℕ j < N) → at-tup (stCar st′) (sums₀ o′ + toℕ j) lt ≡ lookupV (sumsOf W′ (θOf o′) xs′ 0) j))
                × (how o′ ≡ paired → (∀ (lt : counter₀ o′ < NC) → at-tup (stCnt st′) (counter₀ o′) lt ≡ length xs′)
                                   × (∀ c′ → c′ < size (cells W′) → ∀ (j : Fin K′) → cell {NO} {f64} (stOut st′) (b′ + c′ * K′ + toℕ j) ≡ cell {NO} {f64} out₀ (b′ + c′ * K′ + toℕ j) +ℚ lookupV (of (output W′ (θOf o′)) xs′ c′) j)
                                   × (∀ {s more} (ps : sums W′ ≡ s ∷ more) q (lt : q < length xs′) → cell {NP} {index} (stPC st′) (pairs₀ o′ + q) ≡ cellOf (cells W′) (proj₂ (nthL xs′ q lt)) × cell {NP} {f64} (stPW st′) (pairs₀ o′ + q) ≡ headSum′ o′ ps (nthL xs′ q lt))))
               eqV ok″
        body-ok : StateOK st′ (rs ++ [ r ])
        body-ok = record
          { outside = outside S
          ; slotsOK = λ {o′} m′ → goSlot o′ m′ (dec-slot-eq dj m′ m) }

    -- End all slots at the end of the event.
    endSlots-ok : ∀ {st rs} (os : List Slot) → (∀ {s} → s ∈ os → s ∈ live) → Distinct os
                → (∀ {o} → o ∈ os → SlotOK v out₀ st rs o)
                → (∀ {o} → o ∈ os → ∀ c → c < size (cells (what o)) → ∀ (j : Fin (length (keeps (what o)))) →
                     cell {NO} {f64} (stOut (⟪ AtPoint.endSlots z u v live os ⟫ st))
                                     (baseAt v o + c * length (keeps (what o)) + toℕ j)
                     ≡ cell {NO} {f64} out₀ (baseAt v o + c * length (keeps (what o)) + toℕ j)
                       +ℚ lookupV (of (output (what o) (θOf o)) (slotVec o rs) c) j)
                × (∀ k → (∀ {o} → o ∈ os → k < baseAt v o ⊎ baseAt v o + slotOutSize o ≤ k) →
                     cell {NO} {f64} (stOut (⟪ AtPoint.endSlots z u v live os ⟫ st)) k
                     ≡ cell {NO} {f64} (stOut st) k)
    endSlots-ok []       _      _           _  = (λ ()) , (λ _ _ → refl)
    endSlots-ok {st} {rs} (o ∷ os) inLive (djO , djOs) okOs =
        (λ { (here refl) c c< j →
               trans (ih2 (baseAt v o + c * length (keeps (what o)) + toℕ j)
                          (λ {o′} m′ → slot-out-≢ v<V sub (inLive (here refl)) (inLive (there m′))
                                                  (λ eq → djO o′ m′ (cong slotKey eq)) c c< j))
                     (es1 c c< j)
           ; (there m′) c c< j → ih1 m′ c c< j })
      , λ k outAll → trans (ih2 k (λ m′ → outAll (there m′))) (es3 k (outAll (here refl)))
      where
        st₁ = ⟪ AtPoint.endSlot z u v live o ⟫ st
        eCar : stCar st₁ ≡ stCar st
        eCar with how o
        ... | direct  = refl
        ... | carried = refl
        ... | paired  = refl
        eCnt : stCnt st₁ ≡ stCnt st
        eCnt with how o
        ... | direct  = refl
        ... | carried = refl
        ... | paired  = refl
        ePC : stPC st₁ ≡ stPC st
        ePC with how o
        ... | direct  = refl
        ... | carried = refl
        ... | paired  = refl
        ePW : stPW st₁ ≡ stPW st
        ePW with how o
        ... | direct  = refl
        ... | carried = refl
        ... | paired  = refl
        goOne : ∀ (o′ : Slot) → o′ ≡ o
              → (∀ c → c < size (cells (what o′)) → ∀ (j : Fin (length (keeps (what o′)))) →
                   cell {NO} {f64} (stOut (⟪ AtPoint.endSlot z u v live o′ ⟫ st))
                                   (baseAt v o′ + c * length (keeps (what o′)) + toℕ j)
                   ≡ cell {NO} {f64} out₀ (baseAt v o′ + c * length (keeps (what o′)) + toℕ j)
                     +ℚ lookupV (of (output (what o′) (θOf o′)) (slotVec o′ rs) c) j)
              × (∀ {o″} → o″ ∈ live → o″ ≢ o′ → ∀ c → c < size (cells (what o″)) → ∀ (j : Fin (length (keeps (what o″)))) →
                   cell {NO} {f64} (stOut (⟪ AtPoint.endSlot z u v live o′ ⟫ st))
                                   (baseAt v o″ + c * length (keeps (what o″)) + toℕ j)
                   ≡ cell {NO} {f64} (stOut st) (baseAt v o″ + c * length (keeps (what o″)) + toℕ j))
              × (∀ k → (k < baseAt v o′ ⊎ baseAt v o′ + slotOutSize o′ ≤ k) →
                   cell {NO} {f64} (stOut (⟪ AtPoint.endSlot z u v live o′ ⟫ st)) k ≡ cell {NO} {f64} (stOut st) k)
        goOne (record { how = direct })  refl = proj₂ (proj₁ (okOs (here refl)) refl) , (λ _ _ _ _ _ → refl) , (λ _ _ → refl)
        goOne (record { how = paired })  refl = proj₁ (proj₂ (proj₂ (proj₂ (okOs (here refl))) refl)) , (λ _ _ _ _ _ → refl) , (λ _ _ → refl)
        goOne (record { how = carried }) refl = main , (λ m′ ne c c< j → hOut _ (slot-out-≢ v<V sub m′ m ne c c< j)) , hOut
          where
            m = inLive (here refl) ; W = what o ; K = length (keeps W) ; b = baseAt v o
            sz1 = carried-size-1 a₀ (trans (sym (howEq (sub m))) refl)
            xs = slotVec o rs
            t : St ⇒ TupObj (nums (sums W))
            t = tuple (sums W) (λ j → nth N (sums₀ o + j) zeroF (π₁ ∘ π₁ ∘ id))
            Q′ : Obj
            Q′ = TupObj (nums (keeps W)) ×ₒ Array NO f64
            qArg : ⟦ Q′ ⟧ₒ
            qArg = ⟪ endₖ W (θ₀ o) t ⟫ st , stOut st
            st′ = ⟪ AtPoint.endSlot z u v live o ⟫ st
            hOut : ∀ k → (k < b ⊎ b + slotOutSize o ≤ k) → cell {NO} {f64} (stOut st′) k ≡ cell {NO} {f64} (stOut st) k
            hOut k out =
              at-addAt-out {Q′} NO 0 (idx b) (numbers {Q′} (keeps W) π₁) π₂ qArg k
                (subst (λ ln → k < b + 0 ⊎ b + 0 + ln ≤ k) (sym (len-numbers {Q′} (keeps W) π₁))
                  (subst₂ _⊎_ (cong (k <_) (sym (ℕP.+-identityʳ b)))
                              (cong (_≤ k) (trans (cong (b +_) (trans (cong (_* K) sz1) (ℕP.+-identityʳ K)))
                                                  (cong (_+ K) (sym (ℕP.+-identityʳ b)))))
                              out))
            tupEq = trans (tupVal-tuple (sums W) (λ j → nth N (sums₀ o + j) zeroF (π₁ ∘ π₁ ∘ id)) st)
                          (vec-ext-tab (sums W) (λ k → ⟪ nth N (sums₀ o + k) zeroF (π₁ ∘ π₁ ∘ id) ⟫ st) (λ j →
                             let lt = ℕP.<-≤-trans (ℕP.+-monoʳ-< (sums₀ o) (FinP.toℕ<n j)) (carryBound pPl (sub m) refl)
                             in trans (nth-is-at {St} (π₁ ∘ π₁ ∘ id) st (sums₀ o + toℕ j) zeroF lt)
                                      (proj₂ (proj₁ (proj₂ (okOs (here refl))) refl) j lt)))
            main : ∀ c → c < size (cells W) → ∀ (j : Fin K) →
                     cell {NO} {f64} (stOut st′) (b + c * K + toℕ j)
                     ≡ cell {NO} {f64} out₀ (b + c * K + toℕ j) +ℚ lookupV (of (output W (θOf o)) xs c) j
            main zero _ j =
              let m′ = subst Fin (sym (len-numbers {Q′} (keeps W) π₁)) j
                  ltNO = ℕP.<-≤-trans (proj₂ (slot-idx-in {v} {o} (subst (0 <_) (sym sz1) (s≤s z≤n)) j)) (inOuts (sub m) v<V)
                  idxK = cong (b + 0 +_) (toℕ-subst (sym (len-numbers {Q′} (keeps W) π₁)) j)
                  inAt = at-addAt-in {Q′} NO 0 (idx b) (numbers {Q′} (keeps W) π₁) π₂ qArg m′ (subst (_< NO) (sym idxK) ltNO)
                  valEq = trans (lookup-numbers {Q′} (keeps W) π₁ qArg j)
                                (cong (λ vv → lookupV vv j) (trans (sem-endₖ W (θ₀ o) t st) (cong (endOf W (θOf o)) tupEq)))
                  oldV = proj₁ (proj₁ (proj₂ (okOs (here refl))) refl) 0 (subst (0 <_) (sym sz1) (s≤s z≤n)) j
              in trans (subst (λ k → cell {NO} {f64} (stOut st′) k ≡ cell {NO} {f64} (stOut st) k +ℚ ⟪ lookupList (numbers {Q′} (keeps W) π₁) m′ ⟫ qArg) idxK inAt)
                       (cong₂ _+ℚ_ oldV valEq)
            main (suc c) lt j = ⊥-elim (aux (subst (suc c <_) sz1 lt))
              where
                aux : suc c < 1 → ⊥
                aux (s≤s ())
        esP = goOne o refl
        es1 = proj₁ esP ; es2 = proj₁ (proj₂ esP) ; es3 = proj₂ (proj₂ esP)
        ok₁ : ∀ {o′} → o′ ∈ os → SlotOK v out₀ st₁ rs o′
        ok₁ {o′} m′ =
          let ne = λ { refl → djO o′ m′ refl }
              ok′ = okOs (there m′)
              keepO = λ c c< j → es2 (inLive (there m′)) ne c c< j
          in  (λ hd → proj₁ (proj₁ ok′ hd) , λ c c< j → trans (keepO c c< j) (proj₂ (proj₁ ok′ hd) c c< j))
            , (λ hc → (λ c c< j → trans (keepO c c< j) (proj₁ (proj₁ (proj₂ ok′) hc) c c< j))
                    , λ j lt → trans (cong (λ tt → at-tup tt _ lt) eCar) (proj₂ (proj₁ (proj₂ ok′) hc) j lt))
            , (λ hp → (λ lt → trans (cong (λ tt → at-tup tt _ lt) eCnt) (proj₁ (proj₂ (proj₂ ok′) hp) lt))
                    , (λ c c< j → trans (keepO c c< j) (proj₁ (proj₂ (proj₂ (proj₂ ok′) hp)) c c< j))
                    , λ ps q lt → trans (cong (λ pc → cell {NP} {index} pc _) ePC) (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ ok′) hp)) ps q lt))
                                , trans (cong (λ pw → cell {NP} {f64}   pw _) ePW) (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ ok′) hp)) ps q lt)))
        ihP = endSlots-ok {st₁} {rs} os (λ m → inLive (there m)) djOs ok₁
        ih1 = proj₁ ihP ; ih2 = proj₂ ihP

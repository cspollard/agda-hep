{-# OPTIONS --without-K --safe #-}

-- Small equational lemmas for the primitives of `HEP.MLIR.Trial.Lower` in the
-- model of `HEP.MLIR.Trial.Model`, used by `HEP.MLIR.Trial.Correct`.
module HEP.MLIR.Trial.ModelProps where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc; toℕ; fromℕ<)
open import Data.List.Base using (List; []; _∷_; length; _++_; foldr; map)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _<_; _≤_; _≡ᵇ_; s≤s; z≤n)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ) renaming (_+_ to _+ℚ_; _*_ to _*ℚ_)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Vec.Base using (Vec; []; _∷_; replicate; zipWith) renaming (lookup to lookupV)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)

open import Syntax.Ty using (Obj; Scalar; f64; index; scalar; ‵_) renaming (_×_ to _×ₒ_)
open import HEP.MLIR.Model using (Env; Sc; V; tupVal)
open import HEP.MLIR.Trial.Sig using (Op; Array; _⇒_; id; _∘_; gen; ⟨_,_⟩; !; π₁; π₂)
open import Codegen.Correct Op V using (SetsCC)
open import Syntax.Free.Universal Op SetsCC V using (⟦_⟧ₒ)

open import HEP.DSL.Types using (ORow; Fields; asRow; bindRow; num; bool)
open import HEP.DSL.Output using (Written; nums; inputs; sums; keeps; each; end)
open import HEP.DSL.Point using (nominal)
open import HEP.MLIR.Sig using (F64; I1; IDX; TupObj)
open import HEP.MLIR.Trial.Model using (at; sem)
open import HEP.MLIR.Trial.Lower
  using (Tup; nth; put; constant; numbers; tuple; zeroF; addAt; times; provided
        ; idx; _+ᵢ_; eachₖ; endₖ; given; binding)
open import HEP.MLIR.Trial.Scopes using (exprs-correct; given-reading; binding-reading; +ᵢ-correct)
open import HEP.MLIR.Trial.Statement using (inputsFrom)
open import HEP.Semantics.Written using (toVec; fromVec; eachOf; endOf)
import HEP.Semantics.Expr as ExprSem

private variable
  I X S : Obj
  s     : Scalar
  n     : ℕ

lookupList : ∀ {A : Set} (ys : List A) → Fin (length ys) → A
lookupList (y ∷ ys) zero    = y
lookupList (y ∷ ys) (suc j) = lookupList ys j

tabulateF : ∀ (ks : List String) → (ℕ → ℚ) → Vec ℚ (length ks)
tabulateF []       g = []
tabulateF (_ ∷ ks) g = g 0 ∷ tabulateF ks (λ k → g (suc k))

------------------------------------------------------------------------
-- Array cells
------------------------------------------------------------------------

at-fin : ∀ {n s} (f : Fin n → Sc s) (j : Fin n) → at {n} {s} f (toℕ j) ≡ f j
at-fin {suc n} {s} f zero    = refl
at-fin {suc n} {s} f (suc j) = at-fin {n} {s} (λ k → f (suc k)) j

at-fromℕ< : ∀ {n s} (f : Fin n → Sc s) {i} (lt : i < n) → at {n} {s} f i ≡ f (fromℕ< lt)
at-fromℕ< {suc n} f {zero}  (s≤s _)  = refl
at-fromℕ< {suc n} f {suc i} (s≤s lt) = at-fromℕ< (λ j → f (suc j)) lt

at-set-≡ : ∀ {n s} (t : Fin n → Sc s) i (v : Sc s) → i < n
         → at {n} {s} (λ j → if toℕ j ≡ᵇ i then v else t j) i ≡ v
at-set-≡ {suc n} t zero    v (s≤s _)  = refl
at-set-≡ {suc n} t (suc i) v (s≤s lt) = at-set-≡ (λ j → t (suc j)) i v lt

at-set-≢ : ∀ {n s} (t : Fin n → Sc s) i k (v : Sc s) → k ≢ i
         → at {n} {s} (λ j → if toℕ j ≡ᵇ i then v else t j) k ≡ at {n} {s} t k
at-set-≢ {zero}  t i       k       v ne = refl
at-set-≢ {suc n} t zero    zero    v ne = ⊥-elim (ne refl)
at-set-≢ {suc n} t zero    (suc k) v ne = at-set-id v (λ j → t (suc j)) k
  where
    at-set-id : ∀ {m s} (w : Sc s) (u : Fin m → Sc s) j
              → at {m} {s} (λ r → if toℕ (suc r) ≡ᵇ 0 then w else u r) j ≡ at {m} {s} u j
    at-set-id {zero}  w u _       = refl
    at-set-id {suc m} w u zero    = refl
    at-set-id {suc m} w u (suc j) = at-set-id w (λ r → u (suc r)) j
at-set-≢ {suc n} t (suc i) zero    v ne = refl
at-set-≢ {suc n} t (suc i) (suc k) v ne = at-set-≢ (λ j → t (suc j)) i k v (λ p → ne (cong suc p))

at-add-≡ : ∀ {n} (t : Fin n → ℚ) i (v : ℚ) → i < n
         → at {n} {f64} (λ j → t j +ℚ (if toℕ j ≡ᵇ i then v else 0ℚ)) i ≡ at {n} {f64} t i +ℚ v
at-add-≡ {suc n} t zero    v (s≤s _)  = refl
at-add-≡ {suc n} t (suc i) v (s≤s lt) = at-add-≡ (λ j → t (suc j)) i v lt

at-add-≢ : ∀ {n} (t : Fin n → ℚ) i k (v : ℚ) → k ≢ i
         → at {n} {f64} (λ j → t j +ℚ (if toℕ j ≡ᵇ i then v else 0ℚ)) k ≡ at {n} {f64} t k
at-add-≢ {zero}  t i       k       v ne = refl
at-add-≢ {suc n} t zero    zero    v ne = ⊥-elim (ne refl)
at-add-≢ {suc n} t zero    (suc k) v ne = at-add-id v (λ j → t (suc j)) k
  where
    at-add-id : ∀ {m} (w : ℚ) (u : Fin m → ℚ) j
              → at {m} {f64} (λ r → u r +ℚ (if toℕ (suc r) ≡ᵇ 0 then w else 0ℚ)) j
                ≡ at {m} {f64} u j
    at-add-id {zero}  w u _       = refl
    at-add-id {suc m} w u zero    = ℚP.+-identityʳ (u zero)
    at-add-id {suc m} w u (suc j) = at-add-id w (λ r → u (suc r)) j
at-add-≢ {suc n} t (suc i) zero    v ne = ℚP.+-identityʳ (t zero)
at-add-≢ {suc n} t (suc i) (suc k) v ne = at-add-≢ (λ j → t (suc j)) i k v (λ p → ne (cong suc p))

------------------------------------------------------------------------
-- Tuples
------------------------------------------------------------------------

module _ (env : Env) (θ : ℕ → ℚ) where

  private
    ⟪_⟫ : ∀ {A B} → A ⇒ B → ⟦ A ⟧ₒ → ⟦ B ⟧ₒ
    ⟪ f ⟫ = sem env θ f

  sem-idx : ∀ {I} k (x : ⟦ I ⟧ₒ) → ⟪ idx {I} k ⟫ x ≡ k
  sem-idx k x = refl

  sem-zeroF : ∀ {I} (x : ⟦ I ⟧ₒ) → ⟪ zeroF {I} ⟫ x ≡ 0ℚ
  sem-zeroF x = refl

  sem-times : ∀ k (i : I ⇒ IDX) x → ⟪ times k i ⟫ x ≡ ⟪ i ⟫ x * k
  sem-times k i x = refl

  sem-provided-true : ∀ (c : I ⇒ I1) (a : I ⇒ X) (b : (X ×ₒ S) ⇒ S) (t : I ⇒ S) x
                    → ⟪ c ⟫ x ≡ true → ⟪ provided c a b t ⟫ x ≡ ⟪ b ⟫ (⟪ a ⟫ x , ⟪ t ⟫ x)
  sem-provided-true c a b t x p rewrite p = refl

  sem-provided-false : ∀ (c : I ⇒ I1) (a : I ⇒ X) (b : (X ×ₒ S) ⇒ S) (t : I ⇒ S) x
                     → ⟪ c ⟫ x ≡ false → ⟪ provided c a b t ⟫ x ≡ ⟪ t ⟫ x
  sem-provided-false c a b t x p rewrite p = refl

  nth-ext : ∀ n (i : ℕ) (d : I ⇒ ‵ scalar s) (t₁ t₂ : I ⇒ Tup s n) x
          → ⟪ t₁ ⟫ x ≡ ⟪ t₂ ⟫ x → ⟪ nth n i d t₁ ⟫ x ≡ ⟪ nth n i d t₂ ⟫ x
  nth-ext zero    i       d t₁ t₂ x p = refl
  nth-ext (suc n) zero    d t₁ t₂ x p = cong proj₁ p
  nth-ext (suc n) (suc i) d t₁ t₂ x p = nth-ext n i d (π₂ ∘ t₁) (π₂ ∘ t₂) x (cong proj₂ p)

  -- Reading and updating `Tup s n`.
  nth-put-≡ : ∀ n (i : ℕ) (d : I ⇒ ‵ scalar s) (v : I ⇒ ‵ scalar s) (t : I ⇒ Tup s n) x
            → i < n → ⟪ nth n i d (put n i v t) ⟫ x ≡ ⟪ v ⟫ x
  nth-put-≡ (suc n) zero    d v t x (s≤s _)  = refl
  nth-put-≡ (suc n) (suc i) d v t x (s≤s lt) =
    trans (nth-ext n i d (π₂ ∘ put (suc n) (suc i) v t) (put n i v (π₂ ∘ t)) x refl)
          (nth-put-≡ n i d v (π₂ ∘ t) x lt)

  nth-put-≢ : ∀ n (i j : ℕ) (d : I ⇒ ‵ scalar s) (v : I ⇒ ‵ scalar s) (t : I ⇒ Tup s n) x
            → j ≢ i → ⟪ nth n j d (put n i v t) ⟫ x ≡ ⟪ nth n j d t ⟫ x
  nth-put-≢ zero    i       j       d v t x ne = refl
  nth-put-≢ (suc n) zero    zero    d v t x ne = ⊥-elim (ne refl)
  nth-put-≢ (suc n) zero    (suc j) d v t x ne =
    nth-ext n j d (π₂ ∘ put (suc n) 0 v t) (π₂ ∘ t) x refl
  nth-put-≢ (suc n) (suc i) zero    d v t x ne = refl
  nth-put-≢ (suc n) (suc i) (suc j) d v t x ne =
    trans (nth-ext n j d (π₂ ∘ put (suc n) (suc i) v t) (put n i v (π₂ ∘ t)) x refl)
          (nth-put-≢ n i j d v (π₂ ∘ t) x (λ p → ne (cong suc p)))

  nth-constant : ∀ n (i : ℕ) (d : I ⇒ ‵ scalar s) (v : I ⇒ ‵ scalar s) x
               → i < n → ⟪ nth n i d (constant n v) ⟫ x ≡ ⟪ v ⟫ x
  nth-constant (suc n) zero    d v x (s≤s _)  = refl
  nth-constant (suc n) (suc i) d v x (s≤s lt) =
    trans (nth-ext n i d (π₂ ∘ constant (suc n) v) (constant n v) x refl)
          (nth-constant n i d v x lt)

  -- Adding a list of values into contiguous cells of an array.
  at-addAt-out : ∀ n k (i : I ⇒ IDX) (xs : List (I ⇒ F64)) (t : I ⇒ Array n f64) x j
               → (j < ⟪ i ⟫ x + k) ⊎ (⟪ i ⟫ x + k + length xs ≤ j)
               → at {n} {f64} (⟪ addAt n k i xs t ⟫ x) j ≡ at {n} {f64} (⟪ t ⟫ x) j
  at-addAt-out n k i []       t x j _ = refl
  at-addAt-out n k i (v ∷ xs) t x j d =
    trans (at-addAt-out n (suc k) i xs _ x j (step d))
          (at-add-≢ (⟪ t ⟫ x) (⟪ i +ᵢ k ⟫ x) j (⟪ v ⟫ x) (neq d))
    where
      step : (j < ⟪ i ⟫ x + k) ⊎ (⟪ i ⟫ x + k + suc (length xs) ≤ j)
           → (j < ⟪ i ⟫ x + suc k) ⊎ (⟪ i ⟫ x + suc k + length xs ≤ j)
      step (inj₁ lt) = inj₁ (ℕP.<-≤-trans lt (ℕP.+-monoʳ-≤ (⟪ i ⟫ x) (ℕP.n≤1+n k)))
      step (inj₂ le) = inj₂ (subst (_≤ j) eq le)
        where eq = trans (ℕP.+-assoc (⟪ i ⟫ x) k (suc (length xs)))
                         (trans (cong (⟪ i ⟫ x +_) (ℕP.+-suc k (length xs)))
                                (sym (ℕP.+-assoc (⟪ i ⟫ x) (suc k) (length xs))))
      neq : (j < ⟪ i ⟫ x + k) ⊎ (⟪ i ⟫ x + k + suc (length xs) ≤ j) → j ≢ ⟪ i +ᵢ k ⟫ x
      neq (inj₁ lt) p = ℕP.<-irrefl (trans p (+ᵢ-correct env θ i k x)) lt
      neq (inj₂ le) p =
        ℕP.<-irrefl (sym (trans p (+ᵢ-correct env θ i k x)))
          (ℕP.≤-trans (subst (_≤ ⟪ i ⟫ x + k + suc (length xs))
                             (ℕP.+-comm (⟪ i ⟫ x + k) 1)
                             (ℕP.+-monoʳ-≤ (⟪ i ⟫ x + k) (s≤s z≤n))) le)

  at-addAt-in : ∀ {I} n k (i : I ⇒ IDX) (xs : List (I ⇒ F64)) (t : I ⇒ Array n f64) x (m : Fin (length xs))
              → ⟪ i ⟫ x + k + toℕ m < n
              → at {n} {f64} (⟪ addAt n k i xs t ⟫ x) (⟪ i ⟫ x + k + toℕ m)
                ≡ at {n} {f64} (⟪ t ⟫ x) (⟪ i ⟫ x + k + toℕ m) +ℚ ⟪ lookupList xs m ⟫ x
  at-addAt-in {I} n k i (v ∷ xs) t x zero lt =
    let t′ : I ⇒ Array n f64
        t′ = gen (Op.add n) ∘ ⟨ t , ⟨ i +ᵢ k , v ⟩ ⟩
        eq : ⟪ i ⟫ x + k + 0 ≡ ⟪ i ⟫ x + k
        eq = ℕP.+-identityʳ _
        lt′ = subst (_< n) eq lt
    in trans (cong (λ j → at {n} {f64} (⟪ addAt n (suc k) i xs t′ ⟫ x) j) eq)
         (trans (at-addAt-out n (suc k) i xs t′ x (⟪ i ⟫ x + k)
                  (inj₁ (subst (⟪ i ⟫ x + k <_) (sym (ℕP.+-suc (⟪ i ⟫ x) k)) (ℕP.n<1+n _))))
           (trans (subst (λ z → at {n} {f64} (λ j → ⟪ t ⟫ x j +ℚ (if toℕ j ≡ᵇ z then ⟪ v ⟫ x else 0ℚ))
                                  (⟪ i ⟫ x + k) ≡ at {n} {f64} (⟪ t ⟫ x) (⟪ i ⟫ x + k) +ℚ ⟪ v ⟫ x)
                         (sym (+ᵢ-correct env θ i k x))
                         (at-add-≡ (⟪ t ⟫ x) (⟪ i ⟫ x + k) (⟪ v ⟫ x) lt′))
                  (cong (λ j → at {n} {f64} (⟪ t ⟫ x) j +ℚ ⟪ v ⟫ x) (sym eq))))
  at-addAt-in {I} n k i (v ∷ xs) t x (suc m) lt =
    let t′ : I ⇒ Array n f64
        t′ = gen (Op.add n) ∘ ⟨ t , ⟨ i +ᵢ k , v ⟩ ⟩
        eq : ⟪ i ⟫ x + k + suc (toℕ m) ≡ ⟪ i ⟫ x + suc k + toℕ m
        eq = trans (ℕP.+-assoc (⟪ i ⟫ x) k (suc (toℕ m)))
                   (trans (cong (⟪ i ⟫ x +_) (ℕP.+-suc k (toℕ m)))
                          (sym (ℕP.+-assoc (⟪ i ⟫ x) (suc k) (toℕ m))))
        neq : ⟪ i ⟫ x + k + suc (toℕ m) ≢ ⟪ i +ᵢ k ⟫ x
        neq p = ℕP.<-irrefl (sym (trans p (+ᵢ-correct env θ i k x)))
                  (subst (_≤ ⟪ i ⟫ x + k + suc (toℕ m))
                         (ℕP.+-comm (⟪ i ⟫ x + k) 1)
                         (ℕP.+-monoʳ-≤ (⟪ i ⟫ x + k) (s≤s z≤n)))
    in trans (cong (λ j → at {n} {f64} (⟪ addAt n (suc k) i xs t′ ⟫ x) j) eq)
         (trans (at-addAt-in n (suc k) i xs t′ x m (subst (_< n) eq lt))
           (trans (cong (_+ℚ ⟪ lookupList xs m ⟫ x) (cong (at {n} {f64} (⟪ t′ ⟫ x)) (sym eq)))
                  (cong (_+ℚ ⟪ lookupList xs m ⟫ x) (at-add-≢ (⟪ t ⟫ x) (⟪ i +ᵢ k ⟫ x) _ (⟪ v ⟫ x) neq))))

  len-numbers : ∀ {I} (ns : List String) (t : I ⇒ TupObj (nums ns)) → length (numbers ns t) ≡ length ns
  len-numbers []       t = refl
  len-numbers (_ ∷ ns) t = cong suc (len-numbers ns (π₂ ∘ t))

  private
    lookup-subst-0 : ∀ {A : Set} (y : A) (ys : List A) {m} (p : m ≡ length ys)
                   → lookupList (y ∷ ys) (subst Fin (cong suc p) zero) ≡ y
    lookup-subst-0 y ys refl = refl
    lookup-subst-s : ∀ {A : Set} (y : A) (ys : List A) {m} (p : m ≡ length ys) (j : Fin m)
                   → lookupList (y ∷ ys) (subst Fin (cong suc p) (suc j))
                     ≡ lookupList ys (subst Fin p j)
    lookup-subst-s y ys refl j = refl
    cong-sym : ∀ {a b : ℕ} (p : a ≡ b) → sym (cong {B = ℕ} suc p) ≡ cong {B = ℕ} suc (sym p)
    cong-sym refl = refl

  lookup-numbers : ∀ {I} (ns : List String) (t : I ⇒ TupObj (nums ns)) x (j : Fin (length ns))
                 → ⟪ lookupList (numbers ns t) (subst Fin (sym (len-numbers ns t)) j) ⟫ x
                   ≡ lookupV (toVec ns (tupVal (nums ns) (⟪ t ⟫ x))) j
  lookup-numbers {I} (nm ∷ ns) t x zero =
    cong (λ f → ⟪ f ⟫ x)
      (trans (cong (λ p → lookupList (numbers (nm ∷ ns) t) (subst Fin p zero))
                   (cong-sym (len-numbers ns (π₂ ∘ t))))
             (lookup-subst-0 (π₁ ∘ t) (numbers ns (π₂ ∘ t)) (sym (len-numbers ns (π₂ ∘ t)))))
  lookup-numbers {I} (nm ∷ ns) t x (suc j) =
    trans (cong (λ f → ⟪ f ⟫ x)
            (trans (cong (λ p → lookupList (numbers (nm ∷ ns) t) (subst Fin p (suc j)))
                         (cong-sym (len-numbers ns (π₂ ∘ t))))
                   (lookup-subst-s (π₁ ∘ t) (numbers ns (π₂ ∘ t)) (sym (len-numbers ns (π₂ ∘ t))) j)))
          (lookup-numbers ns (π₂ ∘ t) x j)

  tupVal-tuple : ∀ {I} (ns : List String) (f : ℕ → I ⇒ F64) x
               → toVec ns (tupVal (nums ns) (⟪ tuple ns f ⟫ x)) ≡ tabulateF ns (λ k → ⟪ f k ⟫ x)
  tupVal-tuple []       f x = refl
  tupVal-tuple (_ ∷ ns) f x = cong (⟪ f 0 ⟫ x ∷_) (tupVal-tuple ns (λ k → f (suc k)) x)

  sem-eachₖ : ∀ {I ys} (W : Written ys) θ₀ (w : I ⇒ F64) (y : I ⇒ TupObj ys) x
            → toVec (sums W) (tupVal (nums (sums W)) (⟪ eachₖ W θ₀ w y ⟫ x))
              ≡ eachOf W (inputsFrom θ (inputs W) θ₀) (⟪ w ⟫ x , tupVal ys (⟪ y ⟫ x))
  sem-eachₖ {ys = ys} W θ₀ w y x =
    cong (toVec (sums W))
      (exprs-correct env θ nominal
        (binding-reading env θ (given-reading env θ (inputs W) θ₀ x) (("w" , num) ∷ ys) ⟨ w , y ⟩)
        (each W))

  sem-endₖ : ∀ {ys} (W : Written ys) θ₀ (t : I ⇒ TupObj (nums (sums W))) x
           → toVec (keeps W) (tupVal (nums (keeps W)) (⟪ endₖ W θ₀ t ⟫ x))
             ≡ endOf W (inputsFrom θ (inputs W) θ₀) (toVec (sums W) (tupVal (nums (sums W)) (⟪ t ⟫ x)))
  sem-endₖ W θ₀ t x =
    cong (toVec (keeps W))
      (trans (exprs-correct env θ nominal
                (binding-reading env θ (given-reading env θ (inputs W) θ₀ (⟪ t ⟫ x)) (nums (sums W)) id)
                (end W))
             (cong (λ r → ExprSem.evalExprs nominal (bindRow r (asRow (inputsFrom θ (inputs W) θ₀))) (end W))
                   (sym (from-to (sums W) (tupVal (nums (sums W)) (⟪ t ⟫ x))))))
    where
      from-to : ∀ ns (r : ORow (nums ns)) → fromVec ns (toVec ns r) ≡ r
      from-to []       ORow.[]       = refl
      from-to (_ ∷ ns) (a ORow.∷ r)  = cong (a ORow.∷_) (from-to ns r)

------------------------------------------------------------------------
-- Algebra for `paired`
------------------------------------------------------------------------

-- `s² + v·(v + (s + s)) = (s + v)²`
paired-step-ℚ : ∀ (s v : ℚ) → s *ℚ s +ℚ v *ℚ (v +ℚ (s +ℚ s)) ≡ (s +ℚ v) *ℚ (s +ℚ v)
paired-step-ℚ s v =
  begin
    s *ℚ s +ℚ v *ℚ (v +ℚ (s +ℚ s))
  ≡⟨ cong (s *ℚ s +ℚ_) (ℚP.*-distribˡ-+ v v (s +ℚ s)) ⟩
    s *ℚ s +ℚ (v *ℚ v +ℚ v *ℚ (s +ℚ s))
  ≡⟨ cong (λ z → s *ℚ s +ℚ (v *ℚ v +ℚ z)) (ℚP.*-distribˡ-+ v s s) ⟩
    s *ℚ s +ℚ (v *ℚ v +ℚ (v *ℚ s +ℚ v *ℚ s))
  ≡⟨ cong (λ z → s *ℚ s +ℚ (v *ℚ v +ℚ (z +ℚ v *ℚ s))) (ℚP.*-comm v s) ⟩
    s *ℚ s +ℚ (v *ℚ v +ℚ (s *ℚ v +ℚ v *ℚ s))
  ≡⟨ cong (s *ℚ s +ℚ_) (ℚP.+-comm (v *ℚ v) (s *ℚ v +ℚ v *ℚ s)) ⟩
    s *ℚ s +ℚ ((s *ℚ v +ℚ v *ℚ s) +ℚ v *ℚ v)
  ≡⟨ cong (s *ℚ s +ℚ_) (ℚP.+-assoc (s *ℚ v) (v *ℚ s) (v *ℚ v)) ⟩
    s *ℚ s +ℚ (s *ℚ v +ℚ (v *ℚ s +ℚ v *ℚ v))
  ≡⟨ sym (ℚP.+-assoc (s *ℚ s) (s *ℚ v) (v *ℚ s +ℚ v *ℚ v)) ⟩
    (s *ℚ s +ℚ s *ℚ v) +ℚ (v *ℚ s +ℚ v *ℚ v)
  ≡⟨ cong₂ _+ℚ_ (sym (ℚP.*-distribˡ-+ s s v)) (sym (ℚP.*-distribˡ-+ v s v)) ⟩
    s *ℚ (s +ℚ v) +ℚ v *ℚ (s +ℚ v)
  ≡⟨ sym (ℚP.*-distribʳ-+ (s +ℚ v) s v) ⟩
    (s +ℚ v) *ℚ (s +ℚ v)
  ∎
  where open ≡-Reasoning

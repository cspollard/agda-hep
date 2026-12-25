{-# OPTIONS --without-K --safe #-}

-- Events with at most `m` objects in a collection (on trial: `docs/roadmap.md`).
--
-- `cut m` keeps the first `m` objects of each collection of an event, in the
-- order of the input. It is part of what is meant, not of how it is computed: an
-- analysis with the bound `m` means `meaning u a` on `cut m e`.
--
-- On such an event the number of values that an analysis keeps for an output is
-- bounded by the syntax (`HEP.Backend.Accumulation.atMost`): 1 at a leaf, the
-- sum for `∥`, and the product with `m` for a loop (`kept-atMost`). These are
-- the unit, the sums and the multiplication of the grading of bags by their
-- size (`HEP.Semantics.Graded`). A stronger check says when there is at most one
-- (`kept-once`, from `HEP.Semantics.PerEvent`).
module HEP.Semantics.Bounded where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; concatMap; foldl; length; map; take; filterᵇ; applyUpTo)
import Data.List.Properties as LP
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; _≤ᵇ_; _-_) renaming (_*_ to _*ℚ_)
open import Data.Unit.Base using (⊤)
open import Data.String.Base using (String)
import Data.String.Properties as StrP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Relation.Nullary.Decidable using (dec-true)
open import Relation.Nullary.Decidable.Core using (yes; no)

open import HEP.DSL.Types
open import HEP.DSL.Analysis using (Analysis; empty; _∥_; module FreeAnalyses)
open import HEP.DSL.Arrow using (_⇒_; []; _∷ᵉ_; _∷ᶜ_; collAt; readArr)
open import HEP.DSL.Dependence using (sameHist)
open import HEP.DSL.Expr using (Expr; litN)
open import HEP.DSL.Generators
open import HEP.DSL.Output using (foldᵒ; Cells; inOne; inBins; _×ᶜ_)
open import HEP.DSL.Point using (Point; nominal)
open import HEP.DSL.Sites using (_≟ᵏ_)
import HEP.Backend.Accumulation as Accumulation
open import HEP.Backend.Eval using (mkCtx)
open import HEP.Semantics using (⟦_⟧)
open import HEP.Semantics.Constructs using (gen-path)
open import HEP.Semantics.Dependence using (fillsAt)
open import HEP.Semantics.Expr using (evalExpr; evalExprs)
open import HEP.Semantics.Generators using (gen)
open import HEP.Semantics.Meaning
open import HEP.Semantics.Meaning.Eval using (embeds)
open import HEP.Semantics.Output using (at; fills; binOf)
open import HEP.Semantics.PerEvent using (fillsOnceAt-once)
open import HEP.Semantics.Specification using (meaningEvent; keptAt; filledAt; tickedAt)
open import HEP.Semantics.Weighted using (_·_)
open import HEP.Semantics.Written using (size; cellOf)

open FreeAnalyses using (leaf; act)

private variable
  Γ Δ : Schema
  A B : Set

------------------------------------------------------------------------
-- The first `m` objects
------------------------------------------------------------------------

cutRow : ℕ → Row Γ → Row Γ
cutRow {[]}                    m []       = []
cutRow {column _ (val _) ∷ _}  m (x ∷ r)  = x ∷ cutRow m r
cutRow {column _ (objs _) ∷ _} m (os ∷ r) = take m os ∷ cutRow m r

cut : ℕ → Event Γ → Event Γ
cut m e = mkEvent (weight e) (cutRow m (row e))

-- Every collection of the row has at most `m` objects.
Fits : ℕ → Row Γ → Set
Fits {Γ} m r = ∀ {fs} (c : Ref Γ (objs fs)) → length (lookupRow r c) ≤ m

cut-fits : ∀ m (r : Row Γ) → Fits m (cutRow m r)
cut-fits {column _ (val _) ∷ _}  m (_ ∷ r)  (there c) = cut-fits m r c
cut-fits {column _ (objs _) ∷ _} m (os ∷ _) here      =
  subst (_≤ m) (sym (LP.length-take m os)) (ℕP.m⊓n≤m m (length os))
cut-fits {column _ (objs _) ∷ _} m (_ ∷ r)  (there c) = cut-fits m r c

-- An event with no more than `m` objects is not changed.
cut-id : ∀ m (r : Row Γ) → Fits m r → cutRow m r ≡ r
cut-id {[]}                    m []       _ = refl
cut-id {column _ (val _) ∷ _}  m (x ∷ r)  f = cong (x ∷_) (cut-id m r (λ c → f (there c)))
cut-id {column _ (objs _) ∷ _} m (os ∷ r) f
  rewrite LP.take-all m os (f here) = cong (os ∷_) (cut-id m r (λ c → f (there c)))

------------------------------------------------------------------------
-- Steps keep the bound
------------------------------------------------------------------------

private
  arrow-coll : ∀ (value : ∀ {τ} → Expr Γ τ → ⟦ τ ⟧ᵀ) (r : Row Γ) (f : Γ ⇒ Δ)
             → ∀ {fs} (c : Ref Δ (objs fs))
             → lookupRow (readArr value r f) c ≡ lookupRow r (collAt f c)
  arrow-coll v r (y ∷ᶜ f) here      = refl
  arrow-coll v r (_ ∷ᵉ f) (there c) = arrow-coll v r f c
  arrow-coll v r (_ ∷ᶜ f) (there c) = arrow-coll v r f c

  bind-fits : ∀ {vs} m (o : ORow vs) (r : Row Γ) → Fits m r → Fits m (bindRow o r)
  bind-fits m []      r f c         = f c
  bind-fits m (_ ∷ o) r f (there c) = bind-fits m o r f c

gen-fits : ∀ m u (g : Gen Γ Δ) r → Fits m r → All (λ y → Fits m (proj₂ y)) (gen u g r)
gen-fits m u (withinᵍ _)  r f = f ∷ []
gen-fits m u (keepᵍ c)    r f with evalExpr u r c
... | true  = f ∷ []
... | false = []
gen-fits m u (weighᵍ _ _) r f = f ∷ []
gen-fits m u (arrᵍ h)     r f =
  (λ c → subst (λ l → length l ≤ m) (sym (arrow-coll (evalExpr u r) r h c)) (f (collAt h c))) ∷ []
gen-fits m u (eachᵍ {fs} c es) r f =
  AllP.map⁺ (All.universal (λ _ {_} c′ → ⊥-elim (noColls fs c′)) (lookupRow r c))
gen-fits m u (bindᵍ es)   r f = bind-fits m (evalExprs u r es) r f ∷ []

------------------------------------------------------------------------
-- The bound of an analysis
------------------------------------------------------------------------

module _ (m : ℕ) where
  open Accumulation m

  gen-bound : ∀ u (g : Gen Γ Δ) r → Fits m r → length (gen u g r) ≤ boundᵍ g
  gen-bound u (withinᵍ _)  r f = s≤s z≤n
  gen-bound u (keepᵍ c)    r f with evalExpr u r c
  ... | true  = s≤s z≤n
  ... | false = z≤n
  gen-bound u (weighᵍ _ _) r f = s≤s z≤n
  gen-bound u (arrᵍ _)     r f = s≤s z≤n
  gen-bound u (eachᵍ c es) r f = subst (_≤ m) (sym (LP.length-map _ (lookupRow r c))) (f c)
  gen-bound u (bindᵍ _)    r f = s≤s z≤n

  private
    -- A bag of at most `n`, each giving at most `k`, gives at most `n · k`.
    many : ∀ (f : A → List B) k xs → All (λ x → length (f x) ≤ k) xs
         → length (concatMap f xs) ≤ length xs * k
    many f k []       []       = z≤n
    many f k (x ∷ xs) (p ∷ ps) =
      subst (_≤ k + length xs * k) (sym (LP.length-++ (f x))) (ℕP.+-mono-≤ p (many f k xs ps))

    nested : ∀ (f : B → List Record) (pick : Record → List A) xs
           → concatMap pick (concatMap f xs) ≡ concatMap (λ x → concatMap pick (f x)) xs
    nested f pick []       = refl
    nested f pick (x ∷ xs) =
      trans (LP.concatMap-++ pick (f x) (concatMap f xs))
            (cong (concatMap pick (f x) ++_) (nested f pick xs))

  -- `pick` finds what a record keeps for the output of kind `k` at `h`.
  module _ {A : Set} (h : String) (k : Kindᵒ) (pick : Record → List A)
    (one : ∀ {Γ} u (l : Leaf Γ) p w r
         → length (concatMap pick (records u l (p , w) r)) ≤ atMost h (at p) (countedˡ k l))
    where

    picked-atMost : ∀ u (a : Analysis Γ) p w r → Fits m r
                  → length (concatMap pick (meaning u a (p , w) r)) ≤ atMost h (at p) (counted k a)
    picked-atMost u empty p w r f rewrite meaning-none u (p , w) r = z≤n
    picked-atMost u (a ∥ b) p w r f
      rewrite meaning-∥ u a b (p , w) r
            | LP.concatMap-++ pick (meaning u a (p , w) r) (meaning u b (p , w) r)
            | LP.length-++ (concatMap pick (meaning u a (p , w) r)) {concatMap pick (meaning u b (p , w) r)} =
      ℕP.+-mono-≤ (picked-atMost u a p w r f) (picked-atMost u b p w r f)
    picked-atMost u (leaf l) p w r f rewrite meaning-leaf u l (p , w) r = one u l p w r
    picked-atMost u (act g a) p w r f =
      subst (_≤ boundᵍ g * n)
        (cong length (sym (trans (cong (concatMap pick) (meaning-act u g a (p , w) r))
                                 (nested below pick (gen u g r)))))
        (ℕP.≤-trans
          (many (λ y → concatMap pick (below y)) n (gen u g r)
            (All.zipWith under (gen-path u g r , gen-fits m u g r f)))
          (ℕP.*-monoˡ-≤ n (gen-bound u g r f)))
      where
        n = atMost h (belowᵍ (at p) g) (counted k a)

        below : _ → List Record
        below (v , x) = meaning u a ((p , w) · v) x

        under : ∀ {y} → proj₁ (proj₁ y) ≡ pathᵍ g × Fits m (proj₂ y)
              → length (concatMap pick (below y)) ≤ n
        under {(q , v) , x} (path , f′) =
          subst (λ s → length (concatMap pick (below ((q , v) , x))) ≤ atMost h s (counted k a))
            (trans (LP.foldl-++ joinPath "" p q) (cong (foldl joinPath (at p)) path))
            (picked-atMost u a (p ++ q) _ x f′)

  private
    pickᵇ : ∀ {A : Set} (b : Bool) (x : A) → List A
    pickᵇ b x = if b then x ∷ [] else []

    kept-one : ∀ h ys {Γ} u (l : Leaf Γ) p w r
             → length (concatMap (keptAt h ys) (records u l (p , w) r))
               ≤ atMost h (at p) (countedˡ foldᵏ l)
    kept-one h ys u (histᵍ n _ _) p w r = z≤n
    kept-one h ys u (tallyᵍ n _)  p w r = z≤n
    kept-one h ys u (observeᵍ n (foldᵒ {zs} _) _) p w r with zs ≟ᶠˢ ys
    ... | no _     = z≤n
    ... | yes refl with sameHist (joinPath (at p) n) h
    ...   | true  = s≤s z≤n
    ...   | false = z≤n

    filled-one : ∀ h {Γ} u (l : Leaf Γ) p w r
               → length (concatMap (filledAt h) (records u l (p , w) r))
                 ≤ atMost h (at p) (countedˡ binsᵏ l)
    filled-one h u (histᵍ n _ _) p w r with sameHist (joinPath (at p) n) h
    ... | true  = s≤s z≤n
    ... | false = z≤n
    filled-one h u (tallyᵍ n _)   p w r = z≤n
    filled-one h u (foldᵍ n _ _)  p w r = z≤n

    -- Rows are told apart by path and name, here only by both joined.
    ticked-one : ∀ q x {Γ} u (l : Leaf Γ) p w r
               → length (concatMap (tickedAt (q , x)) (records u l (p , w) r))
                 ≤ atMost (joinPath q x) (at p) (countedˡ rowᵏ l)
    ticked-one q x u (histᵍ n _ _) p w r = z≤n
    ticked-one q x u (foldᵍ n _ _) p w r = z≤n
    ticked-one q x u (tallyᵍ n _)  p w r with (at p , n) ≟ᵏ (q , x)
    ... | no _     = z≤n
    ... | yes refl = found (λ y → sameHist y h) h (dec-true (h StrP.≟ h) refl)
      where
        h = joinPath (at p) n

        found : ∀ (f : String → Bool) y → f y ≡ true → 1 ≤ length (filterᵇ f (y ∷ []))
        found f y t rewrite t = s≤s z≤n

  -- An event has at most `atMost` values for a written output, and fills of a
  -- histogram, at any point.
  kept-atMost : ∀ h ys u (a : Analysis Γ) e
              → length (concatMap (keptAt h ys) (meaningEvent u a (cut m e)))
                ≤ atMost h "" (counted foldᵏ a)
  kept-atMost h ys u a e =
    picked-atMost h foldᵏ (keptAt h ys) (kept-one h ys) u a [] (weight e) _ (cut-fits m (row e))

  filled-atMost : ∀ h u (a : Analysis Γ) e
                → length (concatMap (filledAt h) (meaningEvent u a (cut m e)))
                  ≤ atMost h "" (counted binsᵏ a)
  filled-atMost h u a e =
    picked-atMost h binsᵏ (filledAt h) (filled-one h) u a [] (weight e) _ (cut-fits m (row e))

  ticked-atMost : ∀ q x u (a : Analysis Γ) e
                → length (concatMap (tickedAt (q , x)) (meaningEvent u a (cut m e)))
                  ≤ atMost (joinPath q x) "" (counted rowᵏ a)
  ticked-atMost q x u a e =
    picked-atMost (joinPath q x) rowᵏ (tickedAt (q , x)) (ticked-one q x) u a [] (weight e) _
                  (cut-fits m (row e))

------------------------------------------------------------------------
-- At most one value
------------------------------------------------------------------------

  private
    pairs : ∀ (f : B → List A) {C : Set} (g : B → List C) xs
          → (∀ x → length (f x) ≤ length (g x))
          → length (concatMap f xs) ≤ length (concatMap g xs)
    pairs f g []       _ = z≤n
    pairs f g (x ∷ xs) q =
      subst₂ _≤_ (sym (LP.length-++ (f x))) (sym (LP.length-++ (g x)))
        (ℕP.+-mono-≤ (q x) (pairs f g xs q))

    -- The fills of the histogram, as the evaluator counts them.
    as-fills : ∀ h u rs → length (concatMap (filledAt h) rs)
                          ≡ length (fillsAt h (concatMap (fills u) rs))
    as-fills h u []                     = refl
    as-fills h u (filled p n x v w ∷ rs) with sameHist (joinPath (at p) n) h
    ... | true  = cong suc (as-fills h u rs)
    ... | false = as-fills h u rs
    as-fills h u (ticked _ _ _ _ ∷ rs)  = as-fills h u rs
    as-fills h u (noted _ _ _ _ _ ∷ rs) = as-fills h u rs

  -- `pick` finds what a record keeps for the output of kind `k` at `h`. No more is
  -- kept than `counted` has fills: the rows are the same, and a leaf that keeps a
  -- value fills once. So if the check passes, an event keeps at most one value,
  -- whatever its collections.
  module _ {A : Set} (h : String) (k : Kindᵒ) (pick : Record → List A)
    (one : ∀ {Γ} u (l : Leaf Γ) p w r
         → length (concatMap pick (records u l (p , w) r)) ≤ atMost h (at p) (countedˡ k l))
    where
    private
      -- A counted leaf has the fills that `atMost` counts.
      counted-leaf : ∀ u (l : Leaf Γ) p w r
                   → atMost h (at p) (countedˡ k l)
                     ≤ length (concatMap (filledAt h) (meaning u (countedˡ k l) (p , w) r))
      counted-leaf u (observeᵍ n o _) p w r with sameKind (kindᵒ o) k
      ... | false = z≤n
      ... | true rewrite meaning-leaf u (histᵍ n (axis 1 0 1) (litN 0)) (p , w) r
          with sameHist (joinPath (at p) n) h
      ...   | true  = s≤s z≤n
      ...   | false = z≤n

      both : ∀ {X : Set} (f : Record → List X) u (c d : Analysis Γ) p w r
           → length (concatMap f (meaning u c (p , w) r)) + length (concatMap f (meaning u d (p , w) r))
             ≡ length (concatMap f (meaning u (c ∥ d) (p , w) r))
      both f u c d p w r =
        trans (sym (LP.length-++ (concatMap f (meaning u c (p , w) r))))
          (cong length (trans (sym (LP.concatMap-++ f (meaning u c (p , w) r) _))
                              (cong (concatMap f) (sym (meaning-∥ u c d (p , w) r)))))

      after : ∀ {X : Set} (f : Record → List X) u (g : Gen Γ Δ) c p w r
            → length (concatMap (λ (v , x) → concatMap f (meaning u c ((p , w) · v) x)) (gen u g r))
              ≡ length (concatMap f (meaning u (act g c) (p , w) r))
      after f u g c p w r = cong length
        (sym (trans (cong (concatMap f) (meaning-act u g c (p , w) r)) (nested _ f (gen u g r))))

      counted-≥ : ∀ u (a : Analysis Γ) p w r
                → length (concatMap pick (meaning u a (p , w) r))
                  ≤ length (concatMap (filledAt h) (meaning u (counted k a) (p , w) r))
      counted-≥ u empty p w r rewrite meaning-none u (p , w) r = z≤n
      counted-≥ u (a ∥ b) p w r =
        subst₂ _≤_ (both pick u a b p w r) (both (filledAt h) u (counted k a) (counted k b) p w r)
          (ℕP.+-mono-≤ (counted-≥ u a p w r) (counted-≥ u b p w r))
      counted-≥ u (leaf l) p w r =
        subst (λ x → length (concatMap pick x)
                     ≤ length (concatMap (filledAt h) (meaning u (countedˡ k l) (p , w) r)))
          (sym (meaning-leaf u l (p , w) r))
          (ℕP.≤-trans (one u l p w r) (counted-leaf u l p w r))
      counted-≥ u (act g a) p w r =
        subst₂ _≤_ (after pick u g a p w r) (after (filledAt h) u g (counted k a) p w r)
          (pairs _ _ (gen u g r) (λ ((q , v) , x) → counted-≥ u a (p ++ q) _ x))

    picked-once : ∀ u (a : Analysis Γ) → keepsOnce k h a ≡ true → ∀ e
                → length (concatMap pick (meaningEvent u a e)) ≤ 1
    picked-once u a q e =
      ℕP.≤-trans (counted-≥ u a [] (weight e) (row e))
        (subst (_≤ 1)
          (sym (trans (as-fills h u (meaning u (counted k a) ([] , weight e) (row e)))
                      (cong (λ fs → length (fillsAt h fs))
                            (sym (embeds (counted k a) u [] (weight e) (row e))))))
          (fillsOnceAt-once h (counted k a) q u e))

  kept-once : ∀ h ys u (a : Analysis Γ) → keepsOnce foldᵏ h a ≡ true → ∀ e
            → length (concatMap (keptAt h ys) (meaningEvent u a e)) ≤ 1
  kept-once h ys = picked-once h foldᵏ (keptAt h ys) (kept-one h ys)

  filled-once : ∀ h u (a : Analysis Γ) → keepsOnce binsᵏ h a ≡ true → ∀ e
              → length (concatMap (filledAt h) (meaningEvent u a e)) ≤ 1
  filled-once h = picked-once h binsᵏ (filledAt h) (filled-one h)

  ticked-once : ∀ q x u (a : Analysis Γ) → keepsOnce rowᵏ (joinPath q x) a ≡ true → ∀ e
              → length (concatMap (tickedAt (q , x)) (meaningEvent u a e)) ≤ 1
  ticked-once q x = picked-once (joinPath q x) rowᵏ (tickedAt (q , x)) (ticked-one q x)

------------------------------------------------------------------------
-- Cells are in bounds
------------------------------------------------------------------------

-- Every axis has a bin.
Binned : ∀ {ys} → Cells ys → Set
Binned inOne        = ⊤
Binned (inBins x _) = 0 < nBins x
Binned (c ×ᶜ d)     = Binned c × Binned d

private
  below : ℚ → ℕ → (lo hi : Decimal) → ℕ → Bool
  below v n lo hi k = fromℕℚ k *ℚ (toℚ hi - toℚ lo) ≤ᵇ (v - toℚ lo) *ℚ fromℕℚ (suc n)

  binOf-< : ∀ x v → 0 < nBins x → binOf x v < nBins x
  binOf-< (mkAxis (suc n) lo hi) v _ = by (toℚ hi ≤ᵇ toℚ lo)
    where
      by : ∀ b → (if b then 0 else length (filterᵇ (below v n lo hi) (applyUpTo suc n))) < suc n
      by true  = s≤s z≤n
      by false = s≤s (ℕP.≤-trans (LP.length-filter _ (applyUpTo suc n))
                                 (ℕP.≤-reflexive (LP.length-applyUpTo suc n)))

cellOf-< : ∀ {ys} (c : Cells ys) → Binned c → ∀ y → cellOf c y < size c
cellOf-< inOne        _       y = s≤s z≤n
cellOf-< (inBins x e) p       y = binOf-< x (evalExpr nominal (asRow y) e) p
cellOf-< (c ×ᶜ d)     (p , q) y =
  ℕP.<-≤-trans (ℕP.+-monoʳ-< (cellOf c y * size d) (cellOf-< d q y))
    (subst (_≤ size c * size d) (ℕP.+-comm (size d) (cellOf c y * size d))
           (ℕP.*-monoˡ-≤ (size d) (cellOf-< c p y)))

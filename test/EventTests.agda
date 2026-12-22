{-# OPTIONS --without-K --safe #-}

-- Folds over a sample and the end of an event (`docs/Categories.md` §2.4, §2.5):
-- commutative folds are functions on bags, and `(y , y²)` with its limits.
module EventTests where

open import Algebra.Bundles using (CommutativeMonoid)
open import Data.List.Base using (List; []; _∷_; _++_; map; foldr; concatMap)
import Data.List.Properties as LP
open import Data.List.Relation.Binary.Permutation.Propositional as Perm using (_↭_; prep; swap)
import Data.List.Relation.Binary.Permutation.Propositional.Properties as PermP
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_)
import Data.Rational.Properties as ℚP
open import Data.Rational.Solver using (module +-*-Solver)
open import Function.Base using (_∘_; id)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality hiding ([_])

private variable
  A X Y Z : Set

------------------------------------------------------------------------
-- 1. Order-independent folds are exactly the functions on bags
------------------------------------------------------------------------
record FoldC (A X : Set) : Set₁ where
  field
    R       : CommutativeMonoid 0ℓ 0ℓ
  open CommutativeMonoid R public hiding (refl; sym; trans; reflexive; setoid; isEquivalence)
  field
    inj     : A → Carrier
    out     : Carrier → X
    out-≈   : ∀ {a b} → a ≈ b → out a ≡ out b

  reduce : List A → Carrier
  reduce = foldr (λ x r → inj x ∙ r) ε
  run : List A → X
  run = out ∘ reduce

  reduce-++ : ∀ xs ys → reduce (xs ++ ys) ≈ reduce xs ∙ reduce ys
  reduce-++ []       ys = CommutativeMonoid.sym R (identityˡ _)
  reduce-++ (x ∷ xs) ys =
    CommutativeMonoid.trans R (∙-congˡ (reduce-++ xs ys)) (CommutativeMonoid.sym R (assoc _ _ _))

  exchange : ∀ a b c → (a ∙ (b ∙ c)) ≈ (b ∙ (a ∙ c))
  exchange a b c = CommutativeMonoid.trans R (CommutativeMonoid.sym R (assoc a b c))
    (CommutativeMonoid.trans R (∙-congʳ (comm a b)) (assoc b a c))

  reduce-↭ : ∀ {xs ys} → xs ↭ ys → reduce xs ≈ reduce ys
  reduce-↭ Perm.refl      = CommutativeMonoid.refl R
  reduce-↭ (prep x p)     = ∙-congˡ (reduce-↭ p)
  reduce-↭ (swap x y p)   =
    CommutativeMonoid.trans R (∙-congˡ (∙-congˡ (reduce-↭ p))) (exchange _ _ _)
  reduce-↭ (Perm.trans p q) = CommutativeMonoid.trans R (reduce-↭ p) (reduce-↭ q)

  run-↭ : ∀ {xs ys} → xs ↭ ys → run xs ≡ run ys
  run-↭ p = out-≈ (reduce-↭ p)

open FoldC

-- A function on bags: a function on lists that ignores order.
record BagFun (A X : Set) : Set where
  field
    fun    : List A → X
    fun-↭  : ∀ {xs ys} → xs ↭ ys → fun xs ≡ fun ys
open BagFun

free : BagFun A X → FoldC A X
free {A = A} f = record { R = PermP.++-commutativeMonoid {A = A} ; inj = _∷ [] ; out = fun f ; out-≈ = fun-↭ f }

run-free : (f : BagFun A X) → ∀ xs → run (free f) xs ≡ fun f xs
run-free f xs = cong (fun f) (go xs)
  where go : ∀ xs → reduce (free f) xs ≡ xs
        go []       = refl
        go (x ∷ xs) = cong (x ∷_) (go xs)

record _⇒_ (F G : FoldC A X) : Set where
  private module F = FoldC F
          module G = FoldC G
  field
    h     : F.Carrier → G.Carrier
    h-≈   : ∀ {a b} → a F.≈ b → h a G.≈ h b
    h-ε   : h F.ε G.≈ G.ε
    h-∙   : ∀ a b → h (a F.∙ b) G.≈ (h a G.∙ h b)
    h-inj : ∀ x → h (F.inj x) G.≈ G.inj x
    h-out : ∀ r → G.out (h r) ≡ F.out r

⇒-run : {F G : FoldC A X} → F ⇒ G → ∀ xs → run F xs ≡ run G xs
⇒-run {F = F} {G} m xs = trans (sym (h-out _)) (out-≈ G (go xs))
  where
    open _⇒_ m
    module G = CommutativeMonoid (R G)
    go : ∀ xs → G._≈_ (h (reduce F xs)) (reduce G xs)
    go []       = h-ε
    go (x ∷ xs) = G.trans (h-∙ _ _) (G.∙-cong (h-inj x) (go xs))

canonical : (F : FoldC A X) → free (record { fun = run F ; fun-↭ = run-↭ F }) ⇒ F
canonical F = record
  { h = reduce F ; h-≈ = reduce-↭ F ; h-ε = CommutativeMonoid.refl (R F)
  ; h-∙ = reduce-++ F ; h-inj = λ x → identityʳ F _ ; h-out = λ _ → refl }

------------------------------------------------------------------------
-- 2. Ending an event: y ↦ (y, y²)
------------------------------------------------------------------------
sum sumsq : List ℚ → ℚ
sum   = foldr _+_ 0ℚ
sumsq = sum ∘ map (λ y → y * y)

end : ℚ → ℚ × ℚ
end y = y , y * y

act : ℚ → ℚ × ℚ → ℚ × ℚ
act w (a , b) = w * a , (w * w) * b

-- The event's weight may be applied before or after.
end-act : ∀ w y → end (w * y) ≡ act w (end y)
end-act w y = cong (w * y ,_)
  (solve 2 (λ w y → (w :* y) :* (w :* y) := (w :* w) :* (y :* y)) refl w y)
  where open +-*-Solver

-- If no two fills of an event share a bin, squaring per fill is the same.
one-fill : ∀ ys → AllPairs (λ a b → a * b ≡ 0ℚ) ys → sum ys * sum ys ≡ sumsq ys
one-fill []       []       = refl
one-fill (y ∷ ys) (z ∷ zs) = begin
  (y + sum ys) * (y + sum ys)
    ≡⟨ solve 2 (λ y s → (y :+ s) :* (y :+ s) := y :* y :+ ((y :* s :+ y :* s) :+ s :* s)) refl y (sum ys) ⟩
  y * y + ((y * sum ys + y * sum ys) + sum ys * sum ys)
    ≡⟨ cong₂ (λ a b → y * y + ((a + a) + b)) (zero ys z) (one-fill ys zs) ⟩
  y * y + ((0ℚ + 0ℚ) + sumsq ys)
    ≡⟨ cong (y * y +_) (trans (cong (_+ sumsq ys) (ℚP.+-identityˡ 0ℚ)) (ℚP.+-identityˡ _)) ⟩
  y * y + sumsq ys ∎
  where
    open ≡-Reasoning
    open +-*-Solver
    zero : ∀ ys → All (λ b → y * b ≡ 0ℚ) ys → y * sum ys ≡ 0ℚ
    zero []       []       = ℚP.*-zeroʳ y
    zero (b ∷ bs) (p ∷ ps) = trans (ℚP.*-distribˡ-+ y b (sum bs))
      (trans (cong₂ _+_ p (zero bs ps)) (ℚP.+-identityˡ 0ℚ))

-- Merging two bins, for any sample: the cross term is what is needed.
merge : (es : List (ℚ × ℚ))
      → sumsq (map (λ (a , b) → a + b) es)
        ≡ sumsq (map proj₁ es)
          + ((sum (map (λ (a , b) → a * b) es) + sum (map (λ (a , b) → a * b) es))
             + sumsq (map proj₂ es))
merge []             = refl
merge ((a , b) ∷ es) = trans (cong ((a + b) * (a + b) +_) (merge es))
  (solve 5 (λ a b p c q →
      (a :+ b) :* (a :+ b) :+ (p :+ ((c :+ c) :+ q))
      := (a :* a :+ p) :+ (((a :* b :+ c) :+ (a :* b :+ c)) :+ (b :* b :+ q)))
    refl a b (sumsq (map proj₁ es)) (sum (map (λ (a , b) → a * b) es)) (sumsq (map proj₂ es)))
  where open +-*-Solver


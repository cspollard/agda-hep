{-# OPTIONS --without-K --safe #-}

-- What two of the checks mean. A list with no repeats is `Unique`
-- (`unrepeated`), so the cutflow rows of a checked analysis have distinct keys.
--
-- And "no duplicate scale factor", for the reference evaluator: if no
-- slot is applied inside itself, multiplying the weights of slot `k` by `c`
-- multiplies each fill's weight by `c` once or not at all, never by `c²`.
module HEP.Backend.CheckProofs where

open import Data.Bool.Base using (Bool; true; false; T; if_then_else_)
open import Data.Bool.ListAction using (any)
open import Data.List.Base using (List; []; _∷_; _++_; concatMap)
open import Data.List.Properties using (++-conicalˡ; ++-conicalʳ)
open import Data.List.Relation.Binary.Pointwise using (Pointwise; []; _∷_)
  renaming (++⁺ to Pointwise-++)
open import Data.Nat.Base using (ℕ; _≡ᵇ_)
open import Data.Nat.Properties using (_≟_; ≡ᵇ⇒≡)
open import Data.Rational.Base using (ℚ; _*_)
import Data.Rational.Properties as ℚP
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Decidable using (yes; no; does; dec-true)
open import Data.Bool.Properties using (∨-zeroʳ)
open import Data.Empty using (⊥-elim)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All.Properties using (¬Any⇒All¬)
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Relation.Binary.Definitions using (DecidableEquality)
import Data.List.Membership.DecPropositional as Membership

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Algebra using (foldAnalysis)
open import HEP.DSL.Variations using (universes)
open import HEP.Backend.Eval
open import HEP.Backend.Static using (reapplied)
open import HEP.Backend.Check using (repeated)

unrepeated : {A : Set} (_≟′_ : DecidableEquality A) (xs : List A)
           → repeated _≟′_ xs ≡ [] → Unique xs
unrepeated _≟′_ []       _ = []
unrepeated _≟′_ (x ∷ xs) q with Membership._∈?_ _≟′_ x xs
unrepeated _≟′_ (x ∷ xs) () | yes _
unrepeated _≟′_ (x ∷ xs) q  | no x∉ = ¬Any⇒All¬ xs x∉ ∷ unrepeated _≟′_ xs q

-- `a` with every weight of slot `k` multiplied by `c`.
rescale : ∀ {Γ} → ℕ → Decimal → Analysis Γ → Analysis Γ
rescale k c empty          = empty
rescale k c (a ∥ b)        = rescale k c a ∥ rescale k c b
rescale k c (channel s a)  = channel s (rescale k c a)
rescale k c (guard e a)    = guard e (rescale k c a)
rescale k c (tally n e)    = tally n e
rescale k c (withSF j w a) =
  withSF j (if j ≡ᵇ k then mul w (lit c) else w) (rescale k c a)
rescale k c (hist1D n x e) = hist1D n x e
rescale k c (each r es a)  = each r es (rescale k c a)
rescale k c (bind es a)    = bind es (rescale k c a)
rescale k c (along f a)    = along f (rescale k c a)

-- `g` is `f` with its weight multiplied by `m`.
Scaled : ℚ → FillRecord → FillRecord → Set
Scaled m g f = g ≡ record f { fillWgt = fillWgt f * m }

Once : ℚ → FillRecord → FillRecord → Set
Once m g f = g ≡ f ⊎ Scaled m g f

private
  swap : ∀ w m x → w * m * x ≡ w * x * m
  swap w m x =
    trans (ℚP.*-assoc w m x)
      (trans (cong (w *_) (ℚP.*-comm m x)) (sym (ℚP.*-assoc w x m)))

  scaleWgt : ∀ {Γ} → ℚ → EvalCtx Γ → EvalCtx Γ
  scaleWgt m ctx = record ctx { ctxWeight = ctxWeight ctx * m }

  eval : ∀ {Γ} → Analysis Γ → EvalCtx Γ → List FillRecord
  eval a = foldAnalysis evalAlg a

  concatMap-pw : ∀ {A : Set} {R : FillRecord → FillRecord → Set}
                   (f g : A → List FillRecord)
               → (∀ x → Pointwise R (f x) (g x))
               → ∀ xs → Pointwise R (concatMap f xs) (concatMap g xs)
  concatMap-pw f g h []       = []
  concatMap-pw f g h (x ∷ xs) = Pointwise-++ (h x) (concatMap-pw f g h xs)

  -- The membership test of `reapplied`.
  elemᵇ : ℕ → List ℕ → Bool
  elemᵇ n = any (λ x → does (n ≟ x))

  elem-true : ∀ n xs → n ∈ xs → elemᵇ n xs ≡ true
  elem-true n (x ∷ xs) (here refl) rewrite dec-true (n ≟ n) refl = refl
  elem-true n (x ∷ xs) (there p)   rewrite elem-true n xs p = ∨-zeroʳ (does (n ≟ x))

  -- A slot already applied does not occur again.
  fresh : ∀ {Γ} k s (w : Expr Γ num) (a : Analysis Γ)
        → k ∈ s → reapplied s (withSF k w a) ≢ []
  fresh k s w a k∈s q rewrite elem-true k s k∈s with () ← q

-- Inside slot `k` (so it does not occur again), a factor on the incoming weight
-- reaches every fill unchanged.
below : ∀ {Γ} k c m s (a : Analysis Γ) → k ∈ s → reapplied s a ≡ []
      → ∀ ctx → Pointwise (Scaled m) (eval (rescale k c a) (scaleWgt m ctx)) (eval a ctx)
below k c m s empty k∈ q ctx = []
below k c m s (a ∥ b) k∈ q ctx =
  Pointwise-++ (below k c m s a k∈ (++-conicalˡ _ _ q) ctx)
               (below k c m s b k∈ (++-conicalʳ (reapplied s a) _ q) ctx)
below k c m s (channel t a) k∈ q ctx = below k c m s a k∈ q _
below k c m s (guard e a) k∈ q ctx with evalIn ctx e
... | true  = below k c m s a k∈ q ctx
... | false = []
below k c m s (tally n e) k∈ q ctx = []
below k c m s (withSF j w a) k∈ q ctx with j ≡ᵇ k in eq
... | true  rewrite ≡ᵇ⇒≡ j k (subst T (sym eq) _) = ⊥-elim (fresh k s w a k∈ q)
... | false =
  subst-ctx (swap (ctxWeight ctx) m (evalIn ctx w))
    (below k c m (j ∷ s) a (there k∈) (++-conicalʳ _ _ q)
           (record ctx { ctxWeight = ctxWeight ctx * evalIn ctx w }))
  where
    subst-ctx : ∀ {x y ys} → y ≡ x
              → Pointwise (Scaled m) (eval (rescale k c a) (record ctx { ctxWeight = x })) ys
              → Pointwise (Scaled m) (eval (rescale k c a) (record ctx { ctxWeight = y })) ys
    subst-ctx refl p = p
below k c m s (hist1D n x e) k∈ q ctx = refl ∷ []
below k c m s (bind es a) k∈ q ctx = below k c m s a k∈ q _
below k c m s (along f a) k∈ q ctx = below k c m s a k∈ q _
below k c m s (each r es a) k∈ q ctx =
  concatMap-pw _ _ (λ o → below k c m s a k∈ q _) (lookupRow (ctxRow ctx) r)

-- Outside it, each fill is scaled once or not at all.
once : ∀ {Γ} k c s (a : Analysis Γ) → reapplied s a ≡ []
     → ∀ ctx → Pointwise (Once (toℚ c)) (eval (rescale k c a) ctx) (eval a ctx)
once k c s empty q ctx = []
once k c s (a ∥ b) q ctx =
  Pointwise-++ (once k c s a (++-conicalˡ _ _ q) ctx)
               (once k c s b (++-conicalʳ (reapplied s a) _ q) ctx)
once k c s (channel t a) q ctx = once k c s a q _
once k c s (guard e a) q ctx with evalIn ctx e
... | true  = once k c s a q ctx
... | false = []
once k c s (tally n e) q ctx = []
once k c s (withSF j w a) q ctx with j ≡ᵇ k in eq
... | false = once k c (j ∷ s) a (++-conicalʳ _ _ q) _
... | true  =
  subst-ctx (ℚP.*-assoc (ctxWeight ctx) (evalIn ctx w) (toℚ c))
    (map-inj₂ (below k c (toℚ c) (j ∷ s) a (here (sym (≡ᵇ⇒≡ j k (subst T (sym eq) _)))) (++-conicalʳ _ _ q)
                     (record ctx { ctxWeight = ctxWeight ctx * evalIn ctx w })))
  where
    map-inj₂ : ∀ {xs ys} → Pointwise (Scaled (toℚ c)) xs ys → Pointwise (Once (toℚ c)) xs ys
    map-inj₂ []       = []
    map-inj₂ (p ∷ ps) = inj₂ p ∷ map-inj₂ ps

    subst-ctx : ∀ {x y ys} → x ≡ y
              → Pointwise (Once (toℚ c)) (eval (rescale k c a) (record ctx { ctxWeight = x })) ys
              → Pointwise (Once (toℚ c)) (eval (rescale k c a) (record ctx { ctxWeight = y })) ys
    subst-ctx refl p = p
once k c s (hist1D n x e) q ctx = inj₁ refl ∷ []
once k c s (bind es a) q ctx = once k c s a q _
once k c s (along f a) q ctx = once k c s a q _
once k c s (each r es a) q ctx =
  concatMap-pw _ _ (λ o → once k c s a q _) (lookupRow (ctxRow ctx) r)

-- For one event, under any variations.
rescale-once : ∀ {Γ} k c (a : Analysis Γ) → reapplied [] a ≡ [] → ∀ vs e
             → Pointwise (Once (toℚ c)) (evalUnder vs (rescale k c a) e) (evalUnder vs a e)
rescale-once k c a q vs e =
  concatMap-pw (λ u → eval (rescale k c a) (start u)) (λ u → eval a (start u))
               (λ u → once k c [] a q (start u)) (universes vs)
  where
    start = λ u → mkCtx (row e) "" (weight e) u

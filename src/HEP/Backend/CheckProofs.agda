{-# OPTIONS --without-K --safe #-}

-- What two of the checks mean. A list with no repeats is `Unique`
-- (`unrepeated`), so the cutflow rows of a checked analysis have distinct keys.
--
-- And "no duplicate scale factor", for the evaluator: if no
-- slot is applied inside itself, multiplying the weights of slot `k` by `c`
-- multiplies each fill's weight by `c` once or not at all, never by `c²`.
module HEP.Backend.CheckProofs where

open import Data.Bool.Base using (Bool; true; false; T; if_then_else_)
open import Data.Bool.ListAction using (any)
open import Data.List.Base using (List; []; _∷_; [_]; _++_; map; concatMap; foldl)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.Product.Base using (_,_)
open import Relation.Nullary.Negation.Core using (¬_)
open import Data.List.Properties using (++-conicalˡ; ++-conicalʳ)
open import Data.List.Relation.Binary.Pointwise using (Pointwise; []; _∷_)
  renaming (++⁺ to Pointwise-++)
open import Data.List.Relation.Binary.Pointwise using () renaming (refl to Pointwise-refl)
open import Data.Rational.Base using (ℚ; _*_)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
open import Data.String.Properties using (_≟_)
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
open import HEP.Backend.Static using (reapplied; clashing)
open import HEP.DSL.Generators using (rescaleᵍ; slotsᵍ)
open import HEP.Semantics.Constructs using (gen-rescale; Rescales)
open import HEP.Semantics.Output using (fillᵖ; tickᵖ; notedᵖ; payloadˡ; place; fills)

open FreeAnalyses using (leaf; act)
open import HEP.Backend.Check using (repeated)

unrepeated : {A : Set} (_≟′_ : DecidableEquality A) (xs : List A)
           → repeated _≟′_ xs ≡ [] → Unique xs
unrepeated _≟′_ []       _ = []
unrepeated _≟′_ (x ∷ xs) q with Membership._∈?_ _≟′_ x xs
unrepeated _≟′_ (x ∷ xs) () | yes _
unrepeated _≟′_ (x ∷ xs) q  | no x∉ = ¬Any⇒All¬ xs x∉ ∷ unrepeated _≟′_ xs q

-- `a` with every weight of slot `k` multiplied by `c`.
rescale : ∀ {Γ} → String → Decimal → Analysis Γ → Analysis Γ
rescale k c empty     = empty
rescale k c (a ∥ b)   = rescale k c a ∥ rescale k c b
rescale k c (leaf l)  = leaf l
rescale k c (act g a) = act (rescaleᵍ k c g) (rescale k c a)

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
  elemᵇ : String → List String → Bool
  elemᵇ n = any (λ x → does (n ≟ x))

  elem-true : ∀ n xs → n ∈ xs → elemᵇ n xs ≡ true
  elem-true n (x ∷ xs) (here refl) rewrite dec-true (n ≟ n) refl = refl
  elem-true n (x ∷ xs) (there p)   rewrite elem-true n xs p = ∨-zeroʳ (does (n ≟ x))

  -- A slot already applied is not taken again.
  fresh : ∀ k s ks → k ∈ s → k ∈ ks → clashing s ks ≢ []
  fresh k s (_ ∷ ks) k∈s (here refl) q rewrite elem-true k s k∈s with () ← q
  fresh k s (j ∷ ks) k∈s (there k∈)  q =
    fresh k (j ∷ s) ks (there k∈s) k∈ (++-conicalʳ _ _ q)

  -- The bodies under a generator, row by row.
  over : ∀ {A : Set} {S : A → A → Set} {R : FillRecord → FillRecord → Set}
           (f g : A → List FillRecord) → (∀ {x y} → S x y → Pointwise R (f x) (g y))
       → ∀ {xs ys} → Pointwise S xs ys → Pointwise R (concatMap f xs) (concatMap g ys)
  over f g h []       = []
  over f g h (p ∷ ps) = Pointwise-++ (h p) (over f g h ps)

-- Inside slot `k` (so it does not occur again), a factor on the incoming weight
-- reaches every fill unchanged.
below : ∀ {Γ} k c m s (a : Analysis Γ) → k ∈ s → reapplied s a ≡ []
      → ∀ ctx → Pointwise (Scaled m) (eval (rescale k c a) (scaleWgt m ctx)) (eval a ctx)
below k c m s empty     k∈ q ctx = []
below k c m s (a ∥ b)   k∈ q ctx =
  Pointwise-++ (below k c m s a k∈ (++-conicalˡ _ _ q) ctx)
               (below k c m s b k∈ (++-conicalʳ (reapplied s a) _ q) ctx)
below k c m s (leaf l)  k∈ q ctx = leaf-fills (payloadˡ (ctxVar ctx) l (ctxRow ctx))
  where
    leaf-fills : ∀ ps → Pointwise (Scaled m)
                   (concatMap (fills (ctxVar ctx))
                      (map (place [ ctxPath ctx ] (ctxWeight ctx * m)) ps))
                   (concatMap (fills (ctxVar ctx))
                      (map (place [ ctxPath ctx ] (ctxWeight ctx)) ps))
    leaf-fills []                = []
    leaf-fills (fillᵖ _ _ _ ∷ ps) = refl ∷ leaf-fills ps
    leaf-fills (tickᵖ _ _ ∷ ps)   = leaf-fills ps
    leaf-fills (notedᵖ _ _ _ ∷ ps) = leaf-fills ps
below k c m s (act g a) k∈ q ctx =
  over (λ y → eval (rescale k c a) (rowCtx (scaleWgt m ctx) y))
       (λ y → eval a (rowCtx ctx y))
       rows (gen-rescale (ctxVar ctx) k c g (ctxRow ctx))
  where
    unused : ¬ k ∈ slotsᵍ g
    unused k∈g = fresh k s (slotsᵍ g) k∈ k∈g (++-conicalˡ _ _ q)

    rows : ∀ {x y} → Rescales k (slotsᵍ g) (toℚ c) x y
         → Pointwise (Scaled m) (eval (rescale k c a) (rowCtx (scaleWgt m ctx) x))
                                (eval a (rowCtx ctx y))
    rows {(p , v) , r} (refl , refl , inj₂ (_ , k∈g)) = ⊥-elim (unused k∈g)
    rows {(p , v) , r} (refl , refl , inj₁ refl) =
      subst (λ w → Pointwise (Scaled m)
                     (eval (rescale k c a) (mkCtx r (foldl joinPath (ctxPath ctx) p) w (ctxVar ctx)))
                     (eval a (rowCtx ctx ((p , v) , r))))
            (swap (ctxWeight ctx) v m)
            (below k c m (slotsᵍ g ++ s) a (∈-++⁺ʳ (slotsᵍ g) k∈)
                   (++-conicalʳ (clashing s (slotsᵍ g)) _ q) (rowCtx ctx ((p , v) , r)))

-- Outside it, each fill is scaled once or not at all.
once : ∀ {Γ} k c s (a : Analysis Γ) → reapplied s a ≡ []
     → ∀ ctx → Pointwise (Once (toℚ c)) (eval (rescale k c a) ctx) (eval a ctx)
once k c s empty     q ctx = []
once k c s (a ∥ b)   q ctx =
  Pointwise-++ (once k c s a (++-conicalˡ _ _ q) ctx)
               (once k c s b (++-conicalʳ (reapplied s a) _ q) ctx)
once k c s (leaf l)  q ctx = Pointwise-refl (inj₁ refl)
once k c s (act g a) q ctx =
  over (λ y → eval (rescale k c a) (rowCtx ctx y)) (λ y → eval a (rowCtx ctx y))
       rows (gen-rescale (ctxVar ctx) k c g (ctxRow ctx))
  where
    q′ = ++-conicalʳ (clashing s (slotsᵍ g)) _ q

    rows : ∀ {x y} → Rescales k (slotsᵍ g) (toℚ c) x y
         → Pointwise (Once (toℚ c)) (eval (rescale k c a) (rowCtx ctx x))
                                    (eval a (rowCtx ctx y))
    rows {(p , v) , r} (refl , refl , inj₁ refl) =
      once k c (slotsᵍ g ++ s) a q′ (rowCtx ctx ((p , v) , r))
    rows {(p , _) , r} {(_ , v) , _} (refl , refl , inj₂ (refl , k∈g)) =
      subst (λ w → Pointwise (Once (toℚ c))
                     (eval (rescale k c a) (mkCtx r (foldl joinPath (ctxPath ctx) p) w (ctxVar ctx)))
                     (eval a (rowCtx ctx ((p , v) , r))))
            (ℚP.*-assoc (ctxWeight ctx) v (toℚ c))
            (map-inj₂ (below k c (toℚ c) (slotsᵍ g ++ s) a (∈-++⁺ˡ k∈g) q′
                             (rowCtx ctx ((p , v) , r))))
      where
        map-inj₂ : ∀ {xs ys} → Pointwise (Scaled (toℚ c)) xs ys
                 → Pointwise (Once (toℚ c)) xs ys
        map-inj₂ []       = []
        map-inj₂ (p ∷ ps) = inj₂ p ∷ map-inj₂ ps

-- For one event, at any points.
rescale-once : ∀ {Γ} k c (a : Analysis Γ) → reapplied [] a ≡ [] → ∀ vs e
             → Pointwise (Once (toℚ c)) (evalUnder vs (rescale k c a) e) (evalUnder vs a e)
rescale-once k c a q vs e =
  concatMap-pw (λ u → eval (rescale k c a) (start u)) (λ u → eval a (start u))
               (λ u → once k c [] a q (start u)) (universes vs)
  where
    start = λ u → mkCtx (row e) "" (weight e) u

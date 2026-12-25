{-# OPTIONS --without-K --safe #-}

-- The named outputs are the written ones (`HEP.DSL.Output.asWritten`): the
-- bins and cutflow rows of the specification are the runs of `histʷ` and
-- `tallyʷ`, through the same function `output` as any written output.
--
--   * `histogram-written`: on events whose fills of `h` have the axis `ax`
--     (`OnAxis`; `check` refuses two axes at one path), cell `b` of the run of
--     `histʷ ax` is `(Σw, Σw², Σwx)` of bin `b`.
--   * `tally-written`: the run of `tallyʷ` is the four numbers of the cutflow
--     row.
module HEP.Semantics.Meaning.Output where

open import Algebra.Bundles using (CommutativeMonoid)
open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; concatMap; foldr; map)
import Data.List.Properties as LP
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Nat.Base using (ℕ; _≡ᵇ_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
open import Data.Unit.Base using (⊤)
open import Data.Vec.Base using (Vec; []; _∷_; replicate; zipWith)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary.Decidable.Core using (does)

open import HEP.Category.Fold using (BinMoments; mkMoments)
open import HEP.Core.Reducer
open import HEP.DSL.Types
open import HEP.DSL.Analysis using (Analysis)
open import HEP.DSL.Dependence using (sameHist)
open import HEP.DSL.Output
open import HEP.DSL.Sites using (_≟ᵏ_)
open import HEP.DSL.Point using (Point)
open import HEP.Semantics.Output
open import HEP.Semantics.Run
open import HEP.Semantics.Written
open import HEP.Semantics.Specification

private
  variable
    Γ : Schema

  module Moments = Reduce momentsR
  module Cuts    = Reduce countsR

  _⊕_ : ∀ {n} → Vec ℚ n → Vec ℚ n → Vec ℚ n
  _⊕_ = zipWith _+_

  zeros : ∀ {n} → Vec ℚ n
  zeros = replicate _ 0ℚ

  module Vecs n = CommutativeMonoid (vecs n)

------------------------------------------------------------------------
-- Sums of a written output over a bag
------------------------------------------------------------------------

module _ {ys} (W : Written ys) (θ : ORow (inputs W)) where

  sumsOf-++ : ∀ c xs ys → sumsOf W θ (xs ++ ys) c ≡ sumsOf W θ xs c ⊕ sumsOf W θ ys c
  sumsOf-++ c [] zs = sym (Vecs.identityˡ _ _)
  sumsOf-++ c (x ∷ xs) zs =
    trans (cong (inCell W θ c x ⊕_) (sumsOf-++ c xs zs)) (sym (Vecs.assoc _ _ _ _))

------------------------------------------------------------------------
-- Histograms
------------------------------------------------------------------------

-- The values of the histogram at `h`, without their axes.
valuesAt : String → Record → List (ℚ × ORow Observable)
valuesAt h (filled p n x v w) =
  if sameHist (joinPath (at p) n) h then (w , v ∷ []) ∷ [] else []
valuesAt h (ticked _ _ _ _)  = []
valuesAt h (noted _ _ _ _ _) = []

-- A fill of `h` has the axis `ax`.
OnAxis : String → Axis → Record → Set
OnAxis h ax (filled p n x _ _) = sameHist (joinPath (at p) n) h ≡ true → x ≡ ax
OnAxis h ax (ticked _ _ _ _)   = ⊤
OnAxis h ax (noted _ _ _ _ _)  = ⊤

private
  pair : BinMoments ℚ → Vec ℚ 2
  pair (mkMoments y _ m) = y ∷ m ∷ []

  triple : BinMoments ℚ → Vec ℚ 3
  triple (mkMoments y y² m) = y ∷ y² ∷ m ∷ []

  pair-∙ : ∀ m n → pair m ⊕ pair n ≡ pair (Reducer._∙_ momentsR m n)
  pair-∙ (mkMoments _ _ _) (mkMoments _ _ _) = refl

  pair-ε : zeros ≡ pair (Reducer.ε momentsR)
  pair-ε = refl

module _ (h : String) (ax : Axis) (b : ℕ) where
  private
    W = histʷ ax
    S = λ bag → sumsOf W [] bag b

    -- One value in the bin: its weight and moment.
    one-value : ∀ w v → eachOf W [] (w , v ∷ []) ≡ pair (Reducer.act momentsR w (mkMoments 1ℚ 1ℚ v))
    one-value w v = cong (λ y → y ∷ w * v ∷ []) (sym (ℚP.*-identityʳ w))

    -- Given whether the name is the right one, and the bin.
    here-or-not : ∀ (s t : Bool) e m → (binOf ax e ≡ᵇ b) ≡ t → ∀ w
                → eachOf W [] (w , e ∷ []) ≡ pair m
                → S (if s then (w , e ∷ []) ∷ [] else [])
                  ≡ pair (if s then (if t then m else Reducer.ε momentsR) else Reducer.ε momentsR)
    here-or-not false t e m q w p = refl
    here-or-not true  t e m q w p =
      trans (Vecs.identityʳ _ _) (cell t (binOf ax e ≡ᵇ b) q)
      where
        cell : ∀ t c → c ≡ t → (if c then eachOf W [] (w , e ∷ []) else zeros)
                               ≡ pair (if t then m else Reducer.ε momentsR)
        cell true  _ refl = p
        cell false _ refl = refl

    fill : ∀ (s : Bool) x v w → (s ≡ true → x ≡ ax)
         → S (if s then (w , v ∷ []) ∷ [] else [])
           ≡ pair (if s ∧ (binOf x v ≡ᵇ b)
                   then Reducer.act momentsR w (mkMoments 1ℚ 1ℚ v) else Reducer.ε momentsR)
    fill false x v w ok = refl
    fill true  x v w ok rewrite ok refl =
      here-or-not true (binOf ax v ≡ᵇ b) v (Reducer.act momentsR w (mkMoments 1ℚ 1ℚ v))
                  refl w (one-value w v)

    one-record : ∀ ρ → OnAxis h ax ρ → S (valuesAt h ρ) ≡ pair (recordBin h b ρ)
    one-record (filled p n x v w) ok = fill (sameHist (joinPath (at p) n) h) x v w ok
    one-record (ticked _ _ _ _)   _  = refl
    one-record (noted _ _ _ _ _)  _  = refl

    all-records : ∀ rs → All (OnAxis h ax) rs
                → S (concatMap (valuesAt h) rs) ≡ pair (Moments.reduce (recordBin h b) rs)
    all-records []       []       = refl
    all-records (ρ ∷ rs) (o ∷ ok) =
      trans (sumsOf-++ W [] b (valuesAt h ρ) (concatMap (valuesAt h) rs))
        (trans (cong₂ _⊕_ (one-record ρ o) (all-records rs ok))
               (pair-∙ (recordBin h b ρ) (Moments.reduce (recordBin h b) rs)))

    end-pair : ∀ m → endOf W [] (pair m) ≡ triple (endBin m)
    end-pair (mkMoments _ _ _) = refl

  -- One event.
  histogram-event : ∀ rs → All (OnAxis h ax) rs
                  → of (output W []) (concatMap (valuesAt h) rs) b
                    ≡ triple (endBin (Moments.reduce (recordBin h b) rs))
  histogram-event rs ok =
    trans (cong (endOf W []) (all-records rs ok)) (end-pair (Moments.reduce (recordBin h b) rs))

  histogram-written
    : ∀ u (a : Analysis Γ) es → All (λ e → All (OnAxis h ax) (meaningEvent u a e)) es
    → run (output W []) (λ e → concatMap (valuesAt h) (meaningEvent u a e)) es b
      ≡ triple (binContent u a h b es)
  histogram-written u a []       []       = refl
  histogram-written u a (e ∷ es) (o ∷ ok) =
    trans (cong₂ _⊕_ (histogram-event (meaningEvent u a e) o) (histogram-written u a es ok))
          (triple-∙ (endBin (⟦binTotal⟧ e)) (binContent u a h b es))
    where
      ⟦binTotal⟧ = λ e → Moments.reduce (recordBin h b) (meaningEvent u a e)

      triple-∙ : ∀ m n → triple m ⊕ triple n ≡ triple (Reducer._∙_ momentsR m n)
      triple-∙ (mkMoments _ _ _) (mkMoments _ _ _) = refl

------------------------------------------------------------------------
-- Cutflow rows
------------------------------------------------------------------------

-- A row's counts as four numbers.
quad : Counts → Vec ℚ 4
quad (mkCounts p f wp wf) = fromℕℚ p ∷ fromℕℚ f ∷ wp ∷ wf ∷ []

private
  quad-∙ : ∀ m n → quad m ⊕ quad n ≡ quad (Reducer._∙_ countsR m n)
  quad-∙ (mkCounts p f _ _) (mkCounts q g _ _) =
    cong₂ (λ x y → x ∷ y ∷ _) (sym (fromℕℚ-+ p q)) (sym (fromℕℚ-+ f g))

module _ (K : Key) where
  private
    W = tallyʷ
    S = λ bag → sumsOf W [] bag 0

    one-record : ∀ ρ → S (tickedAt K ρ) ≡ quad (pick K ρ)
    one-record (filled _ _ _ _ _) = refl
    one-record (noted _ _ _ _ _)  = refl
    one-record (ticked p n q w)   = ticks (does ((at p , n) ≟ᵏ K)) q
      where
        ticks : ∀ s q → S (if s then (w , q ∷ []) ∷ [] else [])
                        ≡ quad (if s then tick q w else Reducer.ε countsR)
        ticks false _     = refl
        ticks true  true  = Vecs.identityʳ _ _
        ticks true  false = Vecs.identityʳ _ _

    all-records : ∀ rs → S (concatMap (tickedAt K) rs) ≡ quad (count K rs)
    all-records []       = refl
    all-records (ρ ∷ rs) =
      trans (sumsOf-++ W [] 0 (tickedAt K ρ) (concatMap (tickedAt K) rs))
        (trans (cong₂ _⊕_ (one-record ρ) (all-records rs))
               (quad-∙ (pick K ρ) (count K rs)))

    end-id : ∀ s → endOf W [] s ≡ s
    end-id (_ ∷ _ ∷ _ ∷ _ ∷ []) = refl

  tally-written
    : ∀ u (a : Analysis Γ) es
    → run (output W []) (λ e → concatMap (tickedAt K) (meaningEvent u a e)) es 0
      ≡ quad (rowContent u a K es)
  tally-written u a []       = refl
  tally-written u a (e ∷ es) =
    trans (cong₂ _⊕_ (trans (end-id _) (all-records (meaningEvent u a e)))
                     (tally-written u a es))
          (quad-∙ (count K (meaningEvent u a e)) (rowContent u a K es))

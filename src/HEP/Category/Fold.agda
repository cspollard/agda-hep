{-# OPTIONS --without-K --safe #-}

-- Dense histogram & moment algebra.
--
-- Histogram filling and `hadd` (addFiles) share the exact same
-- associative-commutative monoid structure:
--   * filling a single bin adds weighted moments `(sumw, sumw2, sumwx)`,
--   * merging two histograms (`mergeHist`) adds them pointwise,
--   * scaling a histogram (`scaleHist`) multiplies moments by a scalar.
--
-- Parameterized over a numeric carrier `W` (e.g. `ℕ` for exact algebraic
-- proofs in tests, or `Float` for numerical demos / MLIR `f64`).
module HEP.Category.Fold where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec; replicate; lookup; zipWith; map)
open import Data.Vec.Properties using ()
open import Data.Product using (_×_; _,_)
open import Function.Base using (_∘_)

open import HEP.Category.Moore using (Moore; mkMoore)

-- Statistical moments stored in each histogram bin.
record BinMoments (W : Set) : Set where
  constructor mkMoments
  field
    sumw  : W   -- Σ w
    sumw2 : W   -- Σ w²
    sumwx : W   -- Σ w·x

open BinMoments public

record NumOps (W : Set) : Set where
  field
    zero# : W
    one#  : W
    _+W_  : W → W → W
    _*W_  : W → W → W

open NumOps

emptyMoments : ∀ {W} → NumOps W → BinMoments W
emptyMoments ops = mkMoments (zero# ops) (zero# ops) (zero# ops)

addMoments : ∀ {W} → NumOps W → BinMoments W → BinMoments W → BinMoments W
addMoments ops a b = mkMoments
  (_+W_ ops (sumw a)  (sumw b))
  (_+W_ ops (sumw2 a) (sumw2 b))
  (_+W_ ops (sumwx a) (sumwx b))

scaleMoments : ∀ {W} → NumOps W → W → BinMoments W → BinMoments W
scaleMoments ops s m = mkMoments
  (_*W_ ops s (sumw m))
  (_*W_ ops (_*W_ ops s s) (sumw2 m))
  (_*W_ ops s (sumwx m))

singleFill : ∀ {W} → NumOps W → W → W → BinMoments W
singleFill ops x w = mkMoments w (_*W_ ops w w) (_*W_ ops w x)

-- Dense 1D histogram with statically known bin count `nBins`.
-- Lowers directly to MLIR `memref<nBins x 3 x f64>`.
Hist : ℕ → Set → Set
Hist nBins W = Vec (BinMoments W) nBins

emptyHist : ∀ {nBins W} → NumOps W → Hist nBins W
emptyHist ops = replicate _ (emptyMoments ops)

-- `hadd` / `addFiles`: pointwise monoid merge of two identically shaped histograms.
-- Schema agreement (same `nBins`) is enforced statically by the type!
mergeHist : ∀ {nBins W} → NumOps W → Hist nBins W → Hist nBins W → Hist nBins W
mergeHist ops = zipWith (addMoments ops)

-- `scaleH`: normalize a histogram by a cross-section / sum-of-weights factor.
scaleHist : ∀ {nBins W} → NumOps W → W → Hist nBins W → Hist nBins W
scaleHist ops s = map (scaleMoments ops s)

-- Update a single bin index in a dense histogram vector.
updateAt : ∀ {n} {A : Set} → Fin n → (A → A) → Vec A n → Vec A n
updateAt {A = A} i f xs = go i xs
  where
    open import Data.Vec.Base using (_∷_; [])
    go : ∀ {n} → Fin n → Vec A n → Vec A n
    go Fin.zero    (x ∷ xs) = f x ∷ xs
    go (Fin.suc j) (x ∷ xs) = x ∷ go j xs

-- Fill a single weighted entry `(binIndex, xValue, weight)` into a dense histogram.
fillHist : ∀ {nBins W} → NumOps W → Hist nBins W → (Fin nBins × W × W) → Hist nBins W
fillHist ops h (b , x , w) = updateAt b (addMoments ops (singleFill ops x w)) h

-- Histogram fill as a Moore machine.
histMoore : ∀ {nBins W} → NumOps W → Moore (Fin nBins × W × W) (Hist nBins W)
histMoore {nBins} {W} ops = mkMoore (Hist nBins W) (emptyHist ops) (fillHist ops) (λ h → h)

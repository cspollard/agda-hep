{-# OPTIONS --without-K --safe #-}

-- How a kernel accumulates each output, read off the analysis (on trial:
-- `docs/roadmap.md`).
--
-- An event adds to each cell `end (Σ each v)`, the sum over the values `v` it
-- keeps there (`HEP.Semantics.Written`). The syntax lists the sites that keep a
-- value for an output, the cuts above each and the loops around it, and the
-- number of cells. That decides how the sums are kept until the event ends:
--
--   * `direct`:   at most one value for each event, so no sum is kept;
--   * `carried`:  one cell, so its sums are carried as numbers;
--   * `scanned`:  few cells, so all are ended;
--   * `slotted`:  every value has a slot for its cell, and the cells in the slots
--                 are ended.
--
-- The slots are a static number, because a collection has at most `m` objects.
-- Every collection has the same bound here; it will come with the collection.
-- The number of values an event keeps is then bounded by the syntax
-- (`atMost`): bags of bounded size are a monad graded by (ℕ, 1, ·), with sums
-- that add the bounds, and `atMost` is the bound of an analysis. It holds of
-- the meaning by `HEP.Semantics.Bounded.kept-atMost`.
open import Data.Nat.Base using (ℕ; _+_; _*_; _≡ᵇ_; _≤ᵇ_)

module HEP.Backend.Accumulation (m : ℕ) where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; length; filterᵇ)
open import Data.Product.Base using (_,_)
open import Data.String.Base using (String)

open import HEP.DSL.Types
open import HEP.DSL.Expr using (litN; done; _≔_⨾_)
open import HEP.DSL.Analysis using (Analysis; empty; _∥_; module FreeAnalyses)
open import HEP.DSL.Dependence using (sameHist; pathsˡ)
open import HEP.DSL.Generators
open import HEP.DSL.Output using (Outputˢ; histᵒ; tallyᵒ; foldᵒ)
open import HEP.Backend.FillsOnce using (fillsOnceAt)

open FreeAnalyses using (leaf; act)

private variable
  Γ Δ : Schema

-- The three kinds of output, whose names are apart.
data Kindᵒ : Set where
  binsᵏ rowᵏ foldᵏ : Kindᵒ

kindᵒ : ∀ {ys} → Outputˢ ys → Kindᵒ
kindᵒ (histᵒ _) = binsᵏ
kindᵒ tallyᵒ    = rowᵏ
kindᵒ (foldᵒ _) = foldᵏ

sameKind : Kindᵒ → Kindᵒ → Bool
sameKind binsᵏ binsᵏ = true
sameKind rowᵏ  rowᵏ  = true
sameKind foldᵏ foldᵏ = true
sameKind _     _     = false

-- The values kept for outputs of the kind `k`, as fills: the same names, under
-- the same steps, with nothing said of the values. What is counted for fills
-- (`HEP.Backend.FillsOnce`) is then counted for these.
countedˡ : Kindᵒ → Leaf Γ → Analysis Γ
countedˡ k (observeᵍ n o _) =
  if sameKind (kindᵒ o) k then leaf (histᵍ n (axis 1 0 1) (litN 0)) else empty

counted : Kindᵒ → Analysis Γ → Analysis Γ
counted k empty     = empty
counted k (a ∥ b)   = counted k a ∥ counted k b
counted k (leaf l)  = countedˡ k l
counted k (act g a) = act g (counted k a)

-- Each event keeps at most one value for the output of kind `k` at path `h`.
-- Sound for written outputs: `HEP.Semantics.Bounded.kept-once`.
keepsOnce : Kindᵒ → String → Analysis Γ → Bool
keepsOnce k h a = fillsOnceAt h (counted k a)

-- How many rows a generator gives for one, at most.
boundᵍ : Gen Γ Δ → ℕ
boundᵍ g = rows (kindᵍ g)
  where
    rows : ∀ {Γ Δ} → Kind Γ Δ → ℕ
    rows (filters _) = 1
    rows maps        = 1
    rows repeats     = m

-- How many values an event keeps for the output at path `h`, at most.
atMost : String → String → Analysis Γ → ℕ
atMost h p empty     = 0
atMost h p (a ∥ b)   = atMost h p a + atMost h p b
atMost h p (leaf l)  = length (filterᵇ (λ q → sameHist q h) (pathsˡ p l))
atMost h p (act g a) = boundᵍ g * atMost h (belowᵍ p g) a

-- Up to this many cells, a kernel ends all of them. On `coarse` in `exe/Emit.agda`,
-- with 2, that is 15-40% faster than slots; with 20 cells it is slower.
few : ℕ
few = 4

data Way : Set where
  direct carried scanned slotted : Way

way : Kindᵒ → String → (cells : ℕ) → Analysis Γ → Way
way k h cells a =
  if keepsOnce k h a then direct else
  if cells ≡ᵇ 1 then carried else
  if cells ≤ᵇ few then scanned else slotted

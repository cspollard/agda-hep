{-# OPTIONS --without-K --safe #-}

-- The contract for the trial kernels (`docs/roadmap.md`), proved in
-- `HEP.MLIR.Trial.Correct`. `Correct` says that the lowered update of one event
-- adds, to each cell of each output computed at a point, what the specification
-- says for the event truncated to the maxima of the schema. The columns hold any
-- input (`HEP.MLIR.Input.Holds`), as for the kernels that `compile` prints.
--
-- `Checked` captures what `HEP.MLIR.Trial.Lower` relies on: every axis has at
-- least one bin, no two slots share a key `(kind, place, label)`, every leaf
-- maps to a slot with the exact same `Written` output, and every `paired`
-- output is in one of the two forms that `go paired` implements.
module HEP.MLIR.Trial.Statement where

open import Data.Nat.Base using (ℕ; _+_; _*_; _<_)
open import Data.Bool.Base using (Bool; true; false; not; _∧_; if_then_else_)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.List.Base using (List; []; _∷_; concatMap; length; upTo; zip)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃)
open import Data.Rational.Base using (ℚ; 0ℚ) renaming (_+_ to _+ℚ_; _*_ to _*ℚ_)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
open import Data.Unit.Base using (⊤)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; subst)
open import Relation.Nullary.Decidable.Core using (yes; no; does)

open import Syntax.Ty using (f64)

open import HEP.DSL.Types
open import HEP.DSL.Expr using (Exprs)
open import HEP.DSL.Analysis using (Analysis; _∥_; module FreeAnalyses)
open import HEP.DSL.Dependence using (sameHist)
open import HEP.DSL.Generators using (Gen; Leaf; belowᵍ; observeᵍ)
open import HEP.DSL.Output using (Outputˢ; Written; inputs; sums; keeps; cells; asWritten)
open import HEP.DSL.Point using (Point)
open import HEP.DSL.Variations using (universes)
open import HEP.Backend.Accumulation using (Kindᵒ; binsᵏ; rowᵏ; foldᵏ; kindᵒ; sameKind; Way; paired)
open import HEP.Backend.Plan using (planOf; planVars; nVarSlots)
open import HEP.Semantics.Bounded using (Binned)
open import HEP.Semantics.Output using (Record; keptʳ; at)
open import HEP.Semantics.Run using (of)
open import HEP.Semantics.Specification using (meaningEvent)
open import HEP.Semantics.Written using (output; size; endOf)
open import HEP.MLIR.Input using (Holds)
open import HEP.MLIR.Model using (Env)
open import HEP.MLIR.Trial.Lower
open import HEP.MLIR.Trial.Model using (sem) renaming (at to cell)

open FreeAnalyses using (leaf; act)

-- The values a record keeps for an output, whatever its kind. For each kind it
-- is `valuesAt`, `tickedAt` or `keptAt` of the specification.
keptBy : (o : Slot) → Record → List (ℚ × ORow (Slot.fields o))
keptBy o (keptʳ p n {zs} o′ y w) with zs ≟ᶠˢ Slot.fields o
... | no _     = []
... | yes refl = if sameKind (kindᵒ o′) (Slot.kind o) ∧ here′ (Slot.kind o) then (w , y) ∷ [] else []
  where
    here′ : Kindᵒ → Bool
    here′ rowᵏ = sameHist (at p) (Slot.place o) ∧ sameHist n (Slot.label o)
    here′ _    = sameHist (joinPath (at p) n) (Slot.label o)

-- The inputs of an output, among those of the run.
inputsFrom : (ℕ → ℚ) → ∀ fs → ℕ → ORow fs
inputsFrom θ []                k = []
inputsFrom θ ((_ , num) ∷ fs)  k = θ k ∷ inputsFrom θ fs (k + 1)
inputsFrom θ ((_ , bool) ∷ fs) k = not (does (θ k ℚP.≟ 0ℚ)) ∷ inputsFrom θ fs (k + 1)

-- What a `paired` output must satisfy for `Lower.keep` (`go paired`):
-- either a 1-sum output keeping `(Σy, (Σy)²)` (like `planeʷ`), or a 2-sum
-- output keeping `(Σy, (Σy)², Σm)` (like `histʷ`).
data PairedForm {ys} (W : Written ys) : Set where
  paired1 : ∀ {s k₁ k₂} (ps : sums W ≡ s ∷ []) (pk : keeps W ≡ k₁ ∷ k₂ ∷ [])
          → (∀ θ y → subst (λ ns → Vec ℚ (length ns)) pk
                       (endOf W θ (subst (λ ns → Vec ℚ (length ns)) (sym ps) (y ∷ [])))
                     ≡ y ∷ (y *ℚ y) ∷ [])
          → PairedForm W
  paired2 : ∀ {s₁ s₂ k₁ k₂ k₃} (ps : sums W ≡ s₁ ∷ s₂ ∷ []) (pk : keeps W ≡ k₁ ∷ k₂ ∷ k₃ ∷ [])
          → (∀ θ y m → subst (λ ns → Vec ℚ (length ns)) pk
                         (endOf W θ (subst (λ ns → Vec ℚ (length ns)) (sym ps) (y ∷ m ∷ [])))
                       ≡ y ∷ (y *ℚ y) ∷ m ∷ [])
          → PairedForm W

-- A leaf of `a` (possibly inside generators with schema `Δ`) reached at full
-- channel path `r` when starting from prefix `q` at the root of `a`.
data LeafAt : ∀ {Γ Δ} → String → String → Leaf Δ → Analysis Γ → Set where
  hereˡ  : ∀ {Γ q} {l : Leaf Γ} → LeafAt q q l (leaf l)
  leftˡ  : ∀ {Γ Δ q r} {l : Leaf Δ} {a b : Analysis Γ} → LeafAt q r l a → LeafAt q r l (a ∥ b)
  rightˡ : ∀ {Γ Δ q r} {l : Leaf Δ} {a b : Analysis Γ} → LeafAt q r l b → LeafAt q r l (a ∥ b)
  underˡ : ∀ {Γ Γ′ Δ q r} {l : Leaf Δ} (g : Gen Γ Γ′) {a : Analysis Γ′}
         → LeafAt (belowᵍ q g) r l a → LeafAt q r l (act g a)

-- What a slot matches, as a key `(kind, place, label)`.
slotKey : Slot → Kindᵒ × String × String
slotKey o = Slot.kind o , Slot.place o , Slot.label o

-- Distinct keys in a list of slots.
Distinct : List Slot → Set
Distinct []       = ⊤
Distinct (o ∷ os) = (∀ o′ → o′ ∈ os → slotKey o ≢ slotKey o′) × Distinct os

-- What `HEP.MLIR.Trial.Lower` relies on for `Correct`.
record Checked {Γ} (a : Analysis Γ) : Set where
  open Kernel a
  field
    -- Every axis of every output has at least one bin.
    binned   : ∀ {o} → o ∈ allSlots → Binned (cells (Slot.what o))
    -- No two slots share a key `(kind, place, label)`.
    distinct : Distinct allSlots
    -- Every leaf matches a slot in `allSlots` with the exact same `Written` output.
    leavesOk : ∀ {Δ q ys} (l : String) (o : Outputˢ ys) (es : Exprs Δ ys)
             → LeafAt "" q (observeᵍ l o es) a
             → ∃ λ s → s ∈ allSlots
                     × Slot.kind s ≡ kindᵒ o
                     × Slot.place s ≡ (if sameKind (kindᵒ o) rowᵏ then q else "")
                     × Slot.label s ≡ (if sameKind (kindᵒ o) rowᵏ then l else joinPath q l)
                     × ∃ λ (e : ys ≡ Slot.fields s) → subst Written e (asWritten o) ≡ Slot.what s
    -- Every output accumulated by `paired` has one of the two supported forms.
    pairedOk : ∀ {o} → o ∈ allSlots → Slot.how o ≡ paired → PairedForm (Slot.what o)

module _ {Γ} (a : Analysis Γ) where
  open Kernel a

  -- An analysis must have one written output to a name, on one type of values,
  -- and no axis without bins, as `HEP.Backend.Check` demands of histograms.
  Correct : (Checked : Set) → Set
  Correct Checked =
      Checked
    → ∀ env (input : ℕ → RawEvent Γ) θ → Holds env input
    → ∀ i out pcells pweights
    → let after = sem env θ update (i , (out , (pcells , pweights)))
          out′  = proj₁ after in
      -- Number `j` of cell `c` of the output `o`, at the point `u`.
      (∀ {v u} → (v , u) ∈ zip (upTo (nVarSlots (planOf a))) (universes (planVars (planOf a)))
       → ∀ {o} → o ∈ computed v u
       → ∀ c → c < size (cells (Slot.what o)) → ∀ (j : Fin (length (keeps (Slot.what o))))
       → let W = Slot.what o
             k = Slot.from o + v * Slot.span o + c * length (keeps W) + toℕ j in
         cell {Sizes.outs sizes} {f64} out′ k
         ≡ cell {Sizes.outs sizes} {f64} out k
           +ℚ lookup (of (output W (inputsFrom θ (inputs W) (Slot.θ₀ o)))
                         (concatMap (keptBy o) (meaningEvent u a (truncate (input i)))) c) j)

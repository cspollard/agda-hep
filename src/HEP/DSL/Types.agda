{-# OPTIONS --without-K --safe #-}

-- First-order DSL types and the static Data vs. MC distinction.
--
-- Finishes the unfinished stub in `src/Atlas/DataMC.hs` so Data pipelines
-- cannot accidentally carry MC-only concepts (scale factors, MC weights,
-- systematic variations, cross-section scaling).
module HEP.DSL.Types where

open import Data.Bool.Base using (Bool)
open import Data.Nat.Base using (ℕ)
open import Data.Product using (_×_)
open import Data.Sum.Base using (_⊎_)
open import Data.Unit.Base using (⊤)

-- Sample kind: Data vs. Monte Carlo.
data DataKind : Set where
  Data : DataKind
  MC   : DataKind

-- First-order DSL value types (no higher-order closures, direct MLIR mapping).
data Ty : Set where
  scalar : Ty           -- numeric scalar (e.g. f64 in MLIR, ℕ in exact proofs)
  bool   : Ty           -- predicate / mask (i1 in MLIR)
  unit   : Ty           -- trivial unit
  _⊗_    : Ty → Ty → Ty -- product (struct / tuple / SoA pair)
  _⊕_    : Ty → Ty → Ty -- coproduct (tagged union / select operand)

infixr 6 _⊗_
infixr 5 _⊕_

-- Standard interpretation of DSL types parameterized by numeric carrier `W`.
⟦_⟧ᵀ : Set → Ty → Set
⟦ W ⟧ᵀ scalar  = W
⟦ W ⟧ᵀ bool    = Bool
⟦ W ⟧ᵀ unit    = ⊤
⟦ W ⟧ᵀ (a ⊗ b) = ⟦ W ⟧ᵀ a × ⟦ W ⟧ᵀ b
⟦ W ⟧ᵀ (a ⊕ b) = ⟦ W ⟧ᵀ a ⊎ ⟦ W ⟧ᵀ b

-- A minimal columnar physics event record for examples and tests.
-- Parameterized by `W` (e.g. ℕ for exact algebraic tests, Float for demos).
record Event (W : Set) : Set where
  constructor mkEvent
  field
    weight   : W     -- generator / event weight (1 for Data)
    pt       : W     -- leading lepton / jet pT
    etaBin   : ℕ     -- discretized |eta| bin (0 = barrel, 1+ = endcap)
    nJets    : ℕ     -- jet multiplicity
    passTrig : Bool  -- trigger decision
    isBarrel : Bool  -- barrel vs. endcap flag

open Event public

{-# OPTIONS --without-K --safe #-}

-- Value types, column schemas, literals, histogram axes and events.
--
-- A `Schema` is a list of named, typed columns. Expressions (`HEP.DSL.Analysis`)
-- are indexed by the schema they read, and an `Event` is one row of it plus a
-- weight. The reference numeric model is exact rational arithmetic (`ℚ`);
-- compiled backends use IEEE `f64` and are only differentially tested.
module HEP.DSL.Types where

open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_; T)
open import Data.Integer.Base as ℤ using (+_)
open import Data.List.Base using (List; []; _∷_; replicate)
open import Data.Maybe.Base using (Maybe; just; nothing; is-just)
import Data.Nat.Base as ℕ
open ℕ using (ℕ)
open import Data.Nat.Properties as ℕP using (m^n≢0)
open import Data.Nat.Show using (show)
open import Data.Rational.Base using (ℚ; _/_; -_)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String; _++_; fromList; toList) renaming (length to lengthₛ)
import Data.String.Properties as StrP
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Relation.Nullary.Decidable.Core using (does; yes; no)

-- Sample kind: Data vs. Monte Carlo (not yet used to restrict the DSL).
data DataKind : Set where
  Data : DataKind
  MC   : DataKind

------------------------------------------------------------------------
-- Value types
------------------------------------------------------------------------

data BTy : Set where
  num  : BTy   -- numeric scalar (ℚ in the oracle, f64 in MLIR)
  bool : BTy   -- predicate / mask (i1 in MLIR)

⟦_⟧ᵀ : BTy → Set
⟦ num  ⟧ᵀ = ℚ
⟦ bool ⟧ᵀ = Bool

_≟ᵀ_ : (σ τ : BTy) → Maybe (σ ≡ τ)
num  ≟ᵀ num  = just refl
bool ≟ᵀ bool = just refl
_    ≟ᵀ _    = nothing

------------------------------------------------------------------------
-- Schemas and typed column references
------------------------------------------------------------------------

record Column : Set where
  constructor _∶_
  field
    colName : String
    colType : BTy

open Column public

infix 6 _∶_

Schema : Set
Schema = List Column

-- A reference to a column of type `τ` (de Bruijn style membership).
data Ref : Schema → BTy → Set where
  here  : ∀ {n τ Γ} → Ref ((n ∶ τ) ∷ Γ) τ
  there : ∀ {c τ Γ} → Ref Γ τ → Ref (c ∷ Γ) τ

refName : ∀ {Γ τ} → Ref Γ τ → String
refName (here {n}) = n
refName (there r)  = refName r

-- Find the column called `name` with type `τ` (the first column with that name
-- decides: a type mismatch there is a failure).
findRef : (name : String) (τ : BTy) (Γ : Schema) → Maybe (Ref Γ τ)
findRef name τ []            = nothing
findRef name τ ((n ∶ σ) ∷ Γ) with does (name StrP.≟ n) | σ ≟ᵀ τ
... | true  | just refl = just here
... | true  | nothing   = nothing
... | false | _         with findRef name τ Γ
...   | just r  = just (there r)
...   | nothing = nothing

-- Extract the value of a `Maybe` statically known to be `just`.
fromIsJust : ∀ {A : Set} (m : Maybe A) → T (is-just m) → A
fromIsJust (just x) _ = x

------------------------------------------------------------------------
-- Rows and events
------------------------------------------------------------------------

data Row : Schema → Set where
  []  : Row []
  _∷_ : ∀ {c Γ} → ⟦ colType c ⟧ᵀ → Row Γ → Row (c ∷ Γ)

infixr 5 _∷_

lookupRow : ∀ {Γ τ} → Row Γ → Ref Γ τ → ⟦ τ ⟧ᵀ
lookupRow (x ∷ _)  here      = x
lookupRow (_ ∷ xs) (there r) = lookupRow xs r

record Event (Γ : Schema) : Set where
  constructor mkEvent
  field
    weight : ℚ      -- generator / event weight (1 for Data)
    row    : Row Γ

open Event public

------------------------------------------------------------------------
-- Exact decimal literals
------------------------------------------------------------------------

-- `mkDec negative mantissa places` is `±mantissa × 10^(-places)`, so it has
-- both an exact `ℚ` value and an exact MLIR `f64` literal.
record Decimal : Set where
  constructor mkDec
  field
    negative : Bool
    mantissa : ℕ
    places   : ℕ

open Decimal public

natD : ℕ → Decimal
natD n = mkDec false n 0

-- `dec 95 2` is 0.95.
dec : ℕ → ℕ → Decimal
dec = mkDec false

negD : ℕ → ℕ → Decimal
negD = mkDec true

toℚ : Decimal → ℚ
toℚ (mkDec s m p) =
  let instance _ = m^n≢0 10 p
      x = (+ m) / (10 ℕ.^ p)
  in if s then - x else x

fromℕℚ : ℕ → ℚ
fromℕℚ n = (+ n) / 1

showDec : Decimal → String
showDec (mkDec s m p) = sign ++ body p
  where
    sign : String
    sign = if s then "-" else ""

    body : ℕ → String
    body ℕ.zero    = show m ++ ".0"
    body q@(ℕ.suc _) =
      let instance _ = m^n≢0 10 q
          whole = show (m ℕ./ (10 ℕ.^ q))
          frac  = show (m ℕ.% (10 ℕ.^ q))
          zeros = fromList (replicate (q ℕ.∸ lengthₛ frac) '0')
      in whole ++ "." ++ zeros ++ frac

------------------------------------------------------------------------
-- Histogram axes (uniform binning, under/overflow clamped to the edge bins)
------------------------------------------------------------------------

record Axis : Set where
  constructor mkAxis
  field
    nBins : ℕ
    axLo  : Decimal
    axHi  : Decimal

open Axis public

-- `axis n lo hi` for integer edges.
axis : ℕ → ℕ → ℕ → Axis
axis n lo hi = mkAxis n (natD lo) (natD hi)

sameAxis : Axis → Axis → Bool
sameAxis (mkAxis n l h) (mkAxis m l′ h′) =
  does (n ℕP.≟ m) ∧ does (toℚ l ℚP.≟ toℚ l′) ∧ does (toℚ h ℚP.≟ toℚ h′)

------------------------------------------------------------------------
-- Channel paths
------------------------------------------------------------------------

joinPath : String → String → String
joinPath "" name = name
joinPath p  name = p ++ "/" ++ name

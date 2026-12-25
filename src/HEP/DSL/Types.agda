{-# OPTIONS --without-K --safe #-}

-- Value types, column schemas, literals, histogram axes and events.
--
-- A `Schema` is a list of named, typed columns. Expressions (`HEP.DSL.Analysis`)
-- are indexed by the schema they read, and an `Event` is one row of it plus a
-- weight. The reference numeric model is exact rational arithmetic (`ℚ`);
-- compiled backends use IEEE `f64` and are only differentially tested.
module HEP.DSL.Types where

open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_; T)
open import Data.Empty using (⊥)
open import Data.Integer.Base as ℤ using (+_)
import Data.Integer.Properties as ℤP
import Data.Nat.Coprimality as Coprime
open import Data.Irrelevant using ([_])
open import Data.List.Base using (List; []; _∷_; replicate; length; take) renaming (_++_ to _++ˡ_)
open import Data.List.Properties using (≡-dec; length-take; take-all)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Product.Properties using () renaming (≡-dec to ×-≡-dec)
open import Data.Maybe.Base using (Maybe; just; nothing; is-just)
import Data.Nat.Base as ℕ
open ℕ using (ℕ)
open import Data.Nat.Properties as ℕP using (m^n≢0)
open import Data.Nat.Show using (show)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _/_; -_)
import Data.Rational.Properties as ℚP
open import Data.Refinement using (Refinement-syntax; value; _,_; value-injective)
open import Data.String.Base using (String; _++_; fromList; toList) renaming (length to lengthₛ)
import Data.String.Properties as StrP
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable.Core using (Dec; does; yes; no; recompute)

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

------------------------------------------------------------------------
-- Schemas and typed column references
------------------------------------------------------------------------

-- A field of the objects in a collection, e.g. a jet's `pt`.
Field : Set
Field = String × BTy

Fields : Set
Fields = List Field

-- A column holds one scalar per event, or a collection: at most `m` objects per
-- event, each with the same scalar fields. The maximum is part of the type, so
-- how much one event can make an analysis record is known from its syntax.
data CTy : Set where
  val  : BTy → CTy
  objs : (m : ℕ) → Fields → CTy

record Column : Set where
  constructor column
  field
    colName : String
    colType : CTy

open Column public

infix 6 _∶_
pattern _∶_ n τ = column n (val τ)

-- A collection column, e.g. `"jets" ∶* (("pt" , num) ∷ ("btag" , bool) ∷ []) atMost 20`.
-- Of an event of the input with more objects, the first 20 in the order of the
-- input are its jets (`truncate`).
infix 6 _∶*_atMost_
pattern _∶*_atMost_ n fs m = column n (objs m fs)

Schema : Set
Schema = List Column

-- The scalar columns of a schema.
scalars : Schema → Schema
scalars []                    = []
scalars (column n (val τ) ∷ Γ) = column n (val τ) ∷ scalars Γ
scalars (column _ (objs _ _) ∷ Γ) = scalars Γ

-- What an expression about one object reads: the object's fields, then the
-- event's scalar columns. A field hides an event column of the same name.
inner : Fields → Schema → Schema
inner []             Γ = scalars Γ
inner ((n , τ) ∷ fs) Γ = column n (val τ) ∷ inner fs Γ

-- Named values, as a schema: what the step of a `fold` reads.
vars : Fields → Schema
vars []       = []
vars (f ∷ fs) = column (proj₁ f) (val (proj₂ f)) ∷ vars fs

-- A reference to a column of type `c` (de Bruijn style membership).
data Ref : Schema → CTy → Set where
  here  : ∀ {n c Γ} → Ref (column n c ∷ Γ) c
  there : ∀ {d c Γ} → Ref Γ c → Ref (d ∷ Γ) c

refName : ∀ {Γ c} → Ref Γ c → String
refName (here {n}) = n
refName (there r)  = refName r

_≟ᵇᵗ_ : (σ τ : BTy) → Dec (σ ≡ τ)
num  ≟ᵇᵗ num  = yes refl
num  ≟ᵇᵗ bool = no λ ()
bool ≟ᵇᵗ num  = no λ ()
bool ≟ᵇᵗ bool = yes refl

_≟ᶠˢ_ : (fs gs : Fields) → Dec (fs ≡ gs)
_≟ᶠˢ_ = ≡-dec (×-≡-dec StrP._≟_ _≟ᵇᵗ_)

_≟ᶜ_ : (c d : CTy) → Dec (c ≡ d)
val σ   ≟ᶜ val τ   with σ ≟ᵇᵗ τ
... | yes refl = yes refl
... | no ¬p    = no λ { refl → ¬p refl }
objs m fs ≟ᶜ objs n gs with m ℕP.≟ n | fs ≟ᶠˢ gs
... | yes refl | yes refl = yes refl
... | no ¬p    | _        = no λ { refl → ¬p refl }
... | _        | no ¬p    = no λ { refl → ¬p refl }
val _    ≟ᶜ objs _ _ = no λ ()
objs _ _ ≟ᶜ val _    = no λ ()

_≟ˢ_ : (Γ Δ : Schema) → Dec (Γ ≡ Δ)
_≟ˢ_ = ≡-dec eqColumn
  where
    eqColumn : (c d : Column) → Dec (c ≡ d)
    eqColumn (column m c) (column n d) with m StrP.≟ n | c ≟ᶜ d
    ... | yes refl | yes refl = yes refl
    ... | no ¬p    | _        = no λ { refl → ¬p refl }
    ... | _        | no ¬p    = no λ { refl → ¬p refl }

-- Inside a `fold` there are no collections.
noColls : ∀ fs {Γ m gs} → Ref (inner fs Γ) (objs m gs) → ⊥

-- Find the column called `name` with type `c` (the first column with that name
-- decides: a type mismatch there is a failure).
findRef : (name : String) (c : CTy) (Γ : Schema) → Maybe (Ref Γ c)
findRef name c []                = nothing
findRef name c (column n d ∷ Γ) with does (name StrP.≟ n) | d ≟ᶜ c
... | true  | yes refl = just here
... | true  | no _     = nothing
... | false | _        with findRef name c Γ
...   | just r  = just (there r)
...   | nothing = nothing

-- A collection of `Γ`, whatever its maximum and its fields.
record SomeColl (Γ : Schema) : Set where
  eta-equality
  constructor someColl
  field
    {most}   : ℕ
    {fields} : Fields
    collRef  : Ref Γ (objs most fields)

open SomeColl public

-- The collection called `name`.
findColl : (name : String) (Γ : Schema) → Maybe (SomeColl Γ)
findColl name []               = nothing
findColl name (column n d ∷ Γ) with does (name StrP.≟ n) | d
... | true  | objs _ _ = just (someColl here)
... | true  | val _    = nothing
... | false | _        with findColl name Γ
...   | just (someColl r) = just (someColl (there r))
...   | nothing           = nothing

-- Extract the value of a `Maybe` statically known to be `just`.
fromIsJust : ∀ {A : Set} (m : Maybe A) → T (is-just m) → A
fromIsJust (just x) _ = x

------------------------------------------------------------------------
-- Objects, rows and events
------------------------------------------------------------------------

-- One object of a collection.
data ORow : Fields → Set where
  []  : ORow []
  _∷_ : ∀ {f fs} → ⟦ proj₂ f ⟧ᵀ → ORow fs → ORow (f ∷ fs)

-- The lists of at most `m` elements. That the length fits is irrelevant, so two
-- of them are equal if the lists are (`value-injective`).
AtMost : ℕ → Set → Set
AtMost m A = [ xs ∈ List A ∣ length xs ℕ.≤ m ]

-- The first `m` elements.
firsts : ∀ {A : Set} m → List A → AtMost m A
firsts m xs = take m xs , [ subst (ℕ._≤ m) (sym (length-take m xs)) (ℕP.m⊓n≤m m (length xs)) ]

length-≤ : ∀ {A : Set} {m} (xs : AtMost m A) → length (value xs) ℕ.≤ m
length-≤ {m = m} (xs , [ p ]) = recompute (length xs ℕP.≤? m) p

-- A list of at most `m` is one of at most `n`, for `n ≥ m`.
loosen : ∀ {A : Set} {m n} → .(m ℕ.≤ n) → AtMost m A → AtMost n A
loosen m≤n (xs , [ p ]) = xs , [ ℕP.≤-trans p m≤n ]

⟦_⟧ᶜ : CTy → Set
⟦ val τ     ⟧ᶜ = ⟦ τ ⟧ᵀ
⟦ objs m fs ⟧ᶜ = AtMost m (ORow fs)

data Row : Schema → Set where
  []  : Row []
  _∷_ : ∀ {c Γ} → ⟦ colType c ⟧ᶜ → Row Γ → Row (c ∷ Γ)

infixr 5 _∷_

lookupRow : ∀ {Γ c} → Row Γ → Ref Γ c → ⟦ c ⟧ᶜ
lookupRow (x ∷ _)  here      = x
lookupRow (_ ∷ xs) (there r) = lookupRow xs r

-- The objects of a collection.
objects : ∀ {Γ m fs} → Row Γ → Ref Γ (objs m fs) → List (ORow fs)
objects r c = value (lookupRow r c)

objects-≤ : ∀ {Γ m fs} (r : Row Γ) (c : Ref Γ (objs m fs)) → length (objects r c) ℕ.≤ m
objects-≤ r c = length-≤ (lookupRow r c)

scalarRow : ∀ Γ → Row Γ → Row (scalars Γ)
scalarRow []                      []       = []
scalarRow (column n (val τ) ∷ Γ)  (x ∷ r)  = x ∷ scalarRow Γ r
scalarRow (column _ (objs _ _) ∷ Γ) (_ ∷ r)  = scalarRow Γ r

innerRow : ∀ {fs Γ} → ORow fs → Row Γ → Row (inner fs Γ)
innerRow {[]}           {Γ} []      r = scalarRow Γ r
innerRow {(n , τ) ∷ fs}     (x ∷ o) r = x ∷ innerRow o r

noColls []             {Γ} r        = scalarsOnly Γ r
  where
    scalarsOnly : ∀ Γ {m gs} → Ref (scalars Γ) (objs m gs) → ⊥
    scalarsOnly (column n (val τ) ∷ Γ) (there r) = scalarsOnly Γ r
    scalarsOnly (column _ (objs _ _) ∷ Γ) r      = scalarsOnly Γ r
noColls ((n , τ) ∷ fs)     (there r) = noColls fs r

noCollsV : ∀ fs {m gs} → Ref (vars fs) (objs m gs) → ⊥
noCollsV (_ ∷ fs) (there r) = noCollsV fs r

-- What the step of a fold reads: the state, then the object's items.
asRow : ∀ {fs} → ORow fs → Row (vars fs)
asRow {[]}    []      = []
asRow {_ ∷ _} (x ∷ o) = x ∷ asRow o

stepRow : ∀ {st it} → ORow st → ORow it → Row (vars (st ++ˡ it))
stepRow {[]}    []      o = asRow o
stepRow {_ ∷ _} (x ∷ s) o = x ∷ stepRow s o

-- Values computed once per event, ahead of the event's columns: what the body
-- of an `each` reads besides its object.
bindRow : ∀ {vs Γ} → ORow vs → Row Γ → Row (vars vs ++ˡ Γ)
bindRow {[]}    []      r = r
bindRow {_ ∷ _} (x ∷ o) r = x ∷ bindRow o r

-- A reference past bound values, which still reads what it read.
past : ∀ {c Γ} vs → Ref Γ c → Ref (vars vs ++ˡ Γ) c
past []       x = x
past (_ ∷ vs) x = there (past vs x)

lookup-past : ∀ {c Γ} vs (w : ORow vs) (r : Row Γ) (x : Ref Γ c)
            → lookupRow (bindRow w r) (past vs x) ≡ lookupRow r x
lookup-past []       []      r x = refl
lookup-past (_ ∷ vs) (_ ∷ w) r x = lookup-past vs w r x

objects-past : ∀ {Γ m fs} vs (w : ORow vs) (r : Row Γ) (c : Ref Γ (objs m fs))
             → objects (bindRow w r) (past vs c) ≡ objects r c
objects-past vs w r c = cong value (lookup-past vs w r c)

-- Where a reference into the schema of such a body reads from: a field of the
-- object, one of the bound values, or an event column (by name).
innerCase : ∀ {X : Set} fs vs {Γ τ} → Ref (inner fs (vars vs ++ˡ Γ)) (val τ)
          → (object : String → X) (bound : Ref (vars vs) (val τ) → X)
            (event : String → X) → X
innerCase []       []       r         object bound event = event (refName r)
innerCase []       (_ ∷ vs) here      object bound event = bound here
innerCase []       (_ ∷ vs) (there r) object bound event =
  innerCase [] vs r object (λ b → bound (there b)) event
innerCase ((n , _) ∷ fs) vs here      object bound event = object n
innerCase (_ ∷ fs) vs       (there r) object bound event = innerCase fs vs r object bound event

-- Does a reference into `inner fs Γ` read the object rather than the event?
ofObject : ∀ fs {Γ c} → Ref (inner fs Γ) c → Bool
ofObject []       _         = false
ofObject (_ ∷ fs) here      = true
ofObject (_ ∷ fs) (there r) = ofObject fs r

record Event (Γ : Schema) : Set where
  constructor mkEvent
  field
    weight : ℚ      -- generator / event weight (1 for Data)
    row    : Row Γ

open Event public

------------------------------------------------------------------------
-- The input, and what is read of it
------------------------------------------------------------------------

-- A row as the input has it: with any number of objects in a collection.
⟦_⟧ʳ : CTy → Set
⟦ val τ     ⟧ʳ = ⟦ τ ⟧ᵀ
⟦ objs _ fs ⟧ʳ = List (ORow fs)

data RawRow : Schema → Set where
  []  : RawRow []
  _∷_ : ∀ {c Γ} → ⟦ colType c ⟧ʳ → RawRow Γ → RawRow (c ∷ Γ)

lookupRaw : ∀ {Γ c} → RawRow Γ → Ref Γ c → ⟦ c ⟧ʳ
lookupRaw (x ∷ _)  here      = x
lookupRaw (_ ∷ xs) (there r) = lookupRaw xs r

record RawEvent (Γ : Schema) : Set where
  constructor mkRaw
  field
    weightʳ : ℚ
    rowʳ    : RawRow Γ

open RawEvent public

-- The row that is read: the first `m` objects of each collection, `m` its
-- maximum, in the order of the input. This is done once, before anything else, so
-- what an analysis means on an event of the input is its meaning on this row.
-- In particular a selection of a collection selects among these objects: a good
-- jet that comes after the first `m` jets is not found.
truncateRow : ∀ {Γ} → RawRow Γ → Row Γ
truncateRow {[]}                       []       = []
truncateRow {column _ (val _) ∷ _}     (x ∷ r)  = x ∷ truncateRow r
truncateRow {column _ (objs m _) ∷ _}  (os ∷ r) = firsts m os ∷ truncateRow r

truncate : ∀ {Γ} → RawEvent Γ → Event Γ
truncate e = mkEvent (weightʳ e) (truncateRow (rowʳ e))

truncate-val : ∀ {Γ τ} (r : RawRow Γ) (x : Ref Γ (val τ))
             → lookupRow (truncateRow r) x ≡ lookupRaw r x
truncate-val {column _ (val _) ∷ _}    (_ ∷ _) here      = refl
truncate-val {column _ (val _) ∷ _}    (_ ∷ r) (there x) = truncate-val r x
truncate-val {column _ (objs _ _) ∷ _} (_ ∷ r) (there x) = truncate-val r x

truncate-objs : ∀ {Γ m fs} (r : RawRow Γ) (c : Ref Γ (objs m fs))
              → objects (truncateRow r) c ≡ take m (lookupRaw r c)
truncate-objs {column _ (objs _ _) ∷ _} (_ ∷ _) here      = refl
truncate-objs {column _ (objs _ _) ∷ _} (_ ∷ r) (there c) = truncate-objs r c
truncate-objs {column _ (val _) ∷ _}    (_ ∷ r) (there c) = truncate-objs r c

-- A row as an input. Reading it gives it back, so every event is one that is read.
rawRow : ∀ {Γ} → Row Γ → RawRow Γ
rawRow {[]}                      []       = []
rawRow {column _ (val _) ∷ _}    (x ∷ r)  = x ∷ rawRow r
rawRow {column _ (objs _ _) ∷ _} (os ∷ r) = value os ∷ rawRow r

raw : ∀ {Γ} → Event Γ → RawEvent Γ
raw e = mkRaw (weight e) (rawRow (row e))

truncate-raw : ∀ {Γ} (r : Row Γ) → truncateRow (rawRow r) ≡ r
truncate-raw {[]}                      []       = refl
truncate-raw {column _ (val _) ∷ _}    (x ∷ r)  = cong (x ∷_) (truncate-raw r)
truncate-raw {column _ (objs m _) ∷ _} (os ∷ r) =
  cong₂ _∷_ (value-injective (take-all m (value os) (length-≤ os))) (truncate-raw r)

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

fromℕℚ-suc : ∀ n → fromℕℚ (ℕ.suc n) ≡ 1ℚ + fromℕℚ n
fromℕℚ-suc n = trans
  (cong (λ z → (+ 1 ℤ.+ z) / 1) (sym (ℤP.*-identityʳ (+ n))))
  (cong (_+_ 1ℚ) (sym (ℚP.normalize-coprime (Coprime.sym (Coprime.1-coprimeTo n)))))

fromℕℚ-+ : ∀ m n → fromℕℚ (m ℕ.+ n) ≡ fromℕℚ m + fromℕℚ n
fromℕℚ-+ ℕ.zero    n = sym (ℚP.+-identityˡ _)
fromℕℚ-+ (ℕ.suc m) n =
  trans (fromℕℚ-suc (m ℕ.+ n))
    (trans (cong (_+_ 1ℚ) (fromℕℚ-+ m n))
      (trans (sym (ℚP.+-assoc 1ℚ (fromℕℚ m) (fromℕℚ n)))
             (cong (_+ fromℕℚ n) (sym (fromℕℚ-suc m)))))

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

{-# OPTIONS --without-K --safe #-}

-- What has to hold of an analysis before it is compiled. `check` lists every
-- reason it does not; `HEP.MLIR.Compile` emits nothing unless the list is empty.
module HEP.Backend.Check where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; if_then_else_)
open import Data.Bool.ListAction using (all; any)
open import Data.Char.Base using (Char; toℕ)
open import Data.List.Base
  using (fromMaybe; List; []; _∷_; _++_; map; concatMap; filterᵇ; deduplicate; deduplicateᵇ)
open import Data.Nat.Base using (zero; suc; _≤ᵇ_; _≡ᵇ_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; uncurry)
open import Data.Product.Properties using (≡-dec)
open import Data.String.Base using (String; toList) renaming (_++_ to _++ˢ_)
import Data.String.Properties as StrP
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Nullary.Decidable.Core using (does)
import Data.List.Membership.DecPropositional as Membership

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Sites using (cutSites)
open import HEP.DSL.Sites public using (_≟ᵏ_)
open import HEP.Backend.Static using (reapplied; clashes)
open import HEP.Core.Program using (histSites)
open import HEP.Core.Elaborate using (elaborate)
open import HEP.DSL.Generators using (pathᵍ; belowᵍ; histNameˡ; writtenNameˡ)

open FreeAnalyses using (leaf; act)

data Problem : Set where
  duplicateSF   : (slot : String) → Problem      -- applied inside itself
  histogramClash : (path : String) → Problem   -- one path, two axes
  emptyAxis     : (path : String) → Problem    -- no bins
  slashInLabel  : (label : String) → Problem   -- paths would be ambiguous
  badName       : (name : String) → Problem    -- column, collection or field
  repeatedName  : (name : String) → Problem
  badKernelName : (name : String) → Problem
  emptyBatch    : Problem
  repeatedRow   : (path name : String) → Problem   -- two cutflow rows
  notLowered    : (path : String) → Problem    -- a written output

showProblem : Problem → String
showProblem (duplicateSF k)    = "scale factor " ++ˢ k ++ˢ " is applied inside itself"
showProblem (histogramClash h) = "histogram " ++ˢ h ++ˢ " is declared with two different axes"
showProblem (emptyAxis h)      = "histogram " ++ˢ h ++ˢ " has no bins"
showProblem (slashInLabel l)   = "channel or histogram name contains '/': " ++ˢ l
showProblem (badName n)        =
  "column, collection or field name is not made of ASCII letters, digits and '_': \""
    ++ˢ n ++ˢ "\""
showProblem (repeatedName n)   = "name used twice in one schema or collection: " ++ˢ n
showProblem (badKernelName n)  = "not a valid kernel name: \"" ++ˢ n ++ˢ "\""
showProblem emptyBatch         = "the batch size is zero"
showProblem (repeatedRow p n)  =
  "cutflow row name used twice in channel \"" ++ˢ p ++ˢ "\": " ++ˢ n
showProblem (notLowered h)     = "kernels cannot compute the written output " ++ˢ h ++ˢ " yet"

------------------------------------------------------------------------
-- Names
------------------------------------------------------------------------

private
  within : Char → Char → Char → Bool
  within lo hi c = (toℕ lo ≤ᵇ toℕ c) ∧ (toℕ c ≤ᵇ toℕ hi)

  letter digit identChar : Char → Bool
  letter c    = within 'a' 'z' c ∨ within 'A' 'Z' c ∨ (toℕ c ≡ᵇ toℕ '_')
  digit c     = within '0' '9' c
  identChar c = letter c ∨ digit c

-- A name that can be part of an MLIR value name. No '.', which separates a
-- collection from its field.
validName : String → Bool
validName s with toList s
... | []       = false
... | c ∷ cs   = all identChar (c ∷ cs)

-- A name that can be a function's, in MLIR and in C.
validKernelName : String → Bool
validKernelName s with toList s
... | []     = false
... | c ∷ cs = letter c ∧ all identChar cs

-- Elements that occur again later in the list. If there are none, the list is
-- `Unique` (`HEP.Backend.CheckProofs.unrepeated`).
repeated : {A : Set} → DecidableEquality A → List A → List A
repeated _≟_ []       = []
repeated _≟_ (x ∷ xs) =
  if does (x ∈? xs) then x ∷ repeated _≟_ xs else repeated _≟_ xs
  where open Membership _≟_ using (_∈?_)

private
  nameProblems : List String → List Problem
  nameProblems ns =
    map badName (filterᵇ (λ n → if validName n then false else true) ns)
      ++ map repeatedName (repeated StrP._≟_ ns)

fieldProblems : Schema → List Problem
fieldProblems []                        = []
fieldProblems (column _ (val _) ∷ Γ)    = fieldProblems Γ
fieldProblems (column _ (objs fs) ∷ Γ)  =
  nameProblems (map proj₁ fs) ++ fieldProblems Γ

schemaProblems : Schema → List Problem
schemaProblems Γ = nameProblems (map colName Γ) ++ fieldProblems Γ

------------------------------------------------------------------------
-- Labels and axes
------------------------------------------------------------------------

-- The channel, histogram and written output names, which are joined with '/' into paths.
labels : ∀ {Γ} → Analysis Γ → List String
labels empty     = []
labels (a ∥ b)   = labels a ++ labels b
labels (leaf l)  = fromMaybe (histNameˡ l) ++ fromMaybe (writtenNameˡ l)
labels (act g a) = pathᵍ g ++ labels a

private
  hasSlash : String → Bool
  hasSlash s = any (λ c → toℕ c ≡ᵇ toℕ '/') (toList s)

noBins : List (String × Axis) → List String
noBins []                             = []
noBins ((h , mkAxis zero _ _) ∷ ss)    = h ∷ noBins ss
noBins ((_ , mkAxis (suc _) _ _) ∷ ss) = noBins ss

-- The paths of the values kept for written outputs, which the core has no
-- accumulation for (`HEP.Core.Elaborate`).
unlowered : ∀ {Γ} → String → Analysis Γ → List String
unlowered p empty     = []
unlowered p (a ∥ b)   = unlowered p a ++ unlowered p b
unlowered p (leaf l)  = map (joinPath p) (fromMaybe (writtenNameˡ l))
unlowered p (act g a) = unlowered (belowᵍ p g) a

------------------------------------------------------------------------
-- Everything
------------------------------------------------------------------------

private
  distinct : List String → List String
  distinct = deduplicateᵇ (λ x y → does (x StrP.≟ y))

labelProblems sfProblems clashProblems axisProblems rowProblems outputProblems
  : ∀ {Γ} → Analysis Γ → List Problem
labelProblems a = map slashInLabel (distinct (filterᵇ hasSlash (labels a)))
sfProblems a    = map duplicateSF (distinct (reapplied [] a))
clashProblems a = map histogramClash (distinct (clashes (histSites (elaborate a))))
axisProblems a  = map emptyAxis (distinct (noBins (histSites (elaborate a))))
rowProblems a   =
  map (uncurry repeatedRow) (deduplicate _≟ᵏ_ (repeated _≟ᵏ_ (cutSites "" a)))
outputProblems a = map notLowered (unlowered "" a)

check : ∀ {Γ} → Analysis Γ → List Problem
check {Γ} a =
  schemaProblems Γ ++ labelProblems a ++ sfProblems a ++ clashProblems a
    ++ axisProblems a ++ rowProblems a ++ outputProblems a

{-# OPTIONS --without-K --safe #-}

-- What has to hold of an analysis before it is compiled. `check` lists every
-- reason it does not; `HEP.MLIR.Compile` emits nothing unless the list is empty.
module HEP.Backend.Check where

open import Data.Bool.Base using (Bool; true; false; not; _∧_; _∨_; if_then_else_)
open import Data.Bool.ListAction using (all; any)
open import Data.Char.Base using (Char; toℕ)
open import Data.List.Base
  using (fromMaybe; List; []; _∷_; _++_; map; concatMap; filterᵇ; deduplicate; deduplicateᵇ)
open import Data.Maybe.Base using (is-nothing)
open import Data.Nat.Base using (zero; suc; _≤ᵇ_; _≡ᵇ_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; uncurry)
open import Data.Product.Properties using (≡-dec)
open import Data.String.Base using (String; toList) renaming (_++_ to _++ˢ_)
import Data.String.Properties as StrP
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Nullary.Decidable.Core using (does; yes; no)
import Data.List.Membership.DecPropositional as Membership

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Output
open import HEP.DSL.Equality using (_≟ᴬ_; _≟ʷ_)
open import HEP.DSL.Sites using (cutSites)
open import HEP.DSL.Sites public using (_≟ᵏ_)
open import HEP.Backend.Accumulation using (Kindᵒ; foldᵏ; Way; paired; way)
open import HEP.Backend.Static using (reapplied; clashes)
open import HEP.Core.Program using (histSites)
open import HEP.Core.Elaborate using (elaborate)
open import HEP.DSL.Generators using (pathᵍ; belowᵍ; histNameˡ; writtenNameˡ; observeᵍ)
open import HEP.Semantics.Written using (size)

open FreeAnalyses using (leaf; act)

data Problem : Set where
  duplicateSF   : (slot : String) → Problem      -- applied inside itself
  histogramClash : (path : String) → Problem   -- one path, two axes
  emptyAxis     : (path : String) → Problem    -- no bins
  slashInLabel  : (label : String) → Problem   -- paths would be ambiguous
  badName       : (name : String) → Problem    -- column, collection or field
  repeatedName  : (name : String) → Problem
  badKernelName : (name : String) → Problem
  repeatedRow       : (path name : String) → Problem   -- two cutflow rows
  writtenClash      : (path : String) → Problem        -- one path, two written outputs
  unsupportedPaired : (path : String) → Problem        -- paired written output not in paired form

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
showProblem (repeatedRow p n)  =
  "cutflow row name used twice in channel \"" ++ˢ p ++ˢ "\": " ++ˢ n
showProblem (writtenClash h)   =
  "written output " ++ˢ h ++ˢ " is declared in two different ways"
showProblem (unsupportedPaired h) =
  "written output " ++ˢ h ++ˢ " is filled more than once per event and its `end` is not a supported paired form"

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
fieldProblems (column _ (objs _ fs) ∷ Γ)  =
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

------------------------------------------------------------------------
-- Written outputs (`foldᵒ`)
------------------------------------------------------------------------

record WrittenSite : Set where
  constructor mkWrittenSite
  field
    {wsFields} : Fields
    wsPath     : String
    wsOut      : Written wsFields

open WrittenSite public

writtenSites : ∀ {Γ} → String → Analysis Γ → List WrittenSite
writtenSites p empty     = []
writtenSites p (a ∥ b)   = writtenSites p a ++ writtenSites p b
writtenSites p (leaf (observeᵍ n (foldᵒ W) _)) = mkWrittenSite (joinPath p n) W ∷ []
writtenSites p (leaf _)  = []
writtenSites p (act g a) = writtenSites (belowᵍ p g) a

binnedᶜ : ∀ {ys} → Cells ys → Bool
binnedᶜ inOne                    = true
binnedᶜ (inBins (mkAxis zero _ _) _)    = false
binnedᶜ (inBins (mkAxis (suc _) _ _) _) = true
binnedᶜ (c ×ᶜ d)                 = binnedᶜ c ∧ binnedᶜ d

emptyWritten : List WrittenSite → List String
emptyWritten [] = []
emptyWritten (mkWrittenSite h W ∷ ss) =
  if binnedᶜ (cells W) then emptyWritten ss else h ∷ emptyWritten ss

writtenClashWith : WrittenSite → List WrittenSite → Bool
writtenClashWith _ [] = false
writtenClashWith s@(mkWrittenSite h W) (mkWrittenSite h′ W′ ∷ ss) with h StrP.≟ h′
... | yes _ = is-nothing (W ≟ʷ W′) ∨ writtenClashWith s ss
... | no  _ = writtenClashWith s ss

writtenClashes : List WrittenSite → List String
writtenClashes [] = []
writtenClashes (s ∷ ss) =
  if writtenClashWith s ss then wsPath s ∷ writtenClashes ss else writtenClashes ss

-- Does `W` have one of the two supported paired `end` forms:
-- 1-sum `(y, y²)` or 2-sum `(y, y², m)`?
isPairedForm : ∀ {ys} → Written ys → Bool
isPairedForm (written {sums = _ ∷ []} {keeps = _ ∷ _ ∷ []} _ _
               (_ ≔ col here ⨾ _ ≔ mul (col here) (col here) ⨾ done)) = true
isPairedForm (written {sums = _ ∷ _ ∷ []} {keeps = _ ∷ _ ∷ _ ∷ []} _ _
               (_ ≔ col here ⨾ _ ≔ mul (col here) (col here) ⨾ _ ≔ col (there here) ⨾ done)) = true
isPairedForm _ = false

isPairedʷ : Way → Bool
isPairedʷ paired = true
isPairedʷ _      = false

badPaired : ∀ {Γ} → Analysis Γ → List WrittenSite → List String
badPaired _ [] = []
badPaired a (mkWrittenSite h W ∷ ss) =
  if isPairedʷ (way foldᵏ h (size (cells W)) a) ∧ not (isPairedForm W)
  then h ∷ badPaired a ss
  else badPaired a ss

------------------------------------------------------------------------
-- Everything
------------------------------------------------------------------------

private
  distinct : List String → List String
  distinct = deduplicateᵇ (λ x y → does (x StrP.≟ y))

histClashWith : (String × Axis) → List (String × Axis) → Bool
histClashWith _ [] = false
histClashWith h@(k , x) ((nm , y) ∷ xs) with k StrP.≟ nm
... | yes _ = is-nothing (x ≟ᴬ y) ∨ histClashWith h xs
... | no  _ = histClashWith h xs

histClashes : List (String × Axis) → List String
histClashes []       = []
histClashes (h ∷ hs) =
  if histClashWith h hs then proj₁ h ∷ histClashes hs else histClashes hs

labelProblems sfProblems clashProblems axisProblems rowProblems
  writtenClashProblems pairedProblems
  : ∀ {Γ} → Analysis Γ → List Problem
labelProblems a = map slashInLabel (distinct (filterᵇ hasSlash (labels a)))
sfProblems a    = map duplicateSF (distinct (reapplied [] a))
clashProblems a = map histogramClash (distinct (histClashes (histSites (elaborate a))))
axisProblems a  = map emptyAxis (distinct (noBins (histSites (elaborate a))
                                           ++ emptyWritten (writtenSites "" a)))
rowProblems a   =
  map (uncurry repeatedRow) (deduplicate _≟ᵏ_ (repeated _≟ᵏ_ (cutSites "" a)))
writtenClashProblems a =
  map writtenClash (distinct (writtenClashes (writtenSites "" a)))
pairedProblems a =
  map unsupportedPaired (distinct (badPaired a (writtenSites "" a)))

check : ∀ {Γ} → Analysis Γ → List Problem
check {Γ} a =
  schemaProblems Γ ++ labelProblems a ++ sfProblems a ++ clashProblems a
    ++ axisProblems a ++ rowProblems a ++ writtenClashProblems a ++ pairedProblems a

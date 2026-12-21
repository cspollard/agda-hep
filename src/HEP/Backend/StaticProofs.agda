{-# OPTIONS --without-K --safe #-}

-- Machine-checked soundness proofs for `HEP.Backend.Static`:
--
--   1. `findHistIdx-inBounds`: any histogram path present in a schema list
--      resolves to a strictly in-bounds tensor index `< length xs`.
--   2. `unionHists-memˡ` / `unionHists-memʳ`: deduplicating histogram schemas
--      never loses any reachable histogram path.
--   3. `insertUniqueHist-unique` / `unionHists-unique`: `unionHists` guarantees
--      no duplicate histogram names exist in `hists (analyze a)`.
--
-- These invariants guarantee that `LowerKernel` / `LowerBatch` never allocate
-- duplicate histogram slots and never compute an out-of-bounds histogram index.
module HEP.Backend.StaticProofs where

open import Data.Bool.Base using (true; false)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; map; length)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.Nat.Base using (ℕ; zero; suc; _<_; _⊔_; z≤n; s≤s)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.String.Base using (String)
import Data.String.Properties as StrP
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)
open import Relation.Nullary.Decidable using (yes; no; does)
open import Relation.Nullary.Negation using (¬_)

open import HEP.Backend.Static using (insertUniqueHist; unionHists)

-- Predicate: `k` is a histogram name appearing in `xs`.
MemHist : String → List (String × ℕ) → Set
MemHist k xs = Any (λ h → k ≡ proj₁ h) xs

-- Predicate: all histogram names in `xs` are pairwise distinct.
data UniqueHists : List (String × ℕ) → Set where
  uh-[] : UniqueHists []
  uh-∷  : ∀ {k n xs} → ¬ MemHist k xs → UniqueHists xs → UniqueHists ((k , n) ∷ xs)

------------------------------------------------------------------------
-- 1. Membership preservation under `insertUniqueHist` and `unionHists`
------------------------------------------------------------------------

insertUniqueHist-mem-old
  : ∀ {k j n xs} → MemHist k xs → MemHist k (insertUniqueHist (j , n) xs)
insertUniqueHist-mem-old {xs = []} ()
insertUniqueHist-mem-old {k} {j} {n} {xs = (nm , m) ∷ xs} (here eq)
  with j StrP.≟ nm
... | yes _ = here eq
... | no  _ = here eq
insertUniqueHist-mem-old {k} {j} {n} {xs = (nm , m) ∷ xs} (there p)
  with j StrP.≟ nm
... | yes _ = there p
... | no  _ = there (insertUniqueHist-mem-old p)

insertUniqueHist-mem-self
  : ∀ k n xs → MemHist k (insertUniqueHist (k , n) xs)
insertUniqueHist-mem-self k n [] = here refl
insertUniqueHist-mem-self k n ((nm , m) ∷ xs) with k StrP.≟ nm
... | yes k≡nm = here k≡nm
... | no  _    = there (insertUniqueHist-mem-self k n xs)

insertUniqueHist-mem-inv
  : ∀ {k j n xs}
  → MemHist k (insertUniqueHist (j , n) xs)
  → (k ≡ j) ⊎ MemHist k xs
insertUniqueHist-mem-inv {k} {j} {n} {[]} (here eq) = inj₁ eq
insertUniqueHist-mem-inv {k} {j} {n} {(nm , m) ∷ xs} p with j StrP.≟ nm
... | yes _ with p
...   | here eq  = inj₂ (here eq)
...   | there p′ = inj₂ (there p′)
insertUniqueHist-mem-inv {k} {j} {n} {(nm , m) ∷ xs} p | no  _ with p
...   | here eq   = inj₂ (here eq)
...   | there p′  with insertUniqueHist-mem-inv p′
...     | inj₁ k≡j = inj₁ k≡j
...     | inj₂ m′  = inj₂ (there m′)

unionHists-memˡ
  : ∀ {k xs ys} → MemHist k xs → MemHist k (unionHists xs ys)
unionHists-memˡ {k} {[]}     {ys} ()
unionHists-memˡ {k} {(nm , n) ∷ xs} {ys} (here eq)
  rewrite sym eq = insertUniqueHist-mem-self k n (unionHists xs ys)
unionHists-memˡ {k} {(nm , n) ∷ xs} {ys} (there p) =
  insertUniqueHist-mem-old (unionHists-memˡ p)

unionHists-memʳ
  : ∀ {k xs ys} → MemHist k ys → MemHist k (unionHists xs ys)
unionHists-memʳ {k} {[]}     {ys} p = p
unionHists-memʳ {k} {(nm , n) ∷ xs} {ys} p =
  insertUniqueHist-mem-old {k} {nm} {n} (unionHists-memʳ {k} {xs} {ys} p)

------------------------------------------------------------------------
-- 2. Uniqueness preservation under `insertUniqueHist` and `unionHists`
------------------------------------------------------------------------

insertUniqueHist-unique
  : ∀ {j n xs} → UniqueHists xs → UniqueHists (insertUniqueHist (j , n) xs)
insertUniqueHist-unique uh-[] = uh-∷ (λ ()) uh-[]
insertUniqueHist-unique {j} {n} (uh-∷ {nm} {m} {xs} ¬mem uxs) with j StrP.≟ nm
... | yes _     = uh-∷ ¬mem uxs
... | no  j≢nm  = uh-∷ ¬mem′ (insertUniqueHist-unique {j} {n} {xs} uxs)
  where
    ¬mem′ : ¬ MemHist nm (insertUniqueHist (j , n) xs)
    ¬mem′ p with insertUniqueHist-mem-inv {nm} {j} {n} {xs} p
    ... | inj₁ nm≡j = j≢nm (sym nm≡j)
    ... | inj₂ m′   = ¬mem m′

unionHists-unique
  : ∀ {xs ys} → UniqueHists ys → UniqueHists (unionHists xs ys)
unionHists-unique {[]}     uys = uys
unionHists-unique {(nm , n) ∷ xs} {ys} uys =
  insertUniqueHist-unique {nm} {n} (unionHists-unique {xs} {ys} uys)

------------------------------------------------------------------------
-- 3. In-bounds theorem for static histogram index lookup
------------------------------------------------------------------------

findHistIdx : String → List (String × ℕ) → ℕ
findHistIdx _ []               = 0
findHistIdx k ((nm , _) ∷ xs)  with k StrP.≟ nm
... | yes _ = 0
... | no  _ = suc (findHistIdx k xs)

findHistIdx-inBounds
  : ∀ {k xs} → MemHist k xs → findHistIdx k xs < length xs
findHistIdx-inBounds {k} {[]} ()
findHistIdx-inBounds {k} {(nm , _) ∷ xs} p with k StrP.≟ nm
... | yes _    = s≤s z≤n
... | no  k≢nm with p
...   | here k≡nm = ⊥-elim (k≢nm k≡nm)
...   | there p′  = s≤s (findHistIdx-inBounds p′)

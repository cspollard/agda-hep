{-# OPTIONS --without-K --safe #-}

-- The count of truncated events in MLIR: `@name(offsets…, %begin, %end, %counts)`
-- adds to cell `k` of `%counts` the number of events from `%begin` up to `%end`
-- with more objects than the `k`-th collection of the schema may have.
--
-- It is a function of its own and not a buffer of a kernel, because it is a run
-- of another output (`HEP.Semantics.Truncation`): it depends on the schema and
-- the offsets, and not on the analysis, so a runner that calls several kernels on
-- one input needs it once, and no kernel passes counts through its loops.
--
-- `counts-correct`: the term that is printed adds what the specification says, on
-- columns that hold the input. The operations are those of `HEP.MLIR.Trial.Sig`.
-- That the printed text means the term is tested, as for the kernels.
module HEP.MLIR.Truncated where

open import Data.Bool.Base using (Bool; true; false; if_then_else_; T)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Fin.Properties using (toℕ<n)
open import Data.List.Base using (List; []; _∷_; foldl; foldr; map; length; lookup) renaming (_++_ to _++ˡ_)
open import Data.List.Properties using (length-map; length-applyUpTo)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _⊓_; _<_; _<ᵇ_; _≡ᵇ_; _≤_; s≤s; z≤n)
open import Data.Nat.Properties
  using (+-assoc; +-identityʳ; +-comm; +-suc; <⇒<ᵇ; <ᵇ⇒<; ≮⇒≥; m≤n⇒m⊓n≡m; m≥n⇒m⊓n≡n; n∸n≡0
        ; m<n⇒0<n∸m; <⇒≤; ≡ᵇ⇒≡; ≡⇒≡ᵇ; <-irrefl; m≤m+n; <-≤-trans)
open import Data.Nat.Show using (show)
open import Data.Product.Base using (_,_; proj₁) renaming (_×_ to _×ᵖ_)
open import Data.String.Base using (String; _++_; unlines; intersperse)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)

open import Syntax.Ty using (𝟙; index; ⟨⟩; ‵_; _,_) renaming (_×_ to _×ₒ_)
open import Codegen.Emit using (module Emit)

open import HEP.DSL.Types
open import HEP.Core.Ragged using (range)
open import HEP.MLIR.Input using (Holds; holdsObjs)
open import HEP.MLIR.Model using (Env)
open import HEP.MLIR.Sig using (IDX)
open import HEP.MLIR.Trial.Lower using (idx; _+ᵢ_)
open import HEP.MLIR.Trial.Model using (sem; at)
open import HEP.MLIR.Trial.Sig
open import HEP.Semantics.Truncation
open import Codegen.Block Op using (ext; ε)
open import Codegen.Functor Op using (emit)
open import Codegen.CSE Op eqOp using (cseC)

------------------------------------------------------------------------
-- The term
------------------------------------------------------------------------

-- 1 if event `i` owns more than `m` objects, and 0 otherwise.
over : ∀ {I} → String → ℕ → I ⇒ IDX → I ⇒ IDX
over c m i = gen minI ∘ ⟨ gen subI ∘ ⟨ owned , gen minI ∘ ⟨ owned , idx m ⟩ ⟩ , idx 1 ⟩
  where owned = gen subI ∘ ⟨ gen (offset c) ∘ (i +ᵢ 1) , gen (offset c) ∘ i ⟩

-- One event, for the collections from number `k` on, each by its name and maximum.
event : ∀ n → ℕ → List (String ×ᵖ ℕ) → (IDX ×ₒ Array n index) ⇒ Array n index
event n k []             = π₂
event n k ((c , m) ∷ cs) =
  event n (suc k) cs
    ∘ ⟨ π₁ , gen (set n index)
             ∘ ⟨ π₂ , ⟨ idx k , gen addI ∘ ⟨ gen (get n index) ∘ ⟨ π₂ , idx k ⟩ , over c m π₁ ⟩ ⟩ ⟩ ⟩

-- The events of a range.
events : ∀ n → List (String ×ᵖ ℕ) → ((IDX ×ₒ IDX) ×ₒ (𝟙 ×ₒ Array n index)) ⇒ Array n index
events n cs = gen (loop (event n 0 cs ∘ ⟨ π₂ ∘ π₁ , π₂ ⟩))

nameMost : ∀ {Γ} → SomeColl Γ → String ×ᵖ ℕ
nameMost c = refName (collRef c) , most c

counted : ∀ Γ → List (String ×ᵖ ℕ)
counted Γ = map nameMost (collections Γ)

------------------------------------------------------------------------
-- It counts what the specification does
------------------------------------------------------------------------

private
  -- `min (n - min (n, m)) 1`.
  over-one : ∀ m n → ((n ∸ (n ⊓ m)) ⊓ 1) ≡ (if m <ᵇ n then 1 else 0)
  over-one m n with m <ᵇ n in eq
  ... | true  = trans (cong (λ z → (n ∸ z) ⊓ 1) (m≥n⇒m⊓n≡n (<⇒≤ more)))
                      (m≥n⇒m⊓n≡n (m<n⇒0<n∸m more))
    where
      more : m < n
      more = <ᵇ⇒< m n (subst T (sym eq) _)
  ... | false = cong (_⊓ 1) (trans (cong (n ∸_) (m≤n⇒m⊓n≡m fewer)) (n∸n≡0 n))
    where
      fewer : n ≤ m
      fewer = ≮⇒≥ λ more → subst T eq (<⇒<ᵇ more)

  at-toℕ : ∀ {n} (t : Fin n → ℕ) j → at {n} {index} t (toℕ j) ≡ t j
  at-toℕ t zero    = refl
  at-toℕ t (suc j) = at-toℕ (λ i → t (suc i)) j

  ≡ᵇ-refl : ∀ k → (k ≡ᵇ k) ≡ true
  ≡ᵇ-refl zero    = refl
  ≡ᵇ-refl (suc k) = ≡ᵇ-refl k

  later : ∀ j k → j < k → (j ≡ᵇ k) ≡ false
  later zero    (suc k) _       = refl
  later (suc j) (suc k) (s≤s l) = later j k l

module _ (env : Env) (θ : ℕ → _) where
  private
    run′ : ∀ {A B} → A ⇒ B → _
    run′ = sem env θ

    -- What one event adds to a cell.
    one : String ×ᵖ ℕ → ℕ → ℕ
    one (c , m) i = if m <ᵇ (Env.offCol env c (i + 1) ∸ Env.offCol env c i) then 1 else 0

    adds : ℕ → List (String ×ᵖ ℕ) → ℕ → ℕ → ℕ
    adds k []       i j = 0
    adds k (c ∷ cs) i j = (if j ≡ᵇ k then one c i else 0) + adds (suc k) cs i j

    -- Writing cell `k`, read before.
    written : ∀ {n} (t : Fin n → ℕ) k x (j : Fin n)
            → (if toℕ j ≡ᵇ k then at {n} {index} t k + x else t j)
              ≡ t j + (if toℕ j ≡ᵇ k then x else 0)
    written t k x j with toℕ j ≡ᵇ k in eq
    ... | false = sym (+-identityʳ (t j))
    ... | true  = cong (_+ x)
      (trans (cong (at t) (sym (≡ᵇ⇒≡ (toℕ j) k (subst T (sym eq) _)))) (at-toℕ t j))

    event-adds : ∀ n k cs i (t : Fin n → ℕ) j
               → run′ (event n k cs) (i , t) j ≡ t j + adds k cs i (toℕ j)
    event-adds n k []             i t j = sym (+-identityʳ (t j))
    event-adds n k ((c , m) ∷ cs) i t j =
      trans (event-adds n (suc k) cs i _ j)
        (trans (cong (_+ adds (suc k) cs i (toℕ j))
                 (trans (written t k _ j)
                        (cong (λ z → t j + (if toℕ j ≡ᵇ k then z else 0))
                              (over-one m (Env.offCol env c (i + 1) ∸ Env.offCol env c i)))))
               (+-assoc (t j) _ _))

    -- Only the collection of that number adds to a cell.
    adds-none : ∀ k cs i j → j < k → adds k cs i j ≡ 0
    adds-none k []       i j l = refl
    adds-none k (c ∷ cs) i j l =
      cong₂ _+_ (cong (if_then one c i else 0) (later j k l))
                (adds-none (suc k) cs i j (<-≤-trans l (m≤n+1 k)))
      where
        m≤n+1 : ∀ k → k ≤ suc k
        m≤n+1 k = subst (k ≤_) (+-comm k 1) (m≤m+n k 1)

    adds-its : ∀ k cs i (p : Fin (length cs)) → adds k cs i (k + toℕ p) ≡ one (lookup cs p) i
    adds-its k (c ∷ cs) i zero    =
      trans (cong₂ _+_ (cong (if_then one c i else 0) here′)
                       (adds-none (suc k) cs i (k + 0) (s≤s (subst (_≤ k) (sym (+-identityʳ k)) ≤-refl′))))
            (+-identityʳ _)
      where
        here′ : (k + 0 ≡ᵇ k) ≡ true
        here′ = trans (cong (_≡ᵇ k) (+-identityʳ k)) (≡ᵇ-refl k)
        ≤-refl′ : ∀ {k} → k ≤ k
        ≤-refl′ {zero}  = z≤n
        ≤-refl′ {suc k} = s≤s ≤-refl′
    adds-its k (c ∷ cs) i (suc p) =
      cong₂ _+_ (cong (if_then one c i else 0) beyond)
                (trans (cong (adds (suc k) cs i) (+-suc k (toℕ p))) (adds-its (suc k) cs i p))
      where
        beyond : (k + suc (toℕ p) ≡ᵇ k) ≡ false
        beyond = go k
          where
            go : ∀ k → (k + suc (toℕ p) ≡ᵇ k) ≡ false
            go zero    = refl
            go (suc k) = go k

  module _ {Γ} {input : ℕ → RawEvent Γ} (holds : Holds env input) where
    private
      -- The offsets give the number of objects.
      one-excess : ∀ (c : SomeColl Γ) i → one (nameMost c) i ≡ length (excess (collRef c) (input i))
      one-excess c i =
        trans (cong (λ n → if most c <ᵇ n then 1 else 0) owned) (as-length _ (exceeds (collRef c) (input i)))
        where
          name = refName (collRef c)

          owned : Env.offCol env name (i + 1) ∸ Env.offCol env name i
                  ≡ length (lookupRaw (rowʳ (input i)) (collRef c))
          owned = sym (trans (cong length (holdsObjs holds (collRef c) i))
            (trans (length-map _ (range (Env.offCol env name i) (Env.offCol env name (suc i))))
              (trans (length-applyUpTo _ _)
                (cong (λ k → Env.offCol env name k ∸ Env.offCol env name i) (+-comm 1 i)))))

          as-length : ∀ {A : Set} (x : A) b → (if b then 1 else 0) ≡ length (if b then x ∷ [] else [])
          as-length x true  = refl
          as-length x false = refl

      over-events
        : ∀ n (cs : List (SomeColl Γ)) (p : Fin (length (map nameMost cs))) (j : Fin n)
        → toℕ j ≡ toℕ p → ∀ (c : SomeColl Γ) → lookup (map nameMost cs) p ≡ nameMost c
        → ∀ is t
        → foldl (λ t i → run′ (event n 0 (map nameMost cs)) (i , t)) t is j
          ≡ t j + truncatedOf c (map input is)
      over-events n cs p j j≡p c c≡ []       t = sym (+-identityʳ (t j))
      over-events n cs p j j≡p c c≡ (i ∷ is) t =
        trans (over-events n cs p j j≡p c c≡ is _)
          (trans (cong (_+ truncatedOf c (map input is))
                   (trans (event-adds n 0 (map nameMost cs) i t j)
                     (cong (t j +_)
                       (trans (cong (adds 0 (map nameMost cs) i) j≡p)
                         (trans (adds-its 0 (map nameMost cs) i p)
                           (trans (cong (λ x → one x i) c≡) (one-excess c i)))))))
                 (+-assoc (t j) _ _))

    -- Cell `j` belongs to the collection number `j` of the schema.
    counts-correct
      : ∀ (c : SomeColl Γ) (j : Fin (length (counted Γ))) → lookup (counted Γ) j ≡ nameMost c
      → ∀ lo hi t
      → sem env θ (events (length (counted Γ)) (counted Γ)) ((lo , hi) , (_ , t)) j
        ≡ t j + truncatedOf c (map input (range lo hi))
    counts-correct c j c≡ lo hi t =
      over-events (length (counted Γ)) (collections Γ) j j refl c c≡ (range lo hi) t

------------------------------------------------------------------------
-- Printing
------------------------------------------------------------------------

open Emit (printOp 2) using (printBlockWith)

-- Empty for a schema without collections. Zero `%counts` first; the counts of
-- several ranges of events add up.
emitTruncated : String → Schema → String
emitTruncated name Γ = go (counted Γ)
  where
    go : List (String ×ᵖ ℕ) → String
    go []         = ""
    go cs@(_ ∷ _) = text (printBlockWith "%v" (cseC (emit (events n cs)))
        (ext ε ((‵ "%begin" , ‵ "%end") , (⟨⟩ , ‵ "%counts_t"))) 0)
      where
        n      = length cs
        ref    = "memref<" ++ show n ++ "xindex>"
        tensor = "tensor<" ++ show n ++ "xindex>"

        text : _ → String
        text (body , ‵ out) = unlines
          ( ("func.func @" ++ name ++ "("
              ++ foldr (λ (c , _) rest → "%off_" ++ c ++ ": memref<?xi64>, " ++ rest) "" cs
              ++ "%begin: index, %end: index, %counts: " ++ ref
              ++ ") attributes {llvm.emit_c_interface} {")
          ∷ ("  %counts_t = bufferization.to_tensor %counts restrict writable : " ++ ref ++ " to " ++ tensor)
          ∷ map ("  " ++_) body
          ++ˡ ("  bufferization.materialize_in_destination " ++ out
                ++ " in restrict writable %counts : (" ++ tensor ++ ", " ++ ref ++ ") -> ()")
          ∷ "  return" ∷ "}" ∷ [])

-- C arrays `<name>_collections` and `<name>_maxima`, in the order of the counts:
-- the names, ended by a null pointer, and the maxima.
emitCollections : String → Schema → String
emitCollections name Γ = go (counted Γ)
  where
    go : List (String ×ᵖ ℕ) → String
    go []         = ""
    go cs@(_ ∷ _) =
         "static const char *const " ++ name ++ "_collections[] = {"
      ++ foldr (λ (c , _) rest → "\"" ++ c ++ "\", " ++ rest) "0};\n" cs
      ++ "static const int64_t " ++ name ++ "_maxima[] = {"
      ++ intersperse ", " (map (λ (_ , m) → show m) cs) ++ "};\n"

{-# OPTIONS --without-K --safe #-}

-- A small dictionary of kernel operations, on trial (`docs/roadmap.md`): the
-- scalars and loads of `HEP.MLIR.Sig` (`old`), and
--
--   * `loop b`: the fold of the map `b : X × ℕ × S → S` over a range of indices,
--     and `when b`: `b : X × S → S` or the identity, by a Boolean. `b` is a term
--     of the free category on this same signature, so both nest;
--   * the cells of a flat array of numbers or of indices: read, write, add.
--
-- Nothing here knows of histograms, cutflows or events. The accumulation
-- operations that `HEP.MLIR.Sig` still has are not used (`HEP.MLIR.Trial.Lower`).
module HEP.MLIR.Trial.Sig where

open import Data.List.Base using (List; []; _∷_; zipWith) renaming (map to mapˡ; _++_ to _++ˡ_)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Nat.Base using (ℕ; zero; suc)
import Data.Nat.Properties as ℕP
open import Data.Nat.Show using (show)
open import Data.Product.Base using (_,_; proj₁)
open import Data.String.Base using (String; _++_; intersperse)
import Data.String.Properties as StrP
open import Relation.Binary.PropositionalEquality.Core using (refl; cong; cong₂)

open import Linear.Prod using (ι)
open import Syntax.Ty using (Scalar; i1; f64; index; Obj; scalar; tensor; 𝟙; ‵_; _×_; ⟨⟩; _,_; leaves)
open import Syntax.DecEq using (Dec₂; agreed; yes!; unpack; ⌊_⌋; _≟ᴼ_; _≟ˢ_)
open import Codegen.Emit using (PrintGen; Names; names; freshNames; showTy; module Emit)
import Syntax.Free.Core as Core

open import HEP.MLIR.Sig using (ΣHEP; eqHEP; F64; I1; IDX)
open import HEP.MLIR.Body using (printHEP)

-- `n` cells of numbers, or of indices.
Array : ℕ → Scalar → Obj
Array n s = ‵ tensor (ι n) s

data Op : Obj → Obj → Set where
  old  : ∀ {A B} → ΣHEP A B → Op A B
  -- Indices. A difference is used only where it is not negative.
  addI subI mulI minI : Op (IDX × IDX) IDX
  eqI : Op (IDX × IDX) I1
  -- Where an event's objects start in a collection, by its name.
  offset : String → Op IDX IDX
  -- A number that is the same for every event, by its place.
  input  : ℕ → Op 𝟙 F64
  -- Cells. A read out of bounds is zero, and a write there does nothing.
  get : ∀ n s → Op (Array n s × IDX) (‵ scalar s)
  set : ∀ n s → Op (Array n s × (IDX × ‵ scalar s)) (Array n s)
  add : ∀ n → Op (Array n f64 × (IDX × F64)) (Array n f64)
  -- Control. `X` is what the body reads besides the state `S`.
  loop : ∀ {X S} → Core._⇒_ Op ((X × IDX) × S) S → Op ((IDX × IDX) × (X × S)) S
  when : ∀ {X S} → Core._⇒_ Op (X × S) S → Op (I1 × (X × S)) S

open Core Op public using (_⇒_; id; _∘_; gen; !; π₁; π₂; ⟨_,_⟩)

------------------------------------------------------------------------
-- Equality, for CSE: sound, and "no" if in doubt
------------------------------------------------------------------------

mutual
  eqOp : Dec₂ Op
  eqOp (old a) (old b) =
    eqHEP a b >>= λ { (agreed refl refl e) →
    just (agreed refl refl (cong (λ (A , B , x) → A , B , old x) e)) }
  eqOp addI addI = yes!
  eqOp subI subI = yes!
  eqOp mulI mulI = yes!
  eqOp minI minI = yes!
  eqOp eqI eqI = yes!
  eqOp (offset c) (offset d) = ⌊ c StrP.≟ d ⌋ >>= λ { refl → yes! }
  eqOp (input i) (input j) = ⌊ i ℕP.≟ j ⌋ >>= λ { refl → yes! }
  eqOp (get m s) (get n t) = ⌊ m ℕP.≟ n ⌋ >>= λ { refl → ⌊ s ≟ˢ t ⌋ >>= λ { refl → yes! } }
  eqOp (set m s) (set n t) = ⌊ m ℕP.≟ n ⌋ >>= λ { refl → ⌊ s ≟ˢ t ⌋ >>= λ { refl → yes! } }
  eqOp (add m) (add n) = ⌊ m ℕP.≟ n ⌋ >>= λ { refl → yes! }
  eqOp (loop {X} {S} a) (loop {X′} {S′} b) =
    ⌊ X ≟ᴼ X′ ⌋ >>= λ { refl → ⌊ S ≟ᴼ S′ ⌋ >>= λ { refl → eqT a b >>= λ { (agreed _ _ e) →
    just (agreed refl refl (cong (λ b → _ , _ , loop b) (unpack e))) } } }
  eqOp (when {X} {S} a) (when {X′} {S′} b) =
    ⌊ X ≟ᴼ X′ ⌋ >>= λ { refl → ⌊ S ≟ᴼ S′ ⌋ >>= λ { refl → eqT a b >>= λ { (agreed _ _ e) →
    just (agreed refl refl (cong (λ b → _ , _ , when b) (unpack e))) } } }
  eqOp _ _ = nothing

  -- As `Syntax.Free.DecEq.eqF`, which cannot be used here: the generators have
  -- terms in them.
  eqT : Dec₂ _⇒_
  eqT (id {A}) (id {A′}) = ⌊ A ≟ᴼ A′ ⌋ >>= λ { refl → yes! }
  eqT (f ∘ g) (f′ ∘ g′) =
    eqT g g′ >>= λ { (agreed refl refl p) → eqT f f′ >>= λ { (agreed _ refl q) →
    just (agreed refl refl (cong₂ (λ h k → _ , _ , h ∘ k) (unpack q) (unpack p))) } }
  eqT (gen s) (gen s′) =
    eqOp s s′ >>= λ { (agreed refl refl e) →
    just (agreed refl refl (cong (λ (A , B , x) → A , B , gen x) e)) }
  eqT (! {A}) (! {A′}) = ⌊ A ≟ᴼ A′ ⌋ >>= λ { refl → yes! }
  eqT (π₁ {A} {B}) (π₁ {A′} {B′}) =
    ⌊ A ≟ᴼ A′ ⌋ >>= λ { refl → ⌊ B ≟ᴼ B′ ⌋ >>= λ { refl → yes! } }
  eqT (π₂ {A} {B}) (π₂ {A′} {B′}) =
    ⌊ A ≟ᴼ A′ ⌋ >>= λ { refl → ⌊ B ≟ᴼ B′ ⌋ >>= λ { refl → yes! } }
  eqT ⟨ f , g ⟩ ⟨ f′ , g′ ⟩ =
    eqT f f′ >>= λ { (agreed refl refl p) → eqT g g′ >>= λ { (agreed _ refl q) →
    just (agreed refl refl (cong₂ (λ h k → _ , _ , ⟨ h , k ⟩) (unpack p) (unpack q))) } }
  eqT _ _ = nothing

open import Codegen.Block Op using (ext; ε)
open import Codegen.Functor Op using (emit)
open import Codegen.CSE Op eqOp using (cseC)

------------------------------------------------------------------------
-- Printing
------------------------------------------------------------------------

private
  commas : List String → String
  commas = intersperse ", "

  indent : List String → List String
  indent = mapˡ ("  " ++_)

  tyOf : ℕ → Scalar → String
  tyOf n s = showTy (tensor (ι n) s)

  types : Obj → String
  types S = commas (mapˡ showTy (leaves S))

  yield : ∀ {S} → Names S → List String
  yield {S} s = ("  scf.yield " ++ commas (names s) ++ " : " ++ types S) ∷ []

-- The bodies of loops and conditionals are printed by the same printer, to the
-- depth `d`. A region reads the names around it, so `X` needs no block arguments.
printOp : ℕ → PrintGen Op
printOp d (old g) x r = printHEP g x r
printOp d addI (‵ a , ‵ b) (‵ r) = (r ++ " = arith.addi " ++ a ++ ", " ++ b ++ " : index") ∷ []
printOp d subI (‵ a , ‵ b) (‵ r) = (r ++ " = arith.subi " ++ a ++ ", " ++ b ++ " : index") ∷ []
printOp d mulI (‵ a , ‵ b) (‵ r) = (r ++ " = arith.muli " ++ a ++ ", " ++ b ++ " : index") ∷ []
printOp d minI (‵ a , ‵ b) (‵ r) = (r ++ " = arith.minui " ++ a ++ ", " ++ b ++ " : index") ∷ []
printOp d eqI (‵ a , ‵ b) (‵ r) = (r ++ " = arith.cmpi eq, " ++ a ++ ", " ++ b ++ " : index") ∷ []
printOp d (offset c) (‵ i) (‵ r) =
    (r ++ "_o = memref.load %off_" ++ c ++ "[" ++ i ++ "] : memref<?xi64>")
  ∷ (r ++ " = arith.index_cast " ++ r ++ "_o : i64 to index") ∷ []
printOp d (input k) ⟨⟩ (‵ r) =
    (r ++ "_k = arith.constant " ++ show k ++ " : index")
  ∷ (r ++ " = memref.load %inputs[" ++ r ++ "_k] : memref<?xf64>") ∷ []
printOp d (get n s) (‵ t , ‵ i) (‵ r) =
  (r ++ " = tensor.extract " ++ t ++ "[" ++ i ++ "] : " ++ tyOf n s) ∷ []
printOp d (set n s) (‵ t , (‵ i , ‵ x)) (‵ r) =
  (r ++ " = tensor.insert " ++ x ++ " into " ++ t ++ "[" ++ i ++ "] : " ++ tyOf n s) ∷ []
printOp d (add n) (‵ t , (‵ i , ‵ x)) (‵ r) =
    (r ++ "_o = tensor.extract " ++ t ++ "[" ++ i ++ "] : " ++ tyOf n f64)
  ∷ (r ++ "_n = arith.addf " ++ r ++ "_o, " ++ x ++ " : f64")
  ∷ (r ++ " = tensor.insert " ++ r ++ "_n into " ++ t ++ "[" ++ i ++ "] : " ++ tyOf n f64) ∷ []
printOp zero    (loop _) _ _ = "// nested too deep" ∷ []
printOp zero    (when _) _ _ = "// nested too deep" ∷ []
printOp (suc d) (loop {X} {S} b) ((‵ lo , ‵ hi) , (x , s)) r = region (names r)
  where
    open Emit (printOp d) using (printBlockWith)

    region : List String → List String
    region []             = []      -- there is no state to change
    region outs@(r₀ ∷ _)
      with proj₁ (freshNames (r₀ ++ "_a") S 0)
    ... | acc with printBlockWith (r₀ ++ "_b") (cseC (emit b)) (ext ε ((x , ‵ (r₀ ++ "_j")) , acc)) 0
    ...   | body , next =
        (r₀ ++ "_one = arith.constant 1 : index")
      ∷ (commas outs ++ " = scf.for " ++ r₀ ++ "_j = " ++ lo ++ " to " ++ hi ++ " step " ++ r₀
          ++ "_one iter_args(" ++ commas (zipWith (λ a i → a ++ " = " ++ i) (names acc) (names s))
          ++ ") -> (" ++ types S ++ ") {")
      ∷ indent body ++ˡ yield next ++ˡ "}" ∷ []
printOp (suc d) (when {X} {S} b) (‵ c , (x , s)) r = region (names r)
  where
    open Emit (printOp d) using (printBlockWith)

    region : List String → List String
    region []             = []
    region outs@(r₀ ∷ _)
      with printBlockWith (r₀ ++ "_b") (cseC (emit b)) (ext ε (x , s)) 0
    ... | body , next =
        (commas outs ++ " = scf.if " ++ c ++ " -> (" ++ types S ++ ") {")
      ∷ indent body ++ˡ yield next ++ˡ "} else {" ∷ yield s ++ˡ "}" ∷ []

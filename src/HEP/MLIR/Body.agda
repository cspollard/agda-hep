{-# OPTIONS --without-K --safe #-}

-- The body of a `sum` as a term over the event and object indices, and the
-- printer of its loop. The body is lowered into the same signature as the rest
-- of a kernel and printed by the same block printer; only the `scf.for` around
-- it is written here.
module HEP.MLIR.Body where

open import Data.Bool.Base using (true; false; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; upTo; foldr) renaming (map to mapˡ; _++_ to _++ˡ_)
open import Data.Nat.Base using (ℕ; suc; _≡ᵇ_)
open import Data.Nat.Show using (show)
open import Data.Product.Base using (_,_)
open import Data.String.Base using (String; _++_)

open import Syntax.Ty using (Obj; ‵_; _,_) renaming (_×_ to _×ₒ_)
open import Codegen.Emit using (PrintGen; module Emit)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.MLIR.Sig
open import Syntax.Free ΣHEP using (_⇒_; _∘_; gen; !; π₁; π₂; ⟨_,_⟩)
open import Codegen.Block ΣHEP using (ext; ε)
open import Codegen.Functor ΣHEP using (emit)
open import Codegen.CSE ΣHEP eqHEP using (cseC)

------------------------------------------------------------------------
-- Pieces shared with the event-level lowering
------------------------------------------------------------------------

ValObj : Width → BTy → Obj
ValObj w num  = NumObj w
ValObj w bool = MaskObj w

loadCol : (w : Width) (τ : BTy) → String → IDX ⇒ ValObj w τ
loadCol w num  name = gen (loadNum w name)
loadCol w bool name = gen (loadMask w name)

select : ∀ {A} (w : Width) (τ : BTy)
       → A ⇒ MaskObj w → A ⇒ ValObj w τ → A ⇒ ValObj w τ → A ⇒ ValObj w τ
select w num  c t f = gen (selectF w) ∘ ⟨ c , ⟨ t , f ⟩ ⟩
select w bool c t f = gen (selectI w) ∘ ⟨ c , ⟨ t , f ⟩ ⟩

------------------------------------------------------------------------
-- The body, as a function of the event and object indices
------------------------------------------------------------------------

private
  loadObj : (τ : BTy) → String → String → IDX ⇒ ValObj one τ
  loadObj num  c f = gen (loadObjNum c f)
  loadObj bool c f = gen (loadObjMask c f)

lowerBody : ∀ fs Γ (coll : String) {τ} → Expr (inner fs Γ) τ → (IDX ×ₒ IDX) ⇒ ValObj one τ
lowerBody fs Γ coll = go
  where
    go : ∀ {τ} → Expr (inner fs Γ) τ → (IDX ×ₒ IDX) ⇒ ValObj one τ
    go (col {τ} r)     =
      if ofObject fs r then loadObj τ coll (refName r) ∘ π₂
      else loadCol one τ (refName r) ∘ π₁
    go (lit d)         = gen (constF one d) ∘ !
    go (litB b)        = gen (constB one b) ∘ !
    go (add a b)       = gen (addF one) ∘ ⟨ go a , go b ⟩
    go (mul a b)       = gen (mulF one) ∘ ⟨ go a , go b ⟩
    go (ge a b)        = gen (cmpGeF one) ∘ ⟨ go a , go b ⟩
    go (eqN a b)       = gen (cmpEqF one) ∘ ⟨ go a , go b ⟩
    go (andB a b)      = gen (andI one) ∘ ⟨ go a , go b ⟩
    go (orB a b)       = gen (orI one) ∘ ⟨ go a , go b ⟩
    go (notB a)        = gen (notI one) ∘ go a
    go (ite {τ} c t f) = select one τ (go c) (go t) (go f)
    go (varied v a b)  = go a                 -- already resolved
    go (sum c _)       = ⊥-elim (noColls fs c)

------------------------------------------------------------------------
-- The loop
------------------------------------------------------------------------

private
  -- Bodies hold no `sumOver`.
  printBody : PrintGen ΣHEP
  printBody = printWith (λ _ _ _ _ _ _ _ → [])

  open Emit printBody using (printBlockWith)

  -- `r` = the sum over the objects of the event at index `i`.
  laneLoop : String → (fs : Fields) (Γ : Schema) → Expr (inner fs Γ) num
           → (r i : String) → List String
  laneLoop coll fs Γ body r i
    with printBlockWith (r ++ "_e") (cseC (emit (lowerBody fs Γ coll body)))
                        (ext ε (‵ i , ‵ (r ++ "_j"))) 0
  ... | lines , ‵ x =
      (r ++ "_one = arith.constant 1 : index")
    ∷ (r ++ "_z = arith.constant 0.0 : f64")
    ∷ (r ++ "_i1 = arith.addi " ++ i ++ ", " ++ r ++ "_one : index")
    ∷ (r ++ "_o0 = memref.load %off_" ++ coll ++ "[" ++ i ++ "] : memref<?xi64>")
    ∷ (r ++ "_o1 = memref.load %off_" ++ coll ++ "[" ++ r ++ "_i1] : memref<?xi64>")
    ∷ (r ++ "_lo = arith.index_cast " ++ r ++ "_o0 : i64 to index")
    ∷ (r ++ "_hi = arith.index_cast " ++ r ++ "_o1 : i64 to index")
    ∷ (r ++ " = scf.for " ++ r ++ "_j = " ++ r ++ "_lo to " ++ r ++ "_hi step " ++ r
         ++ "_one iter_args(" ++ r ++ "_acc = " ++ r ++ "_z) -> (f64) {")
    ∷ mapˡ (λ l → "  " ++ l) lines
      ++ˡ ("  " ++ r ++ "_next = arith.addf " ++ r ++ "_acc, " ++ x ++ " : f64")
        ∷ ("  scf.yield " ++ r ++ "_next : f64")
        ∷ "}"
        ∷ []

  -- A batch runs one loop per lane: events own different numbers of objects.
  loopLines : LoopPrinter
  loopLines one       coll fs Γ body r i = laneLoop coll fs Γ body r i
  loopLines (batch B) coll fs Γ body r i =
      (r ++ "_B = arith.constant " ++ show B ++ " : index")
    ∷ (r ++ "_base = arith.muli " ++ i ++ ", " ++ r ++ "_B : index")
    ∷ (r ++ "_a0 = arith.constant dense<0.0> : " ++ numStr (batch B))
    ∷ foldr (λ l rest → lane l ++ˡ rest) [] (upTo B)
    where
      lane : ℕ → List String
      lane l =
        let n = show l
            to = if suc l ≡ᵇ B then r else r ++ "_a" ++ show (suc l)
        in (r ++ "_l" ++ n ++ " = arith.constant " ++ n ++ " : index")
           ∷ (r ++ "_i" ++ n ++ "x = arith.addi " ++ r ++ "_base, " ++ r ++ "_l" ++ n ++ " : index")
           ∷ laneLoop coll fs Γ body (r ++ "_v" ++ n) (r ++ "_i" ++ n ++ "x")
           ++ˡ (to ++ " = vector.insert " ++ r ++ "_v" ++ n ++ ", " ++ r ++ "_a" ++ n
                  ++ " [" ++ n ++ "] : f64 into " ++ numStr (batch B))
             ∷ []

-- The printer of every kernel.
printHEP : PrintGen ΣHEP
printHEP = printWith loopLines

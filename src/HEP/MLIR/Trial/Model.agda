{-# OPTIONS --without-K --safe #-}

-- What the operations of `HEP.MLIR.Trial.Sig` mean, on the arrays of
-- `HEP.MLIR.Model.Env` and the inputs `θ` of a run. A loop is the fold of the
-- meaning of its body, a conditional is that meaning or the identity.
--
-- `sem` is the meaning of terms, defined together with that of the operations;
-- it is `agda-mlir`'s interpretation of them (`sem-interpret`), so what is
-- printed has it too (`printed-correct`).
module HEP.MLIR.Trial.Model where

open import Data.Bool.Base using (false; if_then_else_)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.List.Base using (foldl)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≡ᵇ_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_)
open import Level using (lift)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

open import Syntax.Ty using (Scalar; i1; i32; i64; f32; f64; index)
open import HEP.Core.Ragged using (range)
open import HEP.MLIR.Model using (Env; Sc; V; gens)
open import HEP.MLIR.Trial.Sig

open import Codegen.Correct Op V using (SetsCC; toS; module Correct)
open import Syntax.Free.Universal Op SetsCC V using (⟦_⟧ₒ; module Interpret)
import Codegen.CSE Op eqOp as CSE
open import Codegen.Functor Op using (emit)

-- What a read out of bounds gives. The other scalars are not used.
nought : ∀ s → Sc s
nought f64   = 0ℚ
nought index = 0
nought i1    = false
nought i32   = tt
nought i64   = tt
nought f32   = tt

at : ∀ {n s} → (Fin n → Sc s) → ℕ → Sc s
at {zero}  t i       = nought _
at {suc n} t zero    = t zero
at {suc n} t (suc i) = at (λ j → t (suc j)) i

module _ (env : Env) (θ : ℕ → ℚ) where

  mutual
    op : ∀ {A B} → Op A B → ⟦ A ⟧ₒ → ⟦ B ⟧ₒ
    op (old g)     x           = gens env g x
    op addI        (a , b)     = a ℕ.+ b
    op subI        (a , b)     = a ℕ.∸ b
    op mulI        (a , b)     = a ℕ.* b
    op minI        (a , b)     = a ℕ.⊓ b
    op eqI         (a , b)     = a ℕ.≡ᵇ b
    op (offset c)  i           = Env.offCol env c i
    op (input k)   _           = θ k
    op (get n s)   (t , i)     = at {n} {s} t i
    op (set n s)   (t , i , x) = λ j → if toℕ j ≡ᵇ i then x else t j
    op (add n)     (t , i , x) = λ j → t j + (if toℕ j ≡ᵇ i then x else 0ℚ)
    op (loop b)    ((lo , hi) , (x , s)) =
      foldl (λ s j → sem b ((x , j) , s)) s (range lo hi)
    op (when b)    (c , (x , s)) = if c then sem b (x , s) else s

    sem : ∀ {A B} → A ⇒ B → ⟦ A ⟧ₒ → ⟦ B ⟧ₒ
    sem id        x = x
    sem (f ∘ g)   x = sem f (sem g x)
    sem (gen o)   x = op o x
    sem !         _ = lift tt
    sem π₁        (x , _) = x
    sem π₂        (_ , y) = y
    sem ⟨ f , g ⟩ x = sem f x , sem g x

  open Interpret op using () renaming (⟦_⟧ to interpret)

  sem-interpret : ∀ {A B} (f : A ⇒ B) x → sem f x ≡ interpret f x
  sem-interpret id        x = refl
  sem-interpret (f ∘ g)   x =
    trans (cong (sem f) (sem-interpret g x)) (sem-interpret f (interpret g x))
  sem-interpret (gen o)   x = refl
  sem-interpret !         x = refl
  sem-interpret π₁        x = refl
  sem-interpret π₂        x = refl
  sem-interpret ⟨ f , g ⟩ x = cong₂ _,_ (sem-interpret f x) (sem-interpret g x)

  -- The code that is printed means what the term does: `agda-mlir` proves that
  -- code generation and CSE keep the interpretation. The bodies of loops go
  -- through the same two when they are printed; that `scf.for` and `scf.if` do
  -- with them what `loop` and `when` say is tested only.
  printed-correct : ∀ {A B} (f : A ⇒ B) leaves
                  → toS (Correct.Sem op (CSE.cseC (emit f)) leaves) ≡ sem f (toS leaves)
  printed-correct f leaves =
    trans (CSE.Correct.cse-correct V op f leaves) (sym (sem-interpret f (toS leaves)))

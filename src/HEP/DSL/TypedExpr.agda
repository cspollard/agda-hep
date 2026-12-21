{-# OPTIONS --without-K --safe #-}

-- Typed, context-indexed expression AST (`TExpr Γ τ`).
--
-- Mirrors `agda-MLIR`'s `Syntax.Ty` / `All` / `Leaf` design so lowering into
-- `Syntax.Free Σ` is a direct 1-to-1 structural map, while supporting:
--   * pluggable numeric carriers `NumOps W` (ℕ for proofs, f64 for execution),
--   * branchless conditionals (`ite` → `arith.select`),
--   * local value-passing (`letIn`) with ZERO opaque host closures!
module HEP.DSL.TypedExpr where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; not)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (ℕ; _≤ᵇ_; _≡ᵇ_)
open import Data.Nat.Show using (show)
open import Data.String.Base using (String) renaming (_++_ to _++ₛ_)

open import HEP.Category.Fold using (NumOps)

-- Base scalar types aligned 1-to-1 with `agda-MLIR`'s `Syntax.Ty.Scalar`:
--   scalar ↔ f64,  bool ↔ i1,  index ↔ index.
data BTy : Set where
  scalar : BTy
  bool   : BTy
  index  : BTy

Ctx : Set
Ctx = List BTy

-- De Bruijn variable reference into a columnar event context `Γ`.
data Ref : Ctx → BTy → Set where
  here  : ∀ {Γ τ} → Ref (τ ∷ Γ) τ
  there : ∀ {Γ σ τ} → Ref Γ τ → Ref (σ ∷ Γ) τ

-- Standard interpretation of base types parameterized by numeric carrier `W`.
⟦_⟧ᴮ : Set → BTy → Set
⟦ W ⟧ᴮ scalar = W
⟦ W ⟧ᴮ bool   = Bool
⟦ W ⟧ᴮ index  = ℕ

-- Typed runtime environment matching a context `Γ`.
data Env (W : Set) : Ctx → Set where
  []  : Env W []
  _∷_ : ∀ {Γ τ} → ⟦ W ⟧ᴮ τ → Env W Γ → Env W (τ ∷ Γ)

infixr 5 _∷_

lookupEnv : ∀ {W Γ τ} → Env W Γ → Ref Γ τ → ⟦ W ⟧ᴮ τ
lookupEnv (x ∷ _)  here      = x
lookupEnv (_ ∷ xs) (there r) = lookupEnv xs r

-- Typed, context-indexed, inspectable expression AST.
data TExpr : Ctx → BTy → Set where
  var   : ∀ {Γ τ} → Ref Γ τ → TExpr Γ τ
  litS  : ∀ {Γ} → ℕ → TExpr Γ scalar
  litB  : ∀ {Γ} → Bool → TExpr Γ bool
  litI  : ∀ {Γ} → ℕ → TExpr Γ index
  addS  : ∀ {Γ} → TExpr Γ scalar → TExpr Γ scalar → TExpr Γ scalar
  mulS  : ∀ {Γ} → TExpr Γ scalar → TExpr Γ scalar → TExpr Γ scalar
  geI   : ∀ {Γ} → TExpr Γ index → TExpr Γ index → TExpr Γ bool
  eqI   : ∀ {Γ} → TExpr Γ index → TExpr Γ index → TExpr Γ bool
  andB  : ∀ {Γ} → TExpr Γ bool → TExpr Γ bool → TExpr Γ bool
  orB   : ∀ {Γ} → TExpr Γ bool → TExpr Γ bool → TExpr Γ bool
  notB  : ∀ {Γ} → TExpr Γ bool → TExpr Γ bool
  -- Branchless conditional (lowers to MLIR `arith.select`).
  ite   : ∀ {Γ τ} → TExpr Γ bool → TExpr Γ τ → TExpr Γ τ → TExpr Γ τ
  -- Local value-passing binding (lowers to SSA value / `Free Σ` composition).
  letIn : ∀ {Γ σ τ} → TExpr Γ σ → TExpr (σ ∷ Γ) τ → TExpr Γ τ

-- Evaluate a typed expression over any `NumOps W` (with `fromℕ` embedding).
evalTExpr
  : ∀ {W Γ τ}
  → NumOps W
  → (ℕ → W)
  → Env W Γ
  → TExpr Γ τ
  → ⟦ W ⟧ᴮ τ
evalTExpr ops fromℕ env (var r)     = lookupEnv env r
evalTExpr ops fromℕ env (litS n)    = fromℕ n
evalTExpr ops fromℕ env (litB b)    = b
evalTExpr ops fromℕ env (litI n)    = n
evalTExpr ops fromℕ env (addS a b)  = NumOps._+W_ ops (evalTExpr ops fromℕ env a) (evalTExpr ops fromℕ env b)
evalTExpr ops fromℕ env (mulS a b)  = NumOps._*W_ ops (evalTExpr ops fromℕ env a) (evalTExpr ops fromℕ env b)
evalTExpr ops fromℕ env (geI a b)   = evalTExpr ops fromℕ env b ≤ᵇ evalTExpr ops fromℕ env a
evalTExpr ops fromℕ env (eqI a b)   = evalTExpr ops fromℕ env a ≡ᵇ evalTExpr ops fromℕ env b
evalTExpr ops fromℕ env (andB a b)  = evalTExpr ops fromℕ env a ∧ evalTExpr ops fromℕ env b
evalTExpr ops fromℕ env (orB a b)   = evalTExpr ops fromℕ env a ∨ evalTExpr ops fromℕ env b
evalTExpr ops fromℕ env (notB a)    = not (evalTExpr ops fromℕ env a)
evalTExpr ops fromℕ env (ite c t f) = ifB (evalTExpr ops fromℕ env c)
                                          (evalTExpr ops fromℕ env t)
                                          (evalTExpr ops fromℕ env f)
  where
    ifB : ∀ {A : Set} → Bool → A → A → A
    ifB true  x _ = x
    ifB false _ y = y
evalTExpr ops fromℕ env (letIn e body) =
  evalTExpr ops fromℕ (evalTExpr ops fromℕ env e ∷ env) body

-- Pretty-print a typed expression as MLIR-like SSA expressions.
showTExpr : ∀ {Γ τ} → ℕ → TExpr Γ τ → String
showTExpr _ (var r)      = "%v" ++ₛ show (refIdx r)
  where
    refIdx : ∀ {Γ τ} → Ref Γ τ → ℕ
    refIdx here      = 0
    refIdx (there x) = Data.Nat.Base.suc (refIdx x)
showTExpr _ (litS n)     = show n ++ₛ ".0"
showTExpr _ (litB true)  = "true"
showTExpr _ (litB false) = "false"
showTExpr _ (litI n)     = show n
showTExpr d (addS a b)   = "(arith.addf " ++ₛ showTExpr d a ++ₛ ", " ++ₛ showTExpr d b ++ₛ ")"
showTExpr d (mulS a b)   = "(arith.mulf " ++ₛ showTExpr d a ++ₛ ", " ++ₛ showTExpr d b ++ₛ ")"
showTExpr d (geI a b)    = "(arith.cmpi sge, " ++ₛ showTExpr d a ++ₛ ", " ++ₛ showTExpr d b ++ₛ ")"
showTExpr d (eqI a b)    = "(arith.cmpi eq, " ++ₛ showTExpr d a ++ₛ ", " ++ₛ showTExpr d b ++ₛ ")"
showTExpr d (andB a b)   = "(arith.andi " ++ₛ showTExpr d a ++ₛ ", " ++ₛ showTExpr d b ++ₛ ")"
showTExpr d (orB a b)    = "(arith.ori " ++ₛ showTExpr d a ++ₛ ", " ++ₛ showTExpr d b ++ₛ ")"
showTExpr d (notB a)     = "(arith.xori " ++ₛ showTExpr d a ++ₛ ", true)"
showTExpr d (ite c t f)  =
  "(arith.select " ++ₛ showTExpr d c ++ₛ ", " ++ₛ showTExpr d t ++ₛ ", " ++ₛ showTExpr d f ++ₛ ")"
showTExpr d (letIn e b)  =
  "(let %t" ++ₛ show d ++ₛ " = " ++ₛ showTExpr d e ++ₛ " in " ++ₛ showTExpr (Data.Nat.Base.suc d) b ++ₛ ")"

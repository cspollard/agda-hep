{-# OPTIONS --without-K --safe #-}

-- Verified `Analysis → Analysis` optimization passes.
--
-- Demonstrates the payoff of a deep-embedded, `Selective` DSL with an
-- algebraic evaluator: compiler passes (constant folding, dead-branch
-- elimination, monoidal identity cleanup) carry machine-checked soundness
-- proofs directly against `HEP.Backend.Eval`!
--
-- Notice why sorting simplifications by context (`simpNat` for numeric
-- positions like `hist1D`/`withSF`, `simpBool` for boolean positions like
-- `when`/`branch`) makes the proofs dramatically cleaner — the same reason
-- `HEP.DSL.TypedExpr` enforces types statically!
module HEP.Transform.Optimize where

open import Data.Bool.Base using (Bool; true; false; _∧_; not; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Properties using (++-identityʳ)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; _+_; _*_)
open import Data.Nat.Properties using (+-identityʳ; *-identityˡ; *-identityʳ; *-zeroʳ)
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)

open import HEP.DSL.Types using (Event; weight)
open import HEP.DSL.Analysis
  using (Expr; litN; add; mul; litB; andB; notB; ite;
         Analysis; empty; _∥_; channel; when; branch; withSF; withVar; hist1D)
open import HEP.DSL.Algebra using (foldAnalysis)
open import HEP.Backend.Eval
  using (EvalCtx; mkCtx; FillRecord; mkFill; evalExpr; evalAlg; evalEvent;
         asBool; asNat; ctxEvent; ctxVar; ctxWeight)

------------------------------------------------------------------------
-- 1. Classifiers & smart constructors
------------------------------------------------------------------------

asLitN : Expr → Maybe ℕ
asLitN (litN n) = just n
asLitN _        = nothing

asLitB : Expr → Maybe Bool
asLitB (litB b) = just b
asLitB _        = nothing

isEmpty : Analysis → Bool
isEmpty empty = true
isEmpty _     = false

mkAdd : Expr → Expr → Expr
mkAdd a b with asLitN a | asLitN b
... | just 0 | _      = b
... | _      | just 0 = a
... | _      | _      = add a b

mkMul : Expr → Expr → Expr
mkMul a b with asLitN a | asLitN b
... | just 0 | _      = litN 0
... | _      | just 0 = litN 0
... | just 1 | _      = b
... | _      | just 1 = a
... | _      | _      = mul a b

mkAnd : Expr → Expr → Expr
mkAnd a b with asLitB a | asLitB b
... | just false | _          = litB false
... | just true  | _          = b
... | _          | just true  = a
... | _          | just false = litB false
... | _          | _          = andB a b

mkNot : Expr → Expr
mkNot a with asLitB a
... | just b = litB (not b)
... | _      = notB a

mkIte : Expr → Expr → Expr → Expr
mkIte c t f with asLitB c
... | just true  = t
... | just false = f
... | _          = ite c t f

-- Context-directed expression simplification (numeric vs. boolean).
simpNat : Expr → Expr
simpNat (add a b) = mkAdd (simpNat a) (simpNat b)
simpNat (mul a b) = mkMul (simpNat a) (simpNat b)
simpNat e         = e

simpBool : Expr → Expr
simpBool (andB a b) = mkAnd (simpBool a) (simpBool b)
simpBool (notB a)   = mkNot (simpBool a)
simpBool e          = e

------------------------------------------------------------------------
-- 2. Soundness of `simpNat` and `simpBool`
------------------------------------------------------------------------

private
  asLitN-sound : ∀ (e : Event ℕ) (x : Expr) (n : ℕ)
               → asLitN x ≡ just n → asNat (evalExpr e x) ≡ n
  asLitN-sound _ (litN _) _ refl = refl

  asLitB-sound : ∀ (e : Event ℕ) (x : Expr) (b : Bool)
               → asLitB x ≡ just b → asBool (evalExpr e x) ≡ b
  asLitB-sound _ (litB _) _ refl = refl

  isEmpty-sound : ∀ (a : Analysis) (ctx : EvalCtx)
                → isEmpty a ≡ true → foldAnalysis evalAlg a ctx ≡ []
  isEmpty-sound empty _ refl = refl

  andB-trueʳ : ∀ b → b ∧ true ≡ b
  andB-trueʳ true  = refl
  andB-trueʳ false = refl

  andB-falseʳ : ∀ b → b ∧ false ≡ false
  andB-falseʳ true  = refl
  andB-falseʳ false = refl

  ite-cong : ∀ {A : Set} {b₁ b₂ : Bool} {x₁ x₂ y₁ y₂ : A}
           → b₁ ≡ b₂ → x₁ ≡ x₂ → y₁ ≡ y₂
           → (if b₁ then x₁ else y₁) ≡ (if b₂ then x₂ else y₂)
  ite-cong refl refl refl = refl

  mkAdd-sound : ∀ (e : Event ℕ) (a b : Expr)
              → asNat (evalExpr e (mkAdd a b)) ≡ asNat (evalExpr e (add a b))
  mkAdd-sound e a b with asLitN a | asLitN-sound e a | asLitN b | asLitN-sound e b
  ... | just 0 | pa | _      | _  rewrite pa 0 refl = refl
  ... | just (ℕ.suc _) | _ | just 0 | pb rewrite pb 0 refl = sym (+-identityʳ _)
  ... | nothing        | _ | just 0 | pb rewrite pb 0 refl = sym (+-identityʳ _)
  ... | just (ℕ.suc _) | _ | just (ℕ.suc _) | _ = refl
  ... | just (ℕ.suc _) | _ | nothing        | _ = refl
  ... | nothing        | _ | just (ℕ.suc _) | _ = refl
  ... | nothing        | _ | nothing        | _ = refl

  mkMul-sound : ∀ (e : Event ℕ) (a b : Expr)
              → asNat (evalExpr e (mkMul a b)) ≡ asNat (evalExpr e (mul a b))
  mkMul-sound e a b with asLitN a | asLitN-sound e a | asLitN b | asLitN-sound e b
  ... | just 0 | pa | _      | _  rewrite pa 0 refl = refl
  ... | just 1 | pa | just 0 | pb rewrite pa 1 refl | pb 0 refl = refl
  ... | just (ℕ.suc (ℕ.suc _)) | _ | just 0 | pb rewrite pb 0 refl = sym (*-zeroʳ (asNat (evalExpr e a)))
  ... | nothing                | _ | just 0 | pb rewrite pb 0 refl = sym (*-zeroʳ (asNat (evalExpr e a)))
  ... | just 1 | pa | just (ℕ.suc _) | _ rewrite pa 1 refl = sym (*-identityˡ _)
  ... | just 1 | pa | nothing        | _ rewrite pa 1 refl = sym (*-identityˡ _)
  ... | just (ℕ.suc (ℕ.suc _)) | _ | just 1 | pb rewrite pb 1 refl = sym (*-identityʳ _)
  ... | nothing                | _ | just 1 | pb rewrite pb 1 refl = sym (*-identityʳ _)
  ... | just (ℕ.suc (ℕ.suc _)) | _ | just (ℕ.suc (ℕ.suc _)) | _ = refl
  ... | just (ℕ.suc (ℕ.suc _)) | _ | nothing                | _ = refl
  ... | nothing                | _ | just (ℕ.suc (ℕ.suc _)) | _ = refl
  ... | nothing                | _ | nothing                | _ = refl

  mkAnd-sound : ∀ (e : Event ℕ) (a b : Expr)
              → asBool (evalExpr e (mkAnd a b)) ≡ asBool (evalExpr e (andB a b))
  mkAnd-sound e a b with asLitB a | asLitB-sound e a | asLitB b | asLitB-sound e b
  ... | just false | pa | _          | _  rewrite pa false refl = refl
  ... | just true  | pa | _          | _  rewrite pa true  refl = refl
  ... | nothing    | _  | just true  | pb rewrite pb true  refl = sym (andB-trueʳ _)
  ... | nothing    | _  | just false | pb rewrite pb false refl = sym (andB-falseʳ _)
  ... | nothing    | _  | nothing    | _  = refl

  mkNot-sound : ∀ (e : Event ℕ) (a : Expr)
              → asBool (evalExpr e (mkNot a)) ≡ asBool (evalExpr e (notB a))
  mkNot-sound e a with asLitB a | asLitB-sound e a
  ... | just b | pa rewrite pa b refl = refl
  ... | nothing | _ = refl

simpNat-sound : ∀ (e : Event ℕ) (x : Expr)
              → asNat (evalExpr e (simpNat x)) ≡ asNat (evalExpr e x)
simpNat-sound e (add a b) =
  trans (mkAdd-sound e (simpNat a) (simpNat b))
        (cong₂ _+_ (simpNat-sound e a) (simpNat-sound e b))
simpNat-sound e (mul a b) =
  trans (mkMul-sound e (simpNat a) (simpNat b))
        (cong₂ _*_ (simpNat-sound e a) (simpNat-sound e b))
simpNat-sound _ (litN _)       = refl
simpNat-sound _ Expr.varPt     = refl
simpNat-sound _ Expr.varNJets  = refl
simpNat-sound _ (litB _)       = refl
simpNat-sound _ Expr.varTrig   = refl
simpNat-sound _ Expr.varBarrel = refl
simpNat-sound _ (Expr.ge _ _)  = refl
simpNat-sound _ (Expr.eqN _ _) = refl
simpNat-sound _ (andB _ _)     = refl
simpNat-sound _ (notB _)       = refl
simpNat-sound _ (ite _ _ _)    = refl

simpBool-sound : ∀ (e : Event ℕ) (x : Expr)
               → asBool (evalExpr e (simpBool x)) ≡ asBool (evalExpr e x)
simpBool-sound e (andB a b) =
  trans (mkAnd-sound e (simpBool a) (simpBool b))
        (cong₂ _∧_ (simpBool-sound e a) (simpBool-sound e b))
simpBool-sound e (notB a) =
  trans (mkNot-sound e (simpBool a))
        (cong not (simpBool-sound e a))
simpBool-sound _ (litN _)       = refl
simpBool-sound _ Expr.varPt     = refl
simpBool-sound _ Expr.varNJets  = refl
simpBool-sound _ (add _ _)      = refl
simpBool-sound _ (mul _ _)      = refl
simpBool-sound _ (litB _)       = refl
simpBool-sound _ Expr.varTrig   = refl
simpBool-sound _ Expr.varBarrel = refl
simpBool-sound _ (Expr.ge _ _)  = refl
simpBool-sound _ (Expr.eqN _ _) = refl
simpBool-sound _ (ite _ _ _)    = refl

------------------------------------------------------------------------
-- 3. Selective dead-branch elimination & monoidal identity cleanup
------------------------------------------------------------------------

mkPar : Analysis → Analysis → Analysis
mkPar a b with isEmpty a | isEmpty b
... | true  | _     = b
... | _     | true  = a
... | false | false = a ∥ b

mkWhen : Expr → Analysis → Analysis
mkWhen c a with asLitB (simpBool c)
... | just true  = a
... | just false = empty
... | nothing    = when (simpBool c) a

mkBranch : Expr → Analysis → Analysis → Analysis
mkBranch c t f with asLitB (simpBool c)
... | just true  = t
... | just false = f
... | nothing    = branch (simpBool c) t f

mkChan : String → Analysis → Analysis
mkChan s a with isEmpty a
... | true  = empty
... | false = channel s a

mkSF : ℕ → Expr → Analysis → Analysis
mkSF k w a with isEmpty a
... | true  = empty
... | false = withSF k (simpNat w) a

mkVar : ℕ → Analysis → Analysis
mkVar v a with isEmpty a
... | true  = empty
... | false = withVar v a

deadBranchElim : Analysis → Analysis
deadBranchElim empty          = empty
deadBranchElim (a ∥ b)        = mkPar (deadBranchElim a) (deadBranchElim b)
deadBranchElim (channel s a)  = mkChan s (deadBranchElim a)
deadBranchElim (when c a)     = mkWhen c (deadBranchElim a)
deadBranchElim (branch c t f) = mkBranch c (deadBranchElim t) (deadBranchElim f)
deadBranchElim (withSF k w a) = mkSF k w (deadBranchElim a)
deadBranchElim (withVar v a)  = mkVar v (deadBranchElim a)
deadBranchElim (hist1D s n e) = hist1D s n (simpNat e)

------------------------------------------------------------------------
-- 4. Machine-checked soundness of `deadBranchElim`
------------------------------------------------------------------------

private
  evalCtx : Analysis → EvalCtx → List FillRecord
  evalCtx = foldAnalysis evalAlg

  mkPar-sound : ∀ (a b : Analysis) (ctx : EvalCtx)
              → evalCtx (mkPar a b) ctx ≡ evalCtx (a ∥ b) ctx
  mkPar-sound a b ctx with isEmpty a | isEmpty-sound a ctx | isEmpty b | isEmpty-sound b ctx
  ... | true  | pa | _     | _  rewrite pa refl = refl
  ... | false | _  | true  | pb rewrite pb refl = sym (++-identityʳ (evalCtx a ctx))
  ... | false | _  | false | _  = refl

  mkWhen-sound : ∀ (c : Expr) (a : Analysis) (ctx : EvalCtx)
               → evalCtx (mkWhen c a) ctx ≡ evalCtx (when c a) ctx
  mkWhen-sound c a ctx with asLitB (simpBool c) | asLitB-sound (ctxEvent ctx) (simpBool c) | simpBool-sound (ctxEvent ctx) c
  ... | just true  | pl | ps rewrite sym ps | pl true  refl = refl
  ... | just false | pl | ps rewrite sym ps | pl false refl = refl
  ... | nothing    | _  | ps rewrite sym ps = refl

  mkBranch-sound : ∀ (c : Expr) (t f : Analysis) (ctx : EvalCtx)
                 → evalCtx (mkBranch c t f) ctx ≡ evalCtx (branch c t f) ctx
  mkBranch-sound c t f ctx with asLitB (simpBool c) | asLitB-sound (ctxEvent ctx) (simpBool c) | simpBool-sound (ctxEvent ctx) c
  ... | just true  | pl | ps rewrite sym ps | pl true  refl = refl
  ... | just false | pl | ps rewrite sym ps | pl false refl = refl
  ... | nothing    | _  | ps rewrite sym ps = refl

  mkChan-sound : ∀ (s : String) (a : Analysis) (ctx : EvalCtx)
               → evalCtx (mkChan s a) ctx ≡ evalCtx (channel s a) ctx
  mkChan-sound s a ctx with isEmpty a | isEmpty-sound a _
  ... | true  | pa = sym (pa refl)
  ... | false | _  = refl

  mkSF-sound : ∀ (k : ℕ) (w : Expr) (a : Analysis) (ctx : EvalCtx)
             → evalCtx (mkSF k w a) ctx ≡ evalCtx (withSF k w a) ctx
  mkSF-sound k w a ctx with isEmpty a | isEmpty-sound a _
  ... | true  | pa = sym (pa refl)
  ... | false | _  rewrite simpNat-sound (ctxEvent ctx) w = refl

  mkVar-sound : ∀ (v : ℕ) (a : Analysis) (ctx : EvalCtx)
              → evalCtx (mkVar v a) ctx ≡ evalCtx (withVar v a) ctx
  mkVar-sound v a ctx with isEmpty a | isEmpty-sound a _
  ... | true  | pa = sym (pa refl)
  ... | false | _  = refl

deadBranchElim-sound-ctx
  : ∀ (a : Analysis) (ctx : EvalCtx)
  → evalCtx (deadBranchElim a) ctx ≡ evalCtx a ctx
deadBranchElim-sound-ctx empty ctx = refl
deadBranchElim-sound-ctx (a ∥ b) ctx =
  trans (mkPar-sound (deadBranchElim a) (deadBranchElim b) ctx)
        (cong₂ _++_
               (deadBranchElim-sound-ctx a ctx)
               (deadBranchElim-sound-ctx b ctx))
deadBranchElim-sound-ctx (channel s a) ctx =
  trans (mkChan-sound s (deadBranchElim a) ctx)
        (deadBranchElim-sound-ctx a _)
deadBranchElim-sound-ctx (when c a) ctx =
  trans (mkWhen-sound c (deadBranchElim a) ctx)
        (ite-cong {b₁ = asBool (evalExpr (ctxEvent ctx) c)} {y₁ = []} refl (deadBranchElim-sound-ctx a ctx) refl)
deadBranchElim-sound-ctx (branch c t f) ctx =
  trans (mkBranch-sound c (deadBranchElim t) (deadBranchElim f) ctx)
        (ite-cong refl (deadBranchElim-sound-ctx t ctx) (deadBranchElim-sound-ctx f ctx))
deadBranchElim-sound-ctx (withSF k w a) ctx =
  trans (mkSF-sound k w (deadBranchElim a) ctx)
        (deadBranchElim-sound-ctx a _)
deadBranchElim-sound-ctx (withVar v a) ctx =
  trans (mkVar-sound v (deadBranchElim a) ctx)
        (deadBranchElim-sound-ctx a _)
deadBranchElim-sound-ctx (hist1D s n e) ctx =
  cong (λ v → mkFill _ (ctxVar ctx) n v (ctxWeight ctx) ∷ [])
       (simpNat-sound (ctxEvent ctx) e)

-- Top-level theorem: `deadBranchElim` preserves `evalEvent` on EVERY event.
deadBranchElim-sound
  : ∀ (a : Analysis) (e : Event ℕ)
  → evalEvent (deadBranchElim a) e ≡ evalEvent a e
deadBranchElim-sound a e = deadBranchElim-sound-ctx a (mkCtx e "" (weight e) nothing)

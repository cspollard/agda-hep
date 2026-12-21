{-# OPTIONS --without-K --safe #-}

-- Verified `Analysis → Analysis` optimization passes.
--
-- Constant folding, dead-branch elimination and monoidal identity cleanup,
-- with machine-checked soundness against `HEP.Backend.Eval`. Because `Expr`
-- is typed, `simp` preserves the value of every expression on the nose.
module HEP.Transform.Optimize where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; not; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Properties using (++-identityʳ)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ)
open import Data.Product using (Σ; _,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_)
open import Data.Rational.Properties
  using (_≟_; +-identityˡ; +-identityʳ; *-identityˡ; *-identityʳ; *-zeroˡ; *-zeroʳ)
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary.Decidable.Core using (yes; no)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Algebra using (foldAnalysis)
open import HEP.Backend.Eval

private
  variable
    Γ : Schema
    τ : BTy

------------------------------------------------------------------------
-- 1. Classifiers (each returns the semantic fact it establishes)
------------------------------------------------------------------------

constant? : (c : ℚ) (e : Expr Γ num) → Maybe (∀ r → evalExpr r e ≡ c)
constant? c (lit d) with toℚ d ≟ c
... | yes p = just (λ _ → p)
... | no  _ = nothing
constant? _ _ = nothing

literalB? : (e : Expr Γ bool) → Maybe (Σ Bool λ b → ∀ r → evalExpr r e ≡ b)
literalB? (litB b) = just (b , λ _ → refl)
literalB? _        = nothing

------------------------------------------------------------------------
-- 2. Smart constructors, each with its soundness lemma
------------------------------------------------------------------------

mkAdd : Expr Γ num → Expr Γ num → Expr Γ num
mkAdd a b with constant? 0ℚ a | constant? 0ℚ b
... | just _  | _       = b
... | nothing | just _  = a
... | nothing | nothing = add a b

mkAdd-sound : ∀ (a b : Expr Γ num) r
            → evalExpr r (mkAdd a b) ≡ evalExpr r a + evalExpr r b
mkAdd-sound a b r with constant? 0ℚ a | constant? 0ℚ b
... | just pa | _       = sym (trans (cong (_+ evalExpr r b) (pa r)) (+-identityˡ (evalExpr r b)))
... | nothing | just pb = sym (trans (cong (evalExpr r a +_) (pb r)) (+-identityʳ (evalExpr r a)))
... | nothing | nothing = refl

mkMul : Expr Γ num → Expr Γ num → Expr Γ num
mkMul a b with constant? 0ℚ a | constant? 0ℚ b | constant? 1ℚ a | constant? 1ℚ b
... | just _  | _       | _       | _       = a
... | nothing | just _  | _       | _       = b
... | nothing | nothing | just _  | _       = b
... | nothing | nothing | nothing | just _  = a
... | nothing | nothing | nothing | nothing = mul a b

mkMul-sound : ∀ (a b : Expr Γ num) r
            → evalExpr r (mkMul a b) ≡ evalExpr r a * evalExpr r b
mkMul-sound a b r
  with constant? 0ℚ a | constant? 0ℚ b | constant? 1ℚ a | constant? 1ℚ b
... | just pa | _ | _ | _ =
  trans (pa r) (sym (trans (cong (_* evalExpr r b) (pa r)) (*-zeroˡ (evalExpr r b))))
... | nothing | just pb | _ | _ =
  trans (pb r) (sym (trans (cong (evalExpr r a *_) (pb r)) (*-zeroʳ (evalExpr r a))))
... | nothing | nothing | just pa | _ =
  sym (trans (cong (_* evalExpr r b) (pa r)) (*-identityˡ (evalExpr r b)))
... | nothing | nothing | nothing | just pb =
  sym (trans (cong (evalExpr r a *_) (pb r)) (*-identityʳ (evalExpr r a)))
... | nothing | nothing | nothing | nothing = refl

mkAnd : Expr Γ bool → Expr Γ bool → Expr Γ bool
mkAnd a b with literalB? a | literalB? b
... | just (false , _) | _                = a
... | just (true  , _) | _                = b
... | nothing          | just (true  , _) = a
... | nothing          | just (false , _) = b
... | nothing          | nothing          = andB a b

mkAnd-sound : ∀ (a b : Expr Γ bool) r
            → evalExpr r (mkAnd a b) ≡ evalExpr r a ∧ evalExpr r b
mkAnd-sound a b r with literalB? a | literalB? b
... | just (false , pa) | _ rewrite pa r = refl
... | just (true  , pa) | _ rewrite pa r = refl
... | nothing | just (true  , pb) rewrite pb r = sym (∧-true _)
  where ∧-true : ∀ x → x ∧ true ≡ x
        ∧-true true  = refl
        ∧-true false = refl
... | nothing | just (false , pb) rewrite pb r = sym (∧-false _)
  where ∧-false : ∀ x → x ∧ false ≡ false
        ∧-false true  = refl
        ∧-false false = refl
... | nothing | nothing = refl

mkNot : Expr Γ bool → Expr Γ bool
mkNot a with literalB? a
... | just (b , _) = litB (not b)
... | nothing      = notB a

mkNot-sound : ∀ (a : Expr Γ bool) r → evalExpr r (mkNot a) ≡ not (evalExpr r a)
mkNot-sound a r with literalB? a
... | just (b , p) = cong not (sym (p r))
... | nothing      = refl

------------------------------------------------------------------------
-- 3. Expression simplification
------------------------------------------------------------------------

simp : Expr Γ τ → Expr Γ τ
simp (add a b)   = mkAdd (simp a) (simp b)
simp (mul a b)   = mkMul (simp a) (simp b)
simp (andB a b)  = mkAnd (simp a) (simp b)
simp (notB a)    = mkNot (simp a)
simp e           = e

simp-sound : ∀ (e : Expr Γ τ) r → evalExpr r (simp e) ≡ evalExpr r e
simp-sound (add a b) r =
  trans (mkAdd-sound (simp a) (simp b) r)
        (cong₂ _+_ (simp-sound a r) (simp-sound b r))
simp-sound (mul a b) r =
  trans (mkMul-sound (simp a) (simp b) r)
        (cong₂ _*_ (simp-sound a r) (simp-sound b r))
simp-sound (andB a b) r =
  trans (mkAnd-sound (simp a) (simp b) r)
        (cong₂ _∧_ (simp-sound a r) (simp-sound b r))
simp-sound (notB a) r =
  trans (mkNot-sound (simp a) r) (cong not (simp-sound a r))
simp-sound (col _)     _ = refl
simp-sound (lit _)     _ = refl
simp-sound (litB _)    _ = refl
simp-sound (ge _ _)    _ = refl
simp-sound (eqN _ _)   _ = refl
simp-sound (orB _ _)   _ = refl
simp-sound (ite _ _ _) _ = refl

------------------------------------------------------------------------
-- 4. Selective dead-branch elimination & monoidal identity cleanup
------------------------------------------------------------------------

isEmpty : Analysis Γ → Bool
isEmpty empty = true
isEmpty _     = false

mkPar : Analysis Γ → Analysis Γ → Analysis Γ
mkPar a b with isEmpty a | isEmpty b
... | true  | _     = b
... | _     | true  = a
... | false | false = a ∥ b

mkWhen : Expr Γ bool → Analysis Γ → Analysis Γ
mkWhen c a with literalB? (simp c)
... | just (true  , _) = a
... | just (false , _) = empty
... | nothing          = when (simp c) a

mkBranch : Expr Γ bool → Analysis Γ → Analysis Γ → Analysis Γ
mkBranch c t f with literalB? (simp c)
... | just (true  , _) = t
... | just (false , _) = f
... | nothing          = branch (simp c) t f

mkChan : String → Analysis Γ → Analysis Γ
mkChan s a with isEmpty a
... | true  = empty
... | false = channel s a

mkSF : ℕ → Expr Γ num → Analysis Γ → Analysis Γ
mkSF k w a with isEmpty a
... | true  = empty
... | false = withSF k (simp w) a

mkVar : ℕ → Analysis Γ → Analysis Γ
mkVar v a with isEmpty a
... | true  = empty
... | false = withVar v a

deadBranchElim : Analysis Γ → Analysis Γ
deadBranchElim empty          = empty
deadBranchElim (a ∥ b)        = mkPar (deadBranchElim a) (deadBranchElim b)
deadBranchElim (channel s a)  = mkChan s (deadBranchElim a)
deadBranchElim (when c a)     = mkWhen c (deadBranchElim a)
deadBranchElim (branch c t f) = mkBranch c (deadBranchElim t) (deadBranchElim f)
deadBranchElim (withSF k w a) = mkSF k w (deadBranchElim a)
deadBranchElim (withVar v a)  = mkVar v (deadBranchElim a)
deadBranchElim (hist1D s x e) = hist1D s x (simp e)

------------------------------------------------------------------------
-- 5. Machine-checked soundness of `deadBranchElim`
------------------------------------------------------------------------

private
  evalCtx : Analysis Γ → EvalCtx Γ → List FillRecord
  evalCtx = foldAnalysis evalAlg

  isEmpty-sound : ∀ (a : Analysis Γ) (ctx : EvalCtx Γ)
                → isEmpty a ≡ true → evalCtx a ctx ≡ []
  isEmpty-sound empty _ refl = refl

  ite-cong : ∀ {A : Set} {b₁ b₂ : Bool} {x₁ x₂ y₁ y₂ : A}
           → b₁ ≡ b₂ → x₁ ≡ x₂ → y₁ ≡ y₂
           → (if b₁ then x₁ else y₁) ≡ (if b₂ then x₂ else y₂)
  ite-cong refl refl refl = refl

  mkPar-sound : ∀ (a b : Analysis Γ) ctx
              → evalCtx (mkPar a b) ctx ≡ evalCtx (a ∥ b) ctx
  mkPar-sound a b ctx with isEmpty a | isEmpty-sound a ctx | isEmpty b | isEmpty-sound b ctx
  ... | true  | pa | _     | _  rewrite pa refl = refl
  ... | false | _  | true  | pb rewrite pb refl = sym (++-identityʳ (evalCtx a ctx))
  ... | false | _  | false | _  = refl

  mkWhen-sound : ∀ (c : Expr Γ bool) (a : Analysis Γ) ctx
               → evalCtx (mkWhen c a) ctx ≡ evalCtx (when c a) ctx
  mkWhen-sound c a ctx with literalB? (simp c) | simp-sound c (ctxRow ctx)
  ... | just (true  , p) | s rewrite sym s | p (ctxRow ctx) = refl
  ... | just (false , p) | s rewrite sym s | p (ctxRow ctx) = refl
  ... | nothing          | s rewrite s = refl

  mkBranch-sound : ∀ (c : Expr Γ bool) (t f : Analysis Γ) ctx
                 → evalCtx (mkBranch c t f) ctx ≡ evalCtx (branch c t f) ctx
  mkBranch-sound c t f ctx with literalB? (simp c) | simp-sound c (ctxRow ctx)
  ... | just (true  , p) | s rewrite sym s | p (ctxRow ctx) = refl
  ... | just (false , p) | s rewrite sym s | p (ctxRow ctx) = refl
  ... | nothing          | s rewrite s = refl

  mkChan-sound : ∀ (s : String) (a : Analysis Γ) ctx
               → evalCtx (mkChan s a) ctx ≡ evalCtx (channel s a) ctx
  mkChan-sound s a ctx with isEmpty a | isEmpty-sound a _
  ... | true  | pa = sym (pa refl)
  ... | false | _  = refl

  mkSF-sound : ∀ (k : ℕ) (w : Expr Γ num) (a : Analysis Γ) ctx
             → evalCtx (mkSF k w a) ctx ≡ evalCtx (withSF k w a) ctx
  mkSF-sound k w a ctx with isEmpty a | isEmpty-sound a _
  ... | true  | pa = sym (pa refl)
  ... | false | _  rewrite simp-sound w (ctxRow ctx) = refl

  mkVar-sound : ∀ (v : ℕ) (a : Analysis Γ) ctx
              → evalCtx (mkVar v a) ctx ≡ evalCtx (withVar v a) ctx
  mkVar-sound v a ctx with isEmpty a | isEmpty-sound a _
  ... | true  | pa = sym (pa refl)
  ... | false | _  = refl

deadBranchElim-sound-ctx
  : ∀ (a : Analysis Γ) (ctx : EvalCtx Γ)
  → foldAnalysis evalAlg (deadBranchElim a) ctx ≡ foldAnalysis evalAlg a ctx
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
        (ite-cong {b₁ = evalExpr (ctxRow ctx) c} {y₁ = []} refl (deadBranchElim-sound-ctx a ctx) refl)
deadBranchElim-sound-ctx (branch c t f) ctx =
  trans (mkBranch-sound c (deadBranchElim t) (deadBranchElim f) ctx)
        (ite-cong refl (deadBranchElim-sound-ctx t ctx) (deadBranchElim-sound-ctx f ctx))
deadBranchElim-sound-ctx (withSF k w a) ctx =
  trans (mkSF-sound k w (deadBranchElim a) ctx)
        (deadBranchElim-sound-ctx a _)
deadBranchElim-sound-ctx (withVar v a) ctx =
  trans (mkVar-sound v (deadBranchElim a) ctx)
        (deadBranchElim-sound-ctx a _)
deadBranchElim-sound-ctx (hist1D s x e) ctx =
  cong (λ v → mkFill _ (ctxVar ctx) x v (ctxWeight ctx) ∷ [])
       (simp-sound e (ctxRow ctx))

-- Top-level theorem: `deadBranchElim` preserves `evalEvent` on EVERY event.
deadBranchElim-sound
  : ∀ (a : Analysis Γ) (e : Event Γ)
  → evalEvent (deadBranchElim a) e ≡ evalEvent a e
deadBranchElim-sound a e = deadBranchElim-sound-ctx a (mkCtx (row e) "" (weight e) nothing)

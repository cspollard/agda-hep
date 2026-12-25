{-# OPTIONS --without-K --safe #-}

-- Verified `Analysis → Analysis` optimization passes.
--
-- Constant folding, dead-branch elimination and monoidal identity cleanup,
-- with machine-checked soundness against `HEP.Backend.Eval`. Because `Expr`
-- is typed, `simp` preserves the value of every expression on the nose.
module HEP.Transform.Optimize where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; not; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Properties using (++-identityʳ; concatMap-cong)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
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
open import HEP.DSL.Point using (active)
open import HEP.DSL.Variations using (universes)
open import HEP.Backend.Eval
open import HEP.DSL.Generators
open import HEP.Semantics using (eval-keep; eval-within; eval-weigh)
open import HEP.Semantics.Generators using (gen)

open FreeAnalyses using (leaf; act)

private
  variable
    Γ Δ : Schema
    τ : BTy

------------------------------------------------------------------------
-- 1. Classifiers (each returns the semantic fact it establishes)
------------------------------------------------------------------------

constant? : (c : ℚ) (e : Expr Γ num) → Maybe (∀ u r → evalExpr u r e ≡ c)
constant? c (lit d) with toℚ d ≟ c
... | yes p = just (λ _ _ → p)
... | no  _ = nothing
constant? _ _ = nothing

literalB? : (e : Expr Γ bool) → Maybe (Σ Bool λ b → ∀ u r → evalExpr u r e ≡ b)
literalB? (litB b) = just (b , λ _ _ → refl)
literalB? _        = nothing

------------------------------------------------------------------------
-- 2. Smart constructors, each with its soundness lemma
------------------------------------------------------------------------

mkAdd : Expr Γ num → Expr Γ num → Expr Γ num
mkAdd a b with constant? 0ℚ a | constant? 0ℚ b
... | just _  | _       = b
... | nothing | just _  = a
... | nothing | nothing = add a b

mkAdd-sound : ∀ (a b : Expr Γ num) u r
            → evalExpr u r (mkAdd a b) ≡ evalExpr u r a + evalExpr u r b
mkAdd-sound a b u r with constant? 0ℚ a | constant? 0ℚ b
... | just pa | _       = sym (trans (cong (_+ evalExpr u r b) (pa u r)) (+-identityˡ (evalExpr u r b)))
... | nothing | just pb = sym (trans (cong (evalExpr u r a +_) (pb u r)) (+-identityʳ (evalExpr u r a)))
... | nothing | nothing = refl

mkMul : Expr Γ num → Expr Γ num → Expr Γ num
mkMul a b with constant? 0ℚ a | constant? 0ℚ b | constant? 1ℚ a | constant? 1ℚ b
... | just _  | _       | _       | _       = a
... | nothing | just _  | _       | _       = b
... | nothing | nothing | just _  | _       = b
... | nothing | nothing | nothing | just _  = a
... | nothing | nothing | nothing | nothing = mul a b

mkMul-sound : ∀ (a b : Expr Γ num) u r
            → evalExpr u r (mkMul a b) ≡ evalExpr u r a * evalExpr u r b
mkMul-sound a b u r
  with constant? 0ℚ a | constant? 0ℚ b | constant? 1ℚ a | constant? 1ℚ b
... | just pa | _ | _ | _ =
  trans (pa u r) (sym (trans (cong (_* evalExpr u r b) (pa u r)) (*-zeroˡ (evalExpr u r b))))
... | nothing | just pb | _ | _ =
  trans (pb u r) (sym (trans (cong (evalExpr u r a *_) (pb u r)) (*-zeroʳ (evalExpr u r a))))
... | nothing | nothing | just pa | _ =
  sym (trans (cong (_* evalExpr u r b) (pa u r)) (*-identityˡ (evalExpr u r b)))
... | nothing | nothing | nothing | just pb =
  sym (trans (cong (evalExpr u r a *_) (pb u r)) (*-identityʳ (evalExpr u r a)))
... | nothing | nothing | nothing | nothing = refl

mkAnd : Expr Γ bool → Expr Γ bool → Expr Γ bool
mkAnd a b with literalB? a | literalB? b
... | just (false , _) | _                = a
... | just (true  , _) | _                = b
... | nothing          | just (true  , _) = a
... | nothing          | just (false , _) = b
... | nothing          | nothing          = andB a b

mkAnd-sound : ∀ (a b : Expr Γ bool) u r
            → evalExpr u r (mkAnd a b) ≡ evalExpr u r a ∧ evalExpr u r b
mkAnd-sound a b u r with literalB? a | literalB? b
... | just (false , pa) | _ rewrite pa u r = refl
... | just (true  , pa) | _ rewrite pa u r = refl
... | nothing | just (true  , pb) rewrite pb u r = sym (∧-true _)
  where ∧-true : ∀ x → x ∧ true ≡ x
        ∧-true true  = refl
        ∧-true false = refl
... | nothing | just (false , pb) rewrite pb u r = sym (∧-false _)
  where ∧-false : ∀ x → x ∧ false ≡ false
        ∧-false true  = refl
        ∧-false false = refl
... | nothing | nothing = refl

mkNot : Expr Γ bool → Expr Γ bool
mkNot a with literalB? a
... | just (b , _) = litB (not b)
... | nothing      = notB a

mkNot-sound : ∀ (a : Expr Γ bool) u r → evalExpr u r (mkNot a) ≡ not (evalExpr u r a)
mkNot-sound a u r with literalB? a
... | just (b , p) = cong not (sym (p u r))
... | nothing      = refl

------------------------------------------------------------------------
-- 3. Expression simplification
------------------------------------------------------------------------

simp : Expr Γ τ → Expr Γ τ
simp (add a b)   = mkAdd (simp a) (simp b)
simp (mul a b)   = mkMul (simp a) (simp b)
simp (andB a b)  = mkAnd (simp a) (simp b)
simp (notB a)    = mkNot (simp a)
simp (varied p s a b) = varied p s (simp a) (simp b)
simp e           = e

simp-sound : ∀ (e : Expr Γ τ) u r → evalExpr u r (simp e) ≡ evalExpr u r e
simp-sound (add a b) u r =
  trans (mkAdd-sound (simp a) (simp b) u r)
        (cong₂ _+_ (simp-sound a u r) (simp-sound b u r))
simp-sound (mul a b) u r =
  trans (mkMul-sound (simp a) (simp b) u r)
        (cong₂ _*_ (simp-sound a u r) (simp-sound b u r))
simp-sound (andB a b) u r =
  trans (mkAnd-sound (simp a) (simp b) u r)
        (cong₂ _∧_ (simp-sound a u r) (simp-sound b u r))
simp-sound (notB a) u r =
  trans (mkNot-sound (simp a) u r) (cong not (simp-sound a u r))
simp-sound (varied p s a b) u r =
  cong₂ (λ x y → if active u p s then y else x) (simp-sound a u r) (simp-sound b u r)
simp-sound (col _)     _ _ = refl
simp-sound (fold _ _ _ _ _) _ _ = refl
simp-sound (lit _)     _ _ = refl
simp-sound (litB _)    _ _ = refl
simp-sound (ge _ _)    _ _ = refl
simp-sound (eqN _ _)   _ _ = refl
simp-sound (orB _ _)   _ _ = refl
simp-sound (ite _ _ _) _ _ = refl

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

mkGuard : Expr Γ bool → Analysis Γ → Analysis Γ
mkGuard c a with literalB? (simp c)
... | just (true  , _) = a
... | just (false , _) = empty
... | nothing          = guard (simp c) a

-- A count of a constant condition is dropped: rewrites preserve fills only.
mkTally : String → Expr Γ bool → Analysis Γ
mkTally n c with literalB? (simp c)
... | just _  = empty
... | nothing = tally n (simp c)

mkChan : String → Analysis Γ → Analysis Γ
mkChan s a with isEmpty a
... | true  = empty
... | false = channel s a

mkSF : String → Expr Γ num → Analysis Γ → Analysis Γ
mkSF k w a with isEmpty a
... | true  = empty
... | false = withSF k (simp w) a

private
  -- The generators an empty body removes, or that have more to simplify. Any
  -- other keeps its place above the simplified body, which is always sound.
  data Pruned : Gen Γ Δ → Set where
    pruneᵏ : (c : Expr Γ bool) → Pruned (keepᵍ c)
    pruneᶜ : (s : String) → Pruned (withinᵍ {Γ} s)
    pruneʷ : (k : String) (w : Expr Γ num) → Pruned (weighᵍ k w)

  pruned? : (g : Gen Γ Δ) → Maybe (Pruned g)
  pruned? (keepᵍ c)    = just (pruneᵏ c)
  pruned? (withinᵍ s)  = just (pruneᶜ s)
  pruned? (weighᵍ k w) = just (pruneʷ k w)
  pruned? _            = nothing

  prune : {g : Gen Γ Δ} → Pruned g → Analysis Δ → Analysis Γ
  prune (pruneᵏ c)   = mkGuard c
  prune (pruneᶜ s)   = mkChan s
  prune (pruneʷ k w) = mkSF k w

  mkAct : Gen Γ Δ → Analysis Δ → Analysis Γ
  mkAct g a = maybe′ (λ v → prune v a) (act g a) (pruned? g)

  -- A histogram's observable is simplified, and a count of a constant condition
  -- dropped. Any other leaf is left as it is.
  data Simplified : Leaf Γ → Set where
    simpʰ : (n : String) (x : Axis) (e : Expr Γ num) → Simplified (histᵍ n x e)
    simpᵗ : (n : String) (c : Expr Γ bool) → Simplified (tallyᵍ n c)

  simplified? : (l : Leaf Γ) → Maybe (Simplified l)
  simplified? (histᵍ n x e) = just (simpʰ n x e)
  simplified? (tallyᵍ n c)  = just (simpᵗ n c)
  simplified? (foldᵍ _ _ _) = nothing

  simplifyᵛ : {l : Leaf Γ} → Simplified l → Analysis Γ
  simplifyᵛ (simpʰ n x e) = hist1D n x (simp e)
  simplifyᵛ (simpᵗ n c)   = mkTally n c

  mkLeaf : Leaf Γ → Analysis Γ
  mkLeaf l = maybe′ simplifyᵛ (leaf l) (simplified? l)

deadBranchElim : Analysis Γ → Analysis Γ
deadBranchElim empty     = empty
deadBranchElim (a ∥ b)   = mkPar (deadBranchElim a) (deadBranchElim b)
deadBranchElim (leaf l)  = mkLeaf l
deadBranchElim (act g a) = mkAct g (deadBranchElim a)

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

  mkGuard-sound : ∀ (c : Expr Γ bool) (a : Analysis Γ) ctx
                → evalCtx (mkGuard c a) ctx ≡ evalCtx (guard c a) ctx
  mkGuard-sound c a ctx with literalB? (simp c) | simp-sound c (ctxVar ctx) (ctxRow ctx)
  ... | just (true  , p) | s =
    sym (trans (eval-keep c a ctx)
               (cong (λ b → if b then evalCtx a ctx else []) (trans (sym s) (p (ctxVar ctx) (ctxRow ctx)))))
  ... | just (false , p) | s =
    sym (trans (eval-keep c a ctx)
               (cong (λ b → if b then evalCtx a ctx else []) (trans (sym s) (p (ctxVar ctx) (ctxRow ctx)))))
  ... | nothing          | s =
    trans (eval-keep (simp c) a ctx)
      (trans (cong (λ b → if b then evalCtx a ctx else []) s) (sym (eval-keep c a ctx)))

  mkTally-sound : ∀ n (c : Expr Γ bool) ctx → evalCtx (mkTally n c) ctx ≡ []
  mkTally-sound n c ctx with literalB? (simp c)
  ... | just _  = refl
  ... | nothing = refl

  mkChan-sound : ∀ (s : String) (a : Analysis Γ) ctx
               → evalCtx (mkChan s a) ctx ≡ evalCtx (channel s a) ctx
  mkChan-sound s a ctx with isEmpty a | isEmpty-sound a (record ctx { ctxPath = joinPath (ctxPath ctx) s })
  ... | true  | pa = sym (trans (eval-within s a ctx) (pa refl))
  ... | false | _  = refl

  mkSF-sound : ∀ (k : String) (w : Expr Γ num) (a : Analysis Γ) ctx
             → evalCtx (mkSF k w a) ctx ≡ evalCtx (withSF k w a) ctx
  mkSF-sound k w a ctx
    with isEmpty a
       | isEmpty-sound a (record ctx { ctxWeight = ctxWeight ctx * evalIn ctx w })
  ... | true  | pa = sym (trans (eval-weigh k w a ctx) (pa refl))
  ... | false | _  =
    trans (eval-weigh k (simp w) a ctx)
      (trans (cong (λ x → evalCtx a (record ctx { ctxWeight = ctxWeight ctx * x }))
                   (simp-sound w (ctxVar ctx) (ctxRow ctx)))
             (sym (eval-weigh k w a ctx)))

  mkAct-sound : ∀ {Δ} (g : Gen Γ Δ) (a : Analysis Δ) ctx
              → evalCtx (mkAct g a) ctx ≡ evalCtx (act g a) ctx
  mkAct-sound g a ctx with pruned? g
  ... | just (pruneᵏ c)   = mkGuard-sound c a ctx
  ... | just (pruneᶜ s)   = mkChan-sound s a ctx
  ... | just (pruneʷ k w) = mkSF-sound k w a ctx
  ... | nothing           = refl

  mkLeaf-sound : ∀ (l : Leaf Γ) ctx → evalCtx (mkLeaf l) ctx ≡ evalCtx (leaf l) ctx
  mkLeaf-sound l ctx with simplified? l
  ... | just (simpʰ n x e) =
    cong (λ v → mkFill _ (ctxVar ctx) x v (ctxWeight ctx) ∷ [])
         (simp-sound e (ctxVar ctx) (ctxRow ctx))
  ... | just (simpᵗ n c)   = mkTally-sound n c ctx
  ... | nothing            = refl


deadBranchElim-sound-ctx
  : ∀ (a : Analysis Γ) (ctx : EvalCtx Γ)
  → foldAnalysis evalAlg (deadBranchElim a) ctx ≡ foldAnalysis evalAlg a ctx
deadBranchElim-sound-ctx empty ctx = refl
deadBranchElim-sound-ctx (a ∥ b) ctx =
  trans (mkPar-sound (deadBranchElim a) (deadBranchElim b) ctx)
        (cong₂ _++_
               (deadBranchElim-sound-ctx a ctx)
               (deadBranchElim-sound-ctx b ctx))
deadBranchElim-sound-ctx (leaf l) ctx = mkLeaf-sound l ctx
deadBranchElim-sound-ctx (act g a) ctx =
  trans (mkAct-sound g (deadBranchElim a) ctx)
        (concatMap-cong (λ y → deadBranchElim-sound-ctx a (rowCtx ctx y))
                        (gen (ctxVar ctx) g (ctxRow ctx)))

-- Top-level theorem: `deadBranchElim` preserves every event's fills, under any
-- choice of variations. (It may remove a variation that only dead code
-- mentioned, so compare under the original's list.)
deadBranchElim-sound
  : ∀ (a : Analysis Γ) vs (e : Event Γ)
  → evalUnder vs (deadBranchElim a) e ≡ evalUnder vs a e
deadBranchElim-sound a vs e =
  concatMap-cong (λ u → deadBranchElim-sound-ctx a (mkCtx (row e) "" (weight e) u)) (universes vs)

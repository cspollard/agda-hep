{-# OPTIONS --without-K --safe #-}

-- What the folds of `HEP.DSL.Fold` mean.
--
-- `run` is a fold's meaning on a list of inputs: the `cata` of the algebra it
-- denotes, then its result. Each combinator is proved to do to `run` what its
-- name says, so equations between folds can be shown there, and `run-over`
-- carries them to the expression that a backend compiles.
module HEP.Semantics.Fold where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; not; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; foldl; map; filterᵇ) renaming (_++_ to _++ˡ_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _*_; _≤ᵇ_)
import Data.Rational.Properties as ℚP
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary.Decidable.Core using (does)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Fold as F using (Fold)
open import HEP.DSL.Variations using (Universe)
open import HEP.Semantics.Expr using (evalExpr; evalExprs; active)
open import HEP.Core.Algebra
open import HEP.Core.Reducer using (sumℚ; module Reduce)

open Fold

private
  module Sum = Reduce sumℚ

  variable
    Δ : Schema
    I J a b : Fields
    α β γ τ : BTy

  appendO : ORow a → ORow b → ORow (a ++ˡ b)
  appendO {a = []}    []      y = y
  appendO {a = _ ∷ _} (x ∷ s) y = x ∷ appendO s y

  cong₃ : ∀ {A B C D : Set} (f : A → B → C → D) {a a′ b b′ c c′}
        → a ≡ a′ → b ≡ b′ → c ≡ c′ → f a b c ≡ f a′ b′ c′
  cong₃ f refl refl refl = refl

------------------------------------------------------------------------
-- Meaning
------------------------------------------------------------------------

denote : Universe → (f : Fold I τ) → Algebra (ORow I) (ORow (State f))
denote u f = algebra (evalExprs u [] (start f))
                     (λ s x → evalExprs u (stepRow s x) (step f))

-- A function of the values in a tuple.
apply : Universe → Expr (vars I) τ → ORow I → ⟦ τ ⟧ᵀ
apply u e x = evalExpr u (asRow x) e

run : Universe → Fold I τ → List (ORow I) → ⟦ τ ⟧ᵀ
run u f xs = apply u (result f) (cata (denote u f) xs)

-- The expression a backend sees runs the fold over the items of the objects.
run-over : ∀ {Γ fs} (u : Universe) (r : Row Γ) (c : Ref Γ (objs fs))
             (items : Exprs (inner fs Γ) I) (f : Fold I τ)
         → evalExpr u r (F.overRef c items f)
           ≡ run u f (map (λ o → evalExprs u (innerRow o r) items) (lookupRow r c))
run-over u r c items f =
  cong (apply u (result f))
       (sym (cata-map (denote u f) (λ o → evalExprs u (innerRow o r) items) (lookupRow r c)))

------------------------------------------------------------------------
-- Substitution
------------------------------------------------------------------------

private
  lookup-injL : ∀ a {b τ} (s : ORow a) (x : ORow b) (r : Ref (vars a) (val τ))
              → lookupRow (stepRow s x) (F.injL a r) ≡ lookupRow (asRow s) r
  lookup-injL []      []      x ()
  lookup-injL (_ ∷ a) (_ ∷ s) x here      = refl
  lookup-injL (_ ∷ a) (_ ∷ s) x (there r) = lookup-injL a s x r

  lookup-injR : ∀ a {b τ} (s : ORow a) (x : ORow b) (r : Ref (vars b) (val τ))
              → lookupRow (stepRow s x) (F.injR a r) ≡ lookupRow (asRow x) r
  lookup-injR []      []      x r = refl
  lookup-injR (_ ∷ a) (_ ∷ s) x r = lookup-injR a s x r

  asRow-append : ∀ (s : ORow a) (x : ORow b) → asRow (appendO s x) ≡ stepRow s x
  asRow-append {a = []}    []      x = refl
  asRow-append {a = _ ∷ _} (y ∷ s) x = cong (y ∷_) (asRow-append s x)

  eval-tabulate : ∀ u (ρ : Row Δ) (f : ∀ {τ} → Ref (vars J) (val τ) → Expr Δ τ) (s : ORow J)
                → (∀ {τ} (r : Ref (vars J) (val τ)) → evalExpr u ρ (f r) ≡ lookupRow (asRow s) r)
                → evalExprs u ρ (F.tabulate f) ≡ s
  eval-tabulate {J = []}    u ρ f []      p = refl
  eval-tabulate {J = _ ∷ _} u ρ f (x ∷ s) p =
    cong₂ _∷_ (p here) (eval-tabulate u ρ (λ r → f (there r)) s (λ r → p (there r)))

  eval-append : ∀ u (ρ : Row Δ) (x : Exprs Δ a) (y : Exprs Δ b)
              → evalExprs u ρ (F.append x y) ≡ appendO (evalExprs u ρ x) (evalExprs u ρ y)
  eval-append u ρ done         y = refl
  eval-append u ρ (_ ≔ e ⨾ es) y = cong (_ ∷_) (eval-append u ρ es y)

  eval-lookupE : ∀ u (ρ : Row Δ) (σ : Exprs Δ J) (r : Ref (vars J) (val τ))
               → evalExpr u ρ (F.lookupE σ r) ≡ lookupRow (asRow (evalExprs u ρ σ)) r
  eval-lookupE u ρ done         ()
  eval-lookupE u ρ (_ ≔ e ⨾ _)  here      = refl
  eval-lookupE u ρ (_ ≔ _ ⨾ es) (there r) = eval-lookupE u ρ es r

-- Substituting is evaluating in the row of the substituted values.
eval-subst : ∀ u (ρ : Row Δ) (σ : Exprs Δ J) (e : Expr (vars J) τ)
           → evalExpr u ρ (F.subst σ e) ≡ apply u e (evalExprs u ρ σ)
eval-subst u ρ σ (col r)    = eval-lookupE u ρ σ r
eval-subst u ρ σ (lit _)    = refl
eval-subst u ρ σ (litB _)   = refl
eval-subst u ρ σ (add x y)  = cong₂ _+_ (eval-subst u ρ σ x) (eval-subst u ρ σ y)
eval-subst u ρ σ (mul x y)  = cong₂ _*_ (eval-subst u ρ σ x) (eval-subst u ρ σ y)
eval-subst u ρ σ (ge x y)   =
  cong₂ (λ p q → q ≤ᵇ p) (eval-subst u ρ σ x) (eval-subst u ρ σ y)
eval-subst u ρ σ (eqN x y)  =
  cong₂ (λ p q → does (p ℚP.≟ q)) (eval-subst u ρ σ x) (eval-subst u ρ σ y)
eval-subst u ρ σ (andB x y) = cong₂ _∧_ (eval-subst u ρ σ x) (eval-subst u ρ σ y)
eval-subst u ρ σ (orB x y)  = cong₂ _∨_ (eval-subst u ρ σ x) (eval-subst u ρ σ y)
eval-subst u ρ σ (notB x)   = cong not (eval-subst u ρ σ x)
eval-subst u ρ σ (ite c t f) =
  cong₃ (λ x y z → if x then y else z)
        (eval-subst u ρ σ c) (eval-subst u ρ σ t) (eval-subst u ρ σ f)
eval-subst u ρ σ (varied v x y) =
  cong₂ (λ p q → if active u v then q else p) (eval-subst u ρ σ x) (eval-subst u ρ σ y)
eval-subst {J = J} u ρ σ (fold c _ _ _ _) = ⊥-elim (noCollsV J c)

eval-substs : ∀ u (ρ : Row Δ) (σ : Exprs Δ J) (es : Exprs (vars J) a)
            → evalExprs u ρ (F.substs σ es) ≡ evalExprs u (asRow (evalExprs u ρ σ)) es
eval-substs u ρ σ done         = refl
eval-substs u ρ σ (_ ≔ e ⨾ es) = cong₂ _∷_ (eval-subst u ρ σ e) (eval-substs u ρ σ es)

------------------------------------------------------------------------
-- The combinators
------------------------------------------------------------------------

run-map : ∀ u (g : F.Fun₁ α β) (f : Fold I α) xs
        → run u (F.map g f) xs ≡ apply u g (run u f xs ∷ [])
run-map u g f xs = eval-subst u _ ("a" ≔ result f ⨾ done) g

run-pure : ∀ u (e : Expr [] τ) (xs : List (ORow I)) → run u (F.pure e) xs ≡ evalExpr u [] e
run-pure u e xs = lemma (cata (denote u (F.pure e)) xs)
  where
    lemma : (s : ORow []) → apply u e s ≡ evalExpr u [] e
    lemma [] = refl

-- One loop computes both folds.
run-zipWith : ∀ u (g : F.Fun₂ α β γ) (f : Fold I α) (h : Fold I β) xs
            → run u (F.zipWith g f h) xs ≡ apply u g (run u f xs ∷ run u h xs ∷ [])
run-zipWith {I = I} u g f h xs =
  trans (cong (apply u (result (F.zipWith g f h))) states) finish
  where
    both : Fields
    both = State f ++ˡ State h

    inputs : Exprs (vars (both ++ˡ I)) I
    inputs = F.tabulate (λ r → col (F.injR both r))

    -- A step of one side, run in the joint state, sees its own state.
    side : ∀ {st} (ren : ∀ {τ} → Ref (vars st) (val τ) → Ref (vars both) (val τ))
             (es : Exprs (vars (st ++ˡ I)) st) (s : ORow st) (j : ORow both) (x : ORow I)
         → (∀ {τ} (r : Ref (vars st) (val τ)) → lookupRow (asRow j) (ren r) ≡ lookupRow (asRow s) r)
         → evalExprs u (stepRow j x)
             (F.substs (F.append (F.tabulate (λ r → col (F.injL both (ren r)))) inputs) es)
           ≡ evalExprs u (stepRow s x) es
    side {st} ren es s j x p =
      trans (eval-substs u (stepRow j x) σ es)
            (cong (λ ρ → evalExprs u ρ es) (trans (cong asRow values) (asRow-append s x)))
      where
        own : Exprs (vars (both ++ˡ I)) st
        own = F.tabulate (λ r → col (F.injL both (ren r)))

        σ = F.append own inputs

        values : evalExprs u (stepRow j x) σ ≡ appendO s x
        values =
          trans (eval-append u (stepRow j x) own inputs)
            (cong₂ appendO
              (eval-tabulate u (stepRow j x) (λ r → col (F.injL both (ren r))) s
                 (λ r → trans (lookup-injL both j x (ren r)) (p r)))
              (eval-tabulate u (stepRow j x) (λ r → col (F.injR both r)) x
                 (λ r → lookup-injR both j x r)))

    joined : ∀ (s : ORow (State f)) (t : ORow (State h)) {τ} (r : Ref (vars (State f)) (val τ))
           → lookupRow (asRow (appendO s t)) (F.injL (State f) r) ≡ lookupRow (asRow s) r
    joined s t r =
      trans (cong (λ ρ → lookupRow ρ (F.injL (State f) r)) (asRow-append s t))
            (lookup-injL (State f) s t r)

    joinedʳ : ∀ (s : ORow (State f)) (t : ORow (State h)) {τ} (r : Ref (vars (State h)) (val τ))
            → lookupRow (asRow (appendO s t)) (F.injR (State f) r) ≡ lookupRow (asRow t) r
    joinedʳ s t r =
      trans (cong (λ ρ → lookupRow ρ (F.injR (State f) r)) (asRow-append s t))
            (lookup-injR (State f) s t r)

    renamed : ∀ {st} → (∀ {τ} → Ref (vars st) (val τ) → Ref (vars both) (val τ))
            → Exprs (vars (st ++ˡ I)) st → Exprs (vars (both ++ˡ I)) st
    renamed ren es =
      F.substs (F.append (F.tabulate (λ r → col (F.injL both (ren r)))) inputs) es

    pair : ORow (State f) × ORow (State h) → ORow both
    pair (s , t) = appendO s t

    states : cata (denote u (F.zipWith g f h)) xs
             ≡ appendO (cata (denote u f) xs) (cata (denote u h) xs)
    states =
      trans
        (sym (fusion (denote u f ⊗ denote u h) (denote u (F.zipWith g f h)) pair
               (sym (eval-append u [] (start f) (start h)))
               (λ st x → sym
                  (trans (eval-append u (stepRow (pair st) x) (renamed (F.injL (State f)) (step f))
                             (renamed (F.injR (State f)) (step h)))
                    (cong₂ appendO
                      (side (F.injL (State f)) (step f) (proj₁ st) (pair st) x
                            (joined (proj₁ st) (proj₂ st)))
                      (side (F.injR (State f)) (step h) (proj₂ st) (pair st) x
                            (joinedʳ (proj₁ st) (proj₂ st))))))
               xs))
        (cong pair (cata-⊗ (denote u f) (denote u h) xs))

    s₁ = cata (denote u f) xs
    s₂ = cata (denote u h) xs

    finish : apply u (result (F.zipWith g f h)) (appendO s₁ s₂)
             ≡ apply u g (run u f xs ∷ run u h xs ∷ [])
    finish =
      trans (eval-subst u ρ _ g)
            (cong₂ (λ p q → apply u g (p ∷ q ∷ []))
              (trans (eval-subst u ρ _ (result f))
                     (cong (apply u (result f))
                           (eval-tabulate u ρ (λ r → col (F.injL (State f) r)) s₁ (joined s₁ s₂))))
              (trans (eval-subst u ρ _ (result h))
                     (cong (apply u (result h))
                           (eval-tabulate u ρ (λ r → col (F.injR (State f) r)) s₂ (joinedʳ s₁ s₂)))))
      where
        ρ = asRow (appendO s₁ s₂)

run-premap : ∀ u (σ : Exprs (vars J) I) (f : Fold I τ) xs
           → run u (F.premap σ f) xs ≡ run u f (map (λ x → evalExprs u (asRow x) σ) xs)
run-premap {J = J} {I = I} u σ f xs =
  cong (apply u (result f))
       (trans (cata-cong {b = algebra (start (denote u f)) (λ s x → next (denote u f) s (g x))}
                         refl one-step xs)
              (sym (cata-map (denote u f) g xs)))
  where
    g : ORow J → ORow I
    g x = evalExprs u (asRow x) σ

    one-step : ∀ s x → next (denote u (F.premap σ f)) s x ≡ next (denote u f) s (g x)
    one-step s x =
      trans (eval-substs u (stepRow s x) τs (step f))
            (cong (λ ρ → evalExprs u ρ (step f)) (trans (cong asRow values) (asRow-append s (g x))))
      where
        picked : Exprs (vars (State f ++ˡ J)) J
        picked = F.tabulate (λ r → col (F.injR (State f) r))

        own : Exprs (vars (State f ++ˡ J)) (State f)
        own = F.tabulate (λ r → col (F.injL (State f) r))

        τs = F.append own (F.substs picked σ)

        values : evalExprs u (stepRow s x) τs ≡ appendO s (g x)
        values =
          trans (eval-append u (stepRow s x) own (F.substs picked σ))
            (cong₂ appendO
              (eval-tabulate u (stepRow s x) (λ r → col (F.injL (State f) r)) s
                 (λ r → lookup-injL (State f) s x r))
              (trans (eval-substs u (stepRow s x) picked σ)
                (cong (λ y → evalExprs u (asRow y) σ)
                  (eval-tabulate u (stepRow s x) (λ r → col (F.injR (State f) r)) x
                    (λ r → lookup-injR (State f) s x r)))))

run-prefilter : ∀ u (p : Expr (vars I) bool) (f : Fold I τ) xs
              → run u (F.prefilter p f) xs ≡ run u f (filterᵇ (apply u p) xs)
run-prefilter {I = I} u p f xs =
  cong (apply u (result f))
       (trans (cata-cong {b = algebra (start (denote u f))
                                      (λ s x → if apply u p x then next (denote u f) s x else s)}
                         refl one-step xs)
              (cata-filter (denote u f) (apply u p) xs))
  where
    one-step : ∀ s x → next (denote u (F.prefilter p f)) s x
                       ≡ (if apply u p x then next (denote u f) s x else s)
    one-step s x =
      eval-tabulate u (stepRow s x)
        (λ r → ite p′ (F.lookupE (step f) r) (col (F.injL (State f) r))) _ values
      where
        p′ : Expr (vars (State f ++ˡ I)) bool
        p′ = F.subst (F.tabulate (λ r → col (F.injR (State f) r))) p

        test : evalExpr u (stepRow s x) p′ ≡ apply u p x
        test =
          trans (eval-subst u (stepRow s x) _ p)
                (cong (apply u p)
                      (eval-tabulate u (stepRow s x) (λ r → col (F.injR (State f) r)) x
                        (λ r → lookup-injR (State f) s x r)))

        values : ∀ {σ} (r : Ref (vars (State f)) (val σ))
               → evalExpr u (stepRow s x)
                   (ite p′ (F.lookupE (step f) r) (col (F.injL (State f) r)))
                 ≡ lookupRow (asRow (if apply u p x then next (denote u f) s x else s)) r
        values r
          rewrite test with apply u p x
        ... | true  = eval-lookupE u (stepRow s x) (step f) r
        ... | false = lookup-injL (State f) s x r

------------------------------------------------------------------------
-- Sums
------------------------------------------------------------------------

private
  value : ORow (("x" , num) ∷ []) → ℚ
  value (x ∷ []) = x

-- The fold `sum` is the reduction of its inputs: the loop's left-to-right fold
-- agrees with the commutative monoid's, so it does not depend on their order.
run-sum : ∀ u xs → run u F.sum xs ≡ Sum.reduce value xs
run-sum u xs = trans (project xs 0ℚ) (cata-summing sumℚ value xs)
  where
    project : ∀ xs (s : ℚ)
            → apply u (result F.sum) (foldl (next (denote u F.sum)) (s ∷ []) xs)
              ≡ foldl (λ t x → t + value x) s xs
    project []               s = refl
    project ((x ∷ []) ∷ xs)  s = project xs (s + x)

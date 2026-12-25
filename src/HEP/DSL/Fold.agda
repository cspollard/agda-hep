{-# OPTIONS --without-K --safe #-}

-- Folds as values, in the manner of Haskell's `foldl` library: build them,
-- combine them, then run one over a collection with `over`.
--
-- A `Fold I τ` reads a stream of named values `I` and gives a `τ`. It holds a
-- state, its start value, its step and the result read from the final state,
-- all as syntax, so a combined fold is still one loop that a backend can see.
-- It does not mention a schema or a collection.
--
-- `Fold` is covariant in the result (`map`), contravariant in the input
-- (`premap`) and lax monoidal (`pure`, `zipWith`): a profunctor and an
-- applicative functor. `HEP.Semantics.Fold` proves what each of these means.
module HEP.DSL.Fold where

open import Data.Bool.Base using (T; true; false)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using ([]; _∷_) renaming (_++_ to _++ˡ_)
open import Data.Maybe.Base using (is-just)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.String.Base using (String)

open import HEP.DSL.Types
open import HEP.DSL.Analysis

------------------------------------------------------------------------
-- Substituting a tuple of expressions for a tuple of variables
------------------------------------------------------------------------

private
  variable
    Δ : Schema
    I J a b : Fields
    α β γ τ : BTy

-- A variable of the left or the right part of a concatenation.
injL : ∀ a {b c} → Ref (vars a) c → Ref (vars (a ++ˡ b)) c
injL []      ()
injL (_ ∷ a) here      = here
injL (_ ∷ a) (there r) = there (injL a r)

injR : ∀ a {b c} → Ref (vars b) c → Ref (vars (a ++ˡ b)) c
injR []      r = r
injR (_ ∷ a) r = there (injR a r)

tabulate : (∀ {τ} → Ref (vars J) (val τ) → Expr Δ τ) → Exprs Δ J
tabulate {[]}          f = done
tabulate {(n , _) ∷ J} f = n ≔ f here ⨾ tabulate (λ r → f (there r))

append : Exprs Δ a → Exprs Δ b → Exprs Δ (a ++ˡ b)
append done         y = y
append (n ≔ e ⨾ es) y = n ≔ e ⨾ append es y

lookupE : Exprs Δ J → Ref (vars J) (val τ) → Expr Δ τ
lookupE done         ()
lookupE (_ ≔ e ⨾ _)  here      = e
lookupE (_ ≔ _ ⨾ es) (there r) = lookupE es r

-- Variables only ever stand for scalars, so no `fold` can occur.
subst  : Exprs Δ J → Expr (vars J) τ → Expr Δ τ
substs : Exprs Δ J → Exprs (vars J) a → Exprs Δ a

subst σ (col r)          = lookupE σ r
subst σ (lit d)          = lit d
subst σ (litB x)         = litB x
subst σ (add x y)        = add (subst σ x) (subst σ y)
subst σ (mul x y)        = mul (subst σ x) (subst σ y)
subst σ (ge x y)         = ge (subst σ x) (subst σ y)
subst σ (eqN x y)        = eqN (subst σ x) (subst σ y)
subst σ (andB x y)       = andB (subst σ x) (subst σ y)
subst σ (orB x y)        = orB (subst σ x) (subst σ y)
subst σ (notB x)         = notB (subst σ x)
subst σ (ite c t f)      = ite (subst σ c) (subst σ t) (subst σ f)
subst σ (varied p s x y) = varied p s (subst σ x) (subst σ y)
subst {J = J} σ (fold c _ _ _ _) = ⊥-elim (noCollsV J c)

substs σ done         = done
substs σ (n ≔ e ⨾ es) = n ≔ subst σ e ⨾ substs σ es

------------------------------------------------------------------------
-- Folds
------------------------------------------------------------------------

record Fold (I : Fields) (τ : BTy) : Set where
  constructor mkFold
  field
    {State} : Fields
    start   : Exprs [] State
    step    : Exprs (vars (State ++ˡ I)) State
    result  : Expr (vars State) τ

open Fold

-- A function of one or two values, written as an expression: the values are
-- `# "a"` and `# "b"`.
Fun₁ : BTy → BTy → Set
Fun₁ α β = Expr (vars (("a" , α) ∷ [])) β

Fun₂ : BTy → BTy → BTy → Set
Fun₂ α β γ = Expr (vars (("a" , α) ∷ ("b" , β) ∷ [])) γ

-- Change the result.
map : Fun₁ α β → Fold I α → Fold I β
map g f = mkFold (start f) (step f) (subst ("a" ≔ result f ⨾ done) g)

-- A constant, with no state.
pure : Expr [] τ → Fold I τ
pure e = mkFold done done e

-- Run two folds side by side, in one loop, and combine their results.
zipWith : Fun₂ α β γ → Fold I α → Fold I β → Fold I γ
zipWith {I = I} g f h =
  mkFold (append (start f) (start h))
         (append (substs (append (tabulate (λ r → col (injL both (injL (State f) r))))
                                 inputs)
                         (step f))
                 (substs (append (tabulate (λ r → col (injL both (injR (State f) r))))
                                 inputs)
                         (step h)))
         (subst ("a" ≔ subst (tabulate (λ r → col (injL (State f) r))) (result f)
                 ⨾ "b" ≔ subst (tabulate (λ r → col (injR (State f) r))) (result h)
                 ⨾ done)
                g)
  where
    both : Fields
    both = State f ++ˡ State h

    inputs : Exprs (vars (both ++ˡ I)) I
    inputs = tabulate (λ r → col (injR both r))

-- Compute the inputs from other inputs.
premap : Exprs (vars J) I → Fold I τ → Fold J τ
premap {J = J} σ f =
  mkFold (start f)
         (substs (append (tabulate (λ r → col (injL (State f) r)))
                         (substs (tabulate (λ r → col (injR (State f) r))) σ))
                 (step f))
         (result f)

-- Skip the objects that fail a test.
prefilter : Expr (vars I) bool → Fold I τ → Fold I τ
prefilter p f =
  mkFold (start f)
         (tabulate (λ r → ite (subst (tabulate (λ r′ → col (injR (State f) r′))) p)
                              (lookupE (step f) r)
                              (col (injL (State f) r))))
         (result f)

------------------------------------------------------------------------
-- A few folds
------------------------------------------------------------------------

sum : Fold (("x" , num) ∷ []) num
sum = mkFold ("s" ≔ litN 0 ⨾ done)
             ("s" ≔ add (col here) (col (there here)) ⨾ done)
             (col here)

count : Fold I num
count = mkFold ("n" ≔ litN 0 ⨾ done)
               ("n" ≔ add (col here) (litN 1) ⨾ done)
               (col here)

product : Fold (("x" , num) ∷ []) num
product = mkFold ("p" ≔ litN 1 ⨾ done)
                 ("p" ≔ mul (col here) (col (there here)) ⨾ done)
                 (col here)

-- The largest input, or `z` if there is no larger one.
maximum : Decimal → Fold (("x" , num) ∷ []) num
maximum z =
  mkFold ("m" ≔ lit z ⨾ done)
         ("m" ≔ ite (ge (col (there here)) (col here)) (col (there here)) (col here) ⨾ done)
         (col here)

any all : Fold (("x" , bool) ∷ []) bool
any = mkFold ("s" ≔ litB false ⨾ done)
             ("s" ≔ orB (col here) (col (there here)) ⨾ done)
             (col here)
all = mkFold ("s" ≔ litB true ⨾ done)
             ("s" ≔ andB (col here) (col (there here)) ⨾ done)
             (col here)

-- `v` of the input with the largest `k` (the first such), and `z` if there
-- are none. The state says whether an input has been seen, the best key so far
-- and its value.
leading : Decimal → Fold (("k" , num) ∷ ("v" , num) ∷ []) num
leading z =
  mkFold ("found" ≔ litB false ⨾ "best" ≔ litN 0 ⨾ "out" ≔ lit z ⨾ done)
         (  "found" ≔ litB true
          ⨾ "best"  ≔ ite take k best
          ⨾ "out"   ≔ ite take v out
          ⨾ done)
         (col (there (there here)))
  where
    Step : Schema
    Step = vars (("found" , bool) ∷ ("best" , num) ∷ ("out" , num)
                 ∷ ("k" , num) ∷ ("v" , num) ∷ [])

    found : Expr Step bool
    found = col here
    best out k v : Expr Step num
    best = col (there here)
    out  = col (there (there here))
    k    = col (there (there (there here)))
    v    = col (there (there (there (there here))))
    take : Expr Step bool
    take = orB (notB found) (notB (ge best k))

------------------------------------------------------------------------
-- Running a fold over a collection
------------------------------------------------------------------------

private
  Coll : String → Schema → Set
  Coll name Γ = T (is-just (findColl name Γ))

  fieldsOf : (name : String) (Γ : Schema) → Coll name Γ → Fields
  fieldsOf name Γ p = proj₁ (fromIsJust (findColl name Γ) p)

  collRef : (name : String) (Γ : Schema) (p : Coll name Γ)
          → Ref Γ (objs (fieldsOf name Γ p))
  collRef name Γ p = proj₂ (fromIsJust (findColl name Γ) p)

-- The items say what each object contributes to the fold.
overRef : ∀ {Γ fs} → Ref Γ (objs fs) → Exprs (inner fs Γ) I → Fold I τ → Expr Γ τ
overRef c items f = fold c items (start f) (step f) (result f)

over : ∀ {Γ} (name : String) {p : Coll name Γ}
     → Exprs (inner (fieldsOf name Γ p) Γ) I → Fold I τ → Expr Γ τ
over {Γ = Γ} name {p} = overRef (collRef name Γ p)

-- The common cases, with one input.
sumOver : ∀ {Γ} (name : String) {p : Coll name Γ}
        → Expr (inner (fieldsOf name Γ p) Γ) num → Expr Γ num
sumOver name {p} e = over name {p} ("x" ≔ e ⨾ done) sum

countOf : ∀ {Γ} (name : String) {_ : Coll name Γ} → Expr Γ num
countOf name {p} = over name {p} done count

maxOver : ∀ {Γ} (name : String) {p : Coll name Γ} → Decimal
        → Expr (inner (fieldsOf name Γ p) Γ) num → Expr Γ num
maxOver name {p} z e = over name {p} ("x" ≔ e ⨾ done) (maximum z)

anyOf allOf : ∀ {Γ} (name : String) {p : Coll name Γ}
            → Expr (inner (fieldsOf name Γ p) Γ) bool → Expr Γ bool
anyOf name {p} e = over name {p} ("x" ≔ e ⨾ done) any
allOf name {p} e = over name {p} ("x" ≔ e ⨾ done) all

leadingOf : ∀ {Γ} (name : String) {p : Coll name Γ}
          → (key value : Expr (inner (fieldsOf name Γ p) Γ) num) → Decimal → Expr Γ num
leadingOf name {p} k v z = over name {p} ("k" ≔ k ⨾ "v" ≔ v ⨾ done) (leading z)

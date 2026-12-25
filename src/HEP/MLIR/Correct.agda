{-# OPTIONS --without-K --safe #-}

-- The lowering is correct in the model of `HEP.MLIR.Model`: one iteration of a
-- kernel body adds to every cell of the output tensors exactly what the core
-- program emits for the event of that iteration.
--
-- A square of an event's total is not a sum over fills, so for histograms that
-- go through the scratch the statement is about `readAt`: a cell less the
-- squares of the totals it holds so far, and the totals themselves. A fill adds
-- to each of those something that does not depend on earlier fills.
-- `HEP.MLIR.Kernel` turns that into squares when the iteration ends.
module HEP.MLIR.Correct where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; not; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.List.Base using (List; []; _∷_; _++_; foldl; foldr; map; concatMap)
open import Data.Nat.Base using (ℕ; zero; suc; _≡ᵇ_) renaming (_≤_ to _≤ℕ_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _-_; -_; _≤ᵇ_)
import Data.Rational.Properties as ℚP
import Data.Nat.Properties as ℕP
import Data.Rational.Solver as ℚS
open import Data.String.Base using (String)
open import Data.Unit.Base using (tt)
open import Level using (lift)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary.Decidable.Core using (does)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Point using (Point; active; nominal; active-nominal)
open import HEP.DSL.Variations using (universes)
open import HEP.DSL.Dependence using (reaches; selects)
open import HEP.Semantics.Expr using (evalExpr; evalExprs)
open import HEP.Semantics.Output using (binOf)
open import HEP.Backend.Plan
open import HEP.Category.Fold using (BinMoments; mkMoments; sumw)
open import HEP.Core.Ragged
open import HEP.Core.Resolve using (resolve; resolves; resolve-correct; resolves-correct)
open import HEP.Core.Reducer
open import HEP.Core.Program
open import HEP.Core.Elaborate using (elaborate)
open import HEP.Core.Rename using (renameᵖ)
open import HEP.DSL.Rename
  using (Ren; _∷_; ren; ren-id; rename; innerʳ; Within; source; lookupSource; lookup-itself; past₁; lookup-past₁)
open import HEP.DSL.Arrow using (wk)
open import HEP.Semantics.Reads using (Reads; reads-objects; rename-eval; inner-reads; run-rename)
open import HEP.MLIR.Sig
open import Syntax.Ty using (Obj) renaming (_×_ to _×ₒ_)
open import HEP.MLIR.Model
open import HEP.MLIR.LowerAnalysis
open import HEP.MLIR.Body
  using (module Lower; proj; projStep; lowerItems; lowerStart; lowerTurn; lowerResult; itemLoad;
         lowerBody; eachLoad; innerLoad; ItemDom; loadObj; loadCol; BodyDom; module BodySc;
         BodySc; bodyScope; rootBody; extendBody; boundLoad)
open import HEP.MLIR.Update
open import HEP.Core.Algebra using (algebra; cata; next; cata-cong; cata-map; fusion)

open import Codegen.Correct ΣHEP V using (SetsCC; toS)
open import Syntax.Free.Universal ΣHEP SetsCC V using (⟦_⟧ₒ; module Interpret)
import Codegen.CSE ΣHEP eqHEP as CSE
open import Codegen.Functor ΣHEP using (emit)
open import Syntax.Free ΣHEP using (_⇒_; _∘_; gen; ⟨_,_⟩; π₁; π₂)

-- The columns hold the events that are read: the structure-of-arrays view of the
-- input. That an input with any number of objects stores the events truncated to
-- the maxima of the schema is `HEP.MLIR.Input.stores`.
record Stores {Γ} (env : Env) (event : ℕ → Event Γ) : Set where
  field
    storesNum  : ∀ (r : Ref Γ (val num)) j
               → Env.numCol env (refName r) j ≡ lookupRow (row (event j)) r
    storesBool : ∀ (r : Ref Γ (val bool)) j
               → Env.boolCol env (refName r) j ≡ lookupRow (row (event j)) r
    storesWgt  : ∀ j → Env.wgtCol env j ≡ weight (event j)
    -- A collection is ragged arrays: event `i` owns the slice of every field
    -- array between its offset and the next, and the first `m` there are its objects.
    storesObjs : ∀ {m fs} (r : Ref Γ (objs m fs)) i
               → objects (row (event i)) r
                 ≡ map (objectAt fs (Env.objNum env (refName r))
                                    (Env.objBool env (refName r)))
                       (objectsOf env (refName r) m i)

open Stores

------------------------------------------------------------------------
-- Expressions
------------------------------------------------------------------------

module _ (env : Env) where
  open Interpret (gens env) using () renaming (⟦_⟧ to sem)

  private
    cong₃ : ∀ {A B C D : Set} (f : A → B → C → D) {a a′ b b′ c c′}
          → a ≡ a′ → b ≡ b′ → c ≡ c′ → f a b c ≡ f a′ b′ c′
    cong₃ f refl refl refl = refl

  -- A term computes its expression on a row, if its columns read that row.
  module _ {A : Obj} {Δ : Schema}
           (load : ∀ {τ} → Ref Δ (val τ) → A ⇒ ValObj τ)
           (flat : ∀ {m gs} → Ref Δ (objs m gs) → ⊥)
           (a : ⟦ A ⟧ₒ) (ρ : Row Δ)
           (load-correct : ∀ {τ} (r : Ref Δ (val τ))
                         → asVal τ (sem (load r) a) ≡ lookupRow ρ r)
           where
    open Lower load flat

    lowerOne-correct : ∀ {τ} (e : Expr Δ τ)
                     → asVal τ (sem (lowerOne e) a) ≡ evalExpr nominal ρ e
    lowerOne-correct (col r)  = load-correct r
    lowerOne-correct (lit d)  = refl
    lowerOne-correct (litB b) = refl
    lowerOne-correct (add x y) = cong₂ _+_ (lowerOne-correct x) (lowerOne-correct y)
    lowerOne-correct (mul x y) = cong₂ _*_ (lowerOne-correct x) (lowerOne-correct y)
    lowerOne-correct (ge x y) =
      cong₂ (λ p q → q ≤ᵇ p) (lowerOne-correct x) (lowerOne-correct y)
    lowerOne-correct (eqN x y) =
      cong₂ (λ p q → does (p ℚP.≟ q)) (lowerOne-correct x) (lowerOne-correct y)
    lowerOne-correct (andB x y) = cong₂ _∧_ (lowerOne-correct x) (lowerOne-correct y)
    lowerOne-correct (orB x y)  = cong₂ _∨_ (lowerOne-correct x) (lowerOne-correct y)
    lowerOne-correct (notB x)   = cong not (lowerOne-correct x)
    lowerOne-correct (ite {num} c t f) =
      cong₃ (λ x y z → if x then y else z)
            (lowerOne-correct c) (lowerOne-correct t) (lowerOne-correct f)
    lowerOne-correct (ite {bool} c t f) =
      cong₃ (λ x y z → if x then y else z)
            (lowerOne-correct c) (lowerOne-correct t) (lowerOne-correct f)
    lowerOne-correct (varied v s x y)  =
      trans (lowerOne-correct x)
            (cong (λ c → if c then evalExpr nominal ρ y else evalExpr nominal ρ x)
                  (sym (active-nominal v s)))
    lowerOne-correct (fold r _ _ _ _) = ⊥-elim (flat r)

    lowerTup-correct : ∀ {fs} (es : Exprs Δ fs)
                     → tupVal fs (sem (lowerTup es) a) ≡ evalExprs nominal ρ es
    lowerTup-correct done         = refl
    lowerTup-correct (_ ≔ e ⨾ es) = cong₂ _∷_ (lowerOne-correct e) (lowerTup-correct es)

  private
    proj-correct : ∀ {fs τ} (r : Ref (vars fs) (val τ)) x
                 → asVal τ (sem (proj r) x) ≡ lookupRow (asRow (tupVal fs x)) r
    proj-correct {[]}    ()
    proj-correct {_ ∷ _} here      x        = refl
    proj-correct {_ ∷ _} (there r) (_ , xs) = proj-correct r xs

    projStep-correct : ∀ st it {τ} (r : Ref (vars (st ++ it)) (val τ)) s x
                     → asVal τ (sem (projStep st it r) (s , x))
                       ≡ lookupRow (stepRow (tupVal st s) (tupVal it x)) r
    projStep-correct []       it r         s       x = proj-correct r x
    projStep-correct (_ ∷ st) it here      (_ , _) x = refl
    projStep-correct (_ ∷ st) it (there r) (_ , s) x = projStep-correct st it r s x

  -- A column read for one object reads that object's row: its fields, then the
  -- bound values, then the event columns.
  innerLoad-correct
    : ∀ {A} fs Γ vs c (ix jx : A ⇒ IDX) (bx : A ⇒ TupObj vs) (a : ⟦ A ⟧ₒ)
        {τ} (r : Ref (inner fs (vars vs ++ Γ)) (val τ))
    → asVal τ (sem (innerLoad fs Γ vs c ix jx bx r) a)
      ≡ lookupRow (eachRow env c fs Γ (tupVal vs (sem bx a)) (sem ix a) (sem jx a)) r
  innerLoad-correct fs Γ vs c ix jx bx a {τ} r = ofObj fs r
    where
      i = sem ix a
      j = sem jx a
      b = sem bx a
      numAt′  = λ x → Env.numCol env x i
      boolAt′ = λ x → Env.boolCol env x i
      evs = eventRow numAt′ boolAt′ Γ

      evCol : String → _ ⇒ ValObj τ
      evCol x = loadCol τ x ∘ ix

      objCol : String → _ ⇒ ValObj τ
      objCol f = loadObj τ c f ∘ jx

      -- An event column, looked up by name.
      events : ∀ {σ} (e : Ref (scalars Γ) (val σ))
             → asVal σ (sem (loadCol σ (refName e)) i) ≡ lookupRow (scalarRow Γ evs) e
      events {num} e =
        sym (trans (cong (λ ρ → lookupRow ρ e)
                         (scalarRow-from Γ evs (eventRow-agrees numAt′ boolAt′ Γ)))
                   (lookup-innerNum (λ _ → 0ℚ) (λ _ → false) numAt′ boolAt′ [] Γ e))
      events {bool} e =
        sym (trans (cong (λ ρ → lookupRow ρ e)
                         (scalarRow-from Γ evs (eventRow-agrees numAt′ boolAt′ Γ)))
                   (lookup-innerBool (λ _ → 0ℚ) (λ _ → false) numAt′ boolAt′ [] Γ e))

      col-ok : ∀ σ x → asVal σ (sem (loadCol σ x ∘ ix) a)
                       ≡ asVal σ (sem (loadCol σ x) i)
      col-ok num  x = refl
      col-ok bool x = refl

      -- Past the object's fields: the bound values, then the event columns.
      values
        : ∀ us (bs : ⟦ TupObj us ⟧ₒ) (e : Ref (scalars (vars us ++ Γ)) (val τ))
            (get : Ref (vars us) (val τ) → _ ⇒ ValObj τ)
        → (∀ q → asVal τ (sem (get q) a) ≡ lookupRow (asRow (tupVal us bs)) q)
        → asVal τ (sem (innerCase [] us e objCol get evCol) a)
          ≡ lookupRow (scalarRow (vars us ++ Γ) (bindRow (tupVal us bs) evs)) e
      values []       bs e         get get-ok = trans (col-ok τ (refName e)) (events e)
      values (_ ∷ us) (b₀ , bs) here      get get-ok = get-ok here
      values (_ ∷ us) (b₀ , bs) (there e) get get-ok =
        values us bs e (λ q → get (there q)) (λ q → get-ok (there q))

      -- The object's fields come first.
      ofObj
        : ∀ gs (e : Ref (inner gs (vars vs ++ Γ)) (val τ))
        → asVal τ (sem (innerCase gs vs e objCol (λ q → proj q ∘ bx) evCol) a)
          ≡ lookupRow (innerRow (objectAt gs (Env.objNum env c) (Env.objBool env c) j)
                                (bindRow (tupVal vs b) evs)) e
      ofObj []                 e         =
        values vs b e (λ q → proj q ∘ bx) (λ q → proj-correct q b)
      ofObj ((n , num)  ∷ gs) here      = refl
      ofObj ((n , bool) ∷ gs) here      = refl
      ofObj ((n , num)  ∷ gs) (there e) = ofObj gs e
      ofObj ((n , bool) ∷ gs) (there e) = ofObj gs e

  -- One turn of the printed loop is one step of the fold.
  turn-correct
    : ∀ fs Γ ws c {it st} (items : Exprs (inner fs (vars ws ++ Γ)) it)
        (step : Exprs (vars (st ++ it)) st) i j b s
    → tupVal st (sem (lowerTurn fs Γ ws c items step) (((i , j) , b) , s))
      ≡ evalExprs nominal
          (stepRow (tupVal st s)
                   (evalExprs nominal (eachRow env c fs Γ (tupVal ws b) i j) items)) step
  turn-correct fs Γ ws c {it} {st} items step i j b s =
    trans (lowerTup-correct (projStep st it) (noCollsV (st ++ it))
             (s , itemsV) (stepRow (tupVal st s) (tupVal it itemsV))
             (λ r → projStep-correct st it r s itemsV) step)
          (cong (λ x → evalExprs nominal (stepRow (tupVal st s) x) step)
                (lowerTup-correct load (noColls fs) ((i , j) , b) row′ load-correct items))
    where
      itemsV = sem (lowerItems fs Γ ws c items) ((i , j) , b)

      load : ∀ {τ} → Ref (inner fs (vars ws ++ Γ)) (val τ) → ItemDom ws ⇒ ValObj τ
      load = itemLoad fs Γ ws c

      row′ = eachRow env c fs Γ (tupVal ws b) i j

      load-correct : ∀ {τ} (r : Ref (inner fs (vars ws ++ Γ)) (val τ))
                   → asVal τ (sem (load r) ((i , j) , b)) ≡ lookupRow row′ r
      load-correct r =
        innerLoad-correct fs Γ ws c (π₁ ∘ π₁) (π₂ ∘ π₁) π₂ ((i , j) , b) r

  -- So running the loop from the start values over an event's objects, as the
  -- printed code does, and then the result's block leaves what the model takes
  -- `foldOver` to mean.
  loop-body-correct
    : ∀ fs Γ ws c top {it st τ} (items : Exprs (inner fs (vars ws ++ Γ)) it) (start : Exprs [] st)
        (step : Exprs (vars (st ++ it)) st) (result : Expr (vars st) τ) i b
    → asVal τ (sem (lowerResult st result)
                 (foldl (λ s j → sem (lowerTurn fs Γ ws c items step) (((i , j) , b) , s))
                        (sem (lowerStart start) (lift tt))
                        (objectsOf env c top i)))
      ≡ foldAt env c top fs Γ ws items start step result (tupVal ws b) i
  loop-body-correct fs Γ ws c top {st = st} items start step result i b =
    trans (lowerOne-correct proj (noCollsV st) final (asRow (tupVal st final))
             (λ r → proj-correct r final) result)
          (cong (λ s → evalExpr nominal (asRow s) result)
                (fusion (algebra (sem (lowerStart start) (lift tt))
                                 (λ s j → sem (lowerTurn fs Γ ws c items step) (((i , j) , b) , s)))
                        _ (tupVal st)
                        (lowerTup-correct (λ ()) (λ ()) (lift tt) [] (λ ()) start)
                        (λ s j → turn-correct fs Γ ws c items step i j b s)
                        (objectsOf env c top i)))
    where
      final = foldl (λ s j → sem (lowerTurn fs Γ ws c items step) (((i , j) , b) , s))
                    (sem (lowerStart start) (lift tt))
                    (objectsOf env c top i)

  private
    asVal-ofVal : ∀ τ (x : ⟦ τ ⟧ᵀ) → asVal τ (ofVal τ x) ≡ x
    asVal-ofVal num  x = refl
    asVal-ofVal bool x = refl

    -- A column of a schema with bound values ahead of the input columns.
    splitRef-correct
      : ∀ {A τ} ws {Γ} (r : Ref (vars ws ++ Γ) (val τ))
          (bound : Ref (vars ws) (val τ) → A ⇒ ValObj τ)
          (input : Ref Γ (val τ) → A ⇒ ValObj τ)
          (a : ⟦ A ⟧ₒ) (vals : ORow ws) (ρ : Row Γ)
      → (∀ q → asVal τ (sem (bound q) a) ≡ lookupRow (asRow vals) q)
      → (∀ x → asVal τ (sem (input x) a) ≡ lookupRow ρ x)
      → asVal τ (sem (splitRef ws r bound input) a) ≡ lookupRow (bindRow vals ρ) r
    splitRef-correct []       r         bound input a []       ρ bq iq = iq r
    splitRef-correct (_ ∷ ws) here      bound input a (v ∷ vals) ρ bq iq = bq here
    splitRef-correct (_ ∷ ws) (there r) bound input a (v ∷ vals) ρ bq iq =
      splitRef-correct ws r (λ q → bound (there q)) input a vals ρ (λ q → bq (there q)) iq

  -- A collection is past the bound values.
  coll-lookup
    : ∀ {Γ} {event : ℕ → Event Γ} (st : Stores env event) ws {m fs}
        (c : Ref (vars ws ++ Γ) (objs m fs)) (vals : ORow ws) i
    → objects (bindRow vals (row (event i))) c
      ≡ map (objectAt fs (Env.objNum env (refName c)) (Env.objBool env (refName c)))
            (objectsOf env (refName c) m i)
  coll-lookup st []       c         []         i = storesObjs st c i
  coll-lookup st (_ ∷ ws) (there c) (v ∷ vals) i = coll-lookup st ws c vals i

  module _ {Γ} {event : ℕ → Event Γ} (st : Stores env event) (u : Point) where

    private
      binary : ∀ {a b c : Set} (f : a → b → c) {x x′ y y′}
             → x ≡ x′ → y ≡ y′ → f x y ≡ f x′ y′
      binary f refl refl = refl

      if-cong : ∀ {A : Set} {b b′ : Bool} {x x′ y y′ : A}
              → b ≡ b′ → x ≡ x′ → y ≡ y′
              → (if b then x else y) ≡ (if b′ then x′ else y′)
      if-cong refl refl refl = refl

    -- The row when the values `b` are bound and the event index is `i`.
    rootRow : ∀ ws → ⟦ TupObj ws ⟧ₒ → ℕ → Row (vars ws ++ Γ)
    rootRow ws b i = bindRow (tupVal ws b) (row (event i))

    lowerScalar-correct
      : ∀ {I τ} ws (index : I ⇒ IDX) (bound : I ⇒ TupObj ws)
          (e : Expr (vars ws ++ Γ) τ) (at₀ : ⟦ I ⟧ₒ)
      → asVal τ (sem (lowerScalar ws index bound u e) at₀)
        ≡ evalExpr u (rootRow ws (sem bound at₀) (sem index at₀)) e
    lowerScalar-correct ws index bound (fold {fs} {τ = τ} {top} r items start step result) at₀ =
      trans (asVal-ofVal τ _)
        (trans (resolve-correct u _ result)
          (cong (λ s → evalExpr u (asRow s) result)
            (trans (cata-cong (resolves-correct u [] start) one-step (objectsOf env c top n))
              (trans (sym (cata-map alg objectOf (objectsOf env c top n)))
                     (cong (cata alg) (sym (coll-lookup st ws r bvals n)))))))
      where
        n = sem index at₀
        c = refName r
        bvals = tupVal ws (sem bound at₀)
        r₀ = bindRow bvals (row (event n))
        objectOf : ℕ → ORow fs
        objectOf = objectAt fs (Env.objNum env c) (Env.objBool env c)

        columns : Agrees (λ x → Env.numCol env x n) (λ x → Env.boolCol env x n) (row (event n))
        columns = record
          { agreeNum  = λ x → storesNum st x n
          ; agreeBool = λ x → storesBool st x n
          }

        -- The fold `Eval` runs over the event's list.
        alg = algebra (evalExprs u [] start)
                      (λ s o → evalExprs u
                                 (stepRow s (evalExprs u (innerRow o r₀) items))
                                 step)

        object = λ j → eachRow env c fs Γ bvals n j

        one-object : ∀ j → evalExprs nominal (object j) (resolves u items)
                           ≡ evalExprs u (innerRow (objectOf j) r₀) items
        one-object j =
          trans (resolves-correct u (object j) items)
                (cong (λ r′ → evalExprs u r′ items)
                      (sym (innerRow-bound fs (objectOf j) bvals (row (event n)) columns)))

        one-step : ∀ s j
                 → evalExprs nominal
                     (stepRow s (evalExprs nominal (object j) (resolves u items)))
                     (resolves u step)
                   ≡ next alg s (objectOf j)
        one-step s j =
          trans (cong (λ x → evalExprs nominal (stepRow s x) (resolves u step)) (one-object j))
                (resolves-correct u
                   (stepRow s (evalExprs u (innerRow (objectOf j) r₀) items)) step)
    lowerScalar-correct ws index bound (col {τ} r) at₀ =
      splitRef-correct ws r (λ q → proj q ∘ bound)
        (λ x → loadCol τ (refName x) ∘ index) at₀ (tupVal ws (sem bound at₀))
        (row (event (sem index at₀)))
        (λ q → proj-correct q (sem bound at₀)) (stored τ)
      where
        stored : ∀ τ (x : Ref Γ (val τ))
               → asVal τ (sem (loadCol τ (refName x) ∘ index) at₀)
                 ≡ lookupRow (row (event (sem index at₀))) x
        stored num  x = storesNum st x _
        stored bool x = storesBool st x _
    lowerScalar-correct ws index bound (lit q) at₀  = refl
    lowerScalar-correct ws index bound (litB b) at₀ = refl
    lowerScalar-correct ws index bound (add a b) at₀ =
      binary _+_ (lowerScalar-correct ws index bound a at₀) (lowerScalar-correct ws index bound b at₀)
    lowerScalar-correct ws index bound (mul a b) at₀ =
      binary _*_ (lowerScalar-correct ws index bound a at₀) (lowerScalar-correct ws index bound b at₀)
    lowerScalar-correct ws index bound (ge a b) at₀ =
      binary (λ x y → y ≤ᵇ x)
             (lowerScalar-correct ws index bound a at₀) (lowerScalar-correct ws index bound b at₀)
    lowerScalar-correct ws index bound (eqN a b) at₀ =
      binary (λ x y → does (x ℚP.≟ y))
             (lowerScalar-correct ws index bound a at₀) (lowerScalar-correct ws index bound b at₀)
    lowerScalar-correct ws index bound (andB a b) at₀ =
      binary _∧_ (lowerScalar-correct ws index bound a at₀) (lowerScalar-correct ws index bound b at₀)
    lowerScalar-correct ws index bound (orB a b) at₀ =
      binary _∨_ (lowerScalar-correct ws index bound a at₀) (lowerScalar-correct ws index bound b at₀)
    lowerScalar-correct ws index bound (notB a) at₀ =
      cong not (lowerScalar-correct ws index bound a at₀)
    lowerScalar-correct ws index bound (ite {num} c t f) at₀ =
      if-cong (lowerScalar-correct ws index bound c at₀) (lowerScalar-correct ws index bound t at₀)
              (lowerScalar-correct ws index bound f at₀)
    lowerScalar-correct ws index bound (ite {bool} c t f) at₀ =
      if-cong (lowerScalar-correct ws index bound c at₀) (lowerScalar-correct ws index bound t at₀)
              (lowerScalar-correct ws index bound f at₀)
    lowerScalar-correct ws index bound (varied v s a b) at₀ with active u v s
    ... | true  = lowerScalar-correct ws index bound b at₀
    ... | false = lowerScalar-correct ws index bound a at₀

------------------------------------------------------------------------
-- The accumulation steps
------------------------------------------------------------------------

  -- Reading a cell of a histogram that is summed per event.
  private
    sub-+ : ∀ x d q → (x + d) - q ≡ (x - q) + d
    sub-+ x d q =
      trans (ℚP.+-assoc x d (- q))
        (trans (cong (x +_) (ℚP.+-comm d (- q))) (sym (ℚP.+-assoc x (- q) d)))

    sub-both : ∀ x d q → (x + d) - (q + d) ≡ x - q
    sub-both = solve 3 (λ x d q → (x :+ d) :- (q :+ d) := x :- q) refl
      where open ℚS.+-*-Solver

    square-+ : ∀ y d → (y + d) * (y + d) ≡ y * y + growth d y
    square-+ = solve 2 (λ y d → (y :+ d) :* (y :+ d) := y :* y :+ d :* (d :+ (y :+ y))) refl
      where open ℚS.+-*-Solver

    ≡ᵇ-refl′ : ∀ n → (n ≡ᵇ n) ≡ true
    ≡ᵇ-refl′ zero    = refl
    ≡ᵇ-refl′ (suc n) = ≡ᵇ-refl′ n

  settled-+ : ∀ {p} s t (scr : ⟦ ScratchObj p s ⟧ₒ) ix x d
            → settled {p} s t scr ix (x + d) ≡ settled {p} s t scr ix x + d
  settled-+ none           t scr ix x d = refl
  settled-+ (perEvent f) t (y , st) (vh , (b , k)) x d =
    sub-+ x d (atSquare k (square (running t y st) (vh , b)))

  -- The state of a kernel, from the parts an accumulation through the scratch
  -- changes and the one it does not.
  join : ∀ {p n f} → ⟦ EventObj p ⟧ₒ → ⟦ CutObj p n ⟧ₒ → ⟦ StateObj p n (perEvent f) ⟧ₒ
  join (h , scr) c = (h , c) , scr

  -- What one fill adds to each part, whatever was there.
  fillGain : ∀ {p n f} → ℕ → ℕ → ℕ → Bool → ℚ → ℚ → Part p n (perEvent f) → ℚ
  fillGain v h b m w x (out (histCell (vh , (b′ , k)))) =
    if m ∧ isBin v h b (vh , b′) then momentAt k (mkMoments w 0ℚ (w * x)) else 0ℚ
  fillGain v h b m w x (out (cutCell _)) = 0ℚ
  fillGain v h b m w x (total c) = if m ∧ isBin v h b c then w else 0ℚ

  eventFill-reads
    : ∀ {p n f} t v h b m w x₀ (σ : ⟦ EventObj p ⟧ₒ) (cuts : ⟦ CutObj p n ⟧ₒ)
        (c : Part p n (perEvent f))
    → readAt (perEvent f) t (join {p} {n} {f} (eventFill t v h b m w x₀ σ) cuts) c
      ≡ readAt (perEvent f) t (join {p} {n} {f} σ cuts) c
        + fillGain {p} {n} {f} v h b m w x₀ c
  eventFill-reads {p} {n} {f} t v h b m w x₀ (hist , (y , s)) cuts = go
    where
      after = eventFill t v h b m w x₀ (hist , (y , s))
      y′ = proj₁ (proj₂ after)
      s′ = proj₂ (proj₂ after)

      Bins = BinIx (nVarSlots p) (nHistSlots p) (nBinSlots p)

      hit : Bins → Bool
      hit c = m ∧ isBin v h b c

      stamped : ∀ q m sv yv
              → (if (if q then t else sv) ≡ᵇ t
                 then (if q then (if sv ≡ᵇ t then yv else 0ℚ) + (if m then w else 0ℚ) else yv)
                 else 0ℚ)
                ≡ (if sv ≡ᵇ t then yv else 0ℚ) + (if m ∧ q then w else 0ℚ)
      stamped true  true  sv yv rewrite ≡ᵇ-refl′ t = refl
      stamped true  false sv yv rewrite ≡ᵇ-refl′ t = refl
      stamped false true  sv yv = sym (ℚP.+-identityʳ _)
      stamped false false sv yv = sym (ℚP.+-identityʳ _)

      total-gain : ∀ c → running t y′ s′ c ≡ running t y s c + (if hit c then w else 0ℚ)
      total-gain c = stamped (isBin v h b c) m (s c) (y c)

      grown : Bins → ℚ
      grown c = growth w (running t y s c)

      square-gain : ∀ c → square (running t y′ s′) c
                          ≡ square (running t y s) c + (if hit c then grown c else 0ℚ)
      square-gain c =
        trans (cong (λ z → z * z) (total-gain c)) (either (hit c) (running t y s c))
        where
          either : ∀ g r → (r + (if g then w else 0ℚ)) * (r + (if g then w else 0ℚ))
                           ≡ r * r + (if g then growth w r else 0ℚ)
          either true  r = square-+ r w
          either false r =
            trans (cong (λ z → z * z) (ℚP.+-identityʳ r)) (sym (ℚP.+-identityʳ (r * r)))

      -- One moment of the histogram's cell.
      moment : ∀ g k x q G
             → (x + (if g then momentAt k (mkMoments w G (w * x₀)) else 0ℚ))
                 - atSquare k (q + (if g then G else 0ℚ))
               ≡ (x - atSquare k q)
                 + (if g then momentAt k (mkMoments w 0ℚ (w * x₀)) else 0ℚ)
      moment g     zero             x q G = sub-+ x _ 0ℚ
      moment true  (suc zero)       x q G =
        trans (sub-both x G q) (sym (ℚP.+-identityʳ _))
      moment false (suc zero)       x q G =
        trans (sub-both x 0ℚ q) (sym (ℚP.+-identityʳ _))
      moment g     (suc (suc zero)) x q G = sub-+ x _ 0ℚ

      go : ∀ c → readAt (perEvent f) t (join {p} {n} {f} after cuts) c
                 ≡ readAt (perEvent f) t (join {p} {n} {f} (hist , (y , s)) cuts) c
                   + fillGain {p} {n} {f} v h b m w x₀ c
      go (total c)         = total-gain c
      go (out (cutCell i)) = sym (ℚP.+-identityʳ (cuts i))
      go (out (histCell (vh , (b′ , k)))) =
        trans (cong (λ q → (hist (vh , (b′ , k)) + added) - atSquare k q) (square-gain (vh , b′)))
              (moment (hit (vh , b′)) k (hist (vh , (b′ , k)))
                      (square (running t y s) (vh , b′)) (grown (vh , b′)))
        where
          added = if hit (vh , b′)
                  then momentAt k (mkMoments w (grown (vh , b′)) (w * x₀)) else 0ℚ

  eventFill-past
    : ∀ {p n f} t v h b m w x (σ : ⟦ EventObj p ⟧ₒ) (cuts : ⟦ CutObj p n ⟧ₒ)
    → Past {p} {n} (perEvent f) t (join {p} {n} {f} σ cuts)
    → Past {p} {n} (perEvent f) t (join {p} {n} {f} (eventFill t v h b m w x σ) cuts)
  eventFill-past t v h b m w x (hist , (y , s)) cuts past c = either (isBin v h b c)
    where
      either : ∀ q → (if q then t else s c) ≤ℕ t
      either true  = ℕP.≤-refl
      either false = past c

  accumEvent-past
    : ∀ {I n f} (p : Plan) (v h : ℕ) (ax : Axis)
        (msk : I ⇒ I1) (wgt obs : I ⇒ F64) i t
        (σ : ⟦ EventObj p ⟧ₒ) (cuts : ⟦ CutObj p n ⟧ₒ)
    → Past {p} {n} (perEvent f) t (join {p} {n} {f} σ cuts)
    → Past {p} {n} (perEvent f) t
        (join {p} {n} {f} (sem (accumEvent p v h ax msk wgt obs) ((i , t) , σ)) cuts)
  accumEvent-past p v h (mkAxis zero _ _) msk wgt obs i t σ cuts past = past
  accumEvent-past {n = n} {f} p v h (mkAxis (suc m) lo hi) msk wgt obs i t σ cuts past =
    eventFill-past {p} {n} {f} t v h (binOf (mkAxis (suc m) lo hi) (sem obs i))
                   (sem msk i) (sem wgt i) (sem obs i) σ cuts past

  -- What the counts reducer adds for an event is what the printed code adds.
  cut-reached : ∀ f a q → cutField true q a f ≡ fieldAt f (Reducer.act countsR a (entry counts q))
  cut-reached zero                   a true  = sym (ℚP.+-identityʳ 1ℚ)
  cut-reached zero                   a false = refl
  cut-reached (suc zero)             a true  = refl
  cut-reached (suc zero)             a false = sym (ℚP.+-identityʳ 1ℚ)
  cut-reached (suc (suc zero))       a true  = sym (ℚP.*-identityʳ a)
  cut-reached (suc (suc zero))       a false = sym (ℚP.*-zeroʳ a)
  cut-reached (suc (suc (suc zero))) a true  = sym (ℚP.*-zeroʳ a)
  cut-reached (suc (suc (suc zero))) a false = sym (ℚP.*-identityʳ a)

  cut-unreached : ∀ f a q → cutField false q a f ≡ 0ℚ
  cut-unreached zero                   a q = refl
  cut-unreached (suc zero)             a q = refl
  cut-unreached (suc (suc zero))       a q = refl
  cut-unreached (suc (suc (suc zero))) a q = refl

------------------------------------------------------------------------
-- Programs
------------------------------------------------------------------------

  module _ {Γ : Schema} (p : Plan) (n : ℕ) (s : Scratch)
           (needed : (s : Summary) → Site s → Point → Bool) {I : Obj}
           (a₀ : ⟦ I ⟧ₒ) (ρ : Row Γ) where

    -- What the program emits if the mask lets it, at the point `a₀` of the
    -- domain, where the columns are the row `ρ`.
    addedAt : Program Γ → KernelCtx I → Part p n s → ℚ
    addedAt prog ctx c =
      if sem (KernelCtx.kMask ctx) a₀
      then adds s needed (KernelCtx.kUniverse ctx) c
             (run (KernelCtx.kUniverse ctx) ρ (sem (KernelCtx.kWeight ctx) a₀) prog)
      else 0ℚ

  private
    if-zero : ∀ b → (if b then 0ℚ else 0ℚ) ≡ 0ℚ
    if-zero true  = refl
    if-zero false = refl

    -- A part that emits nothing leaves the outputs alone.
    nothing-added : ∀ x {y} → y ≡ 0ℚ → x ≡ x + y
    nothing-added x q = sym (trans (cong (x +_) q) (ℚP.+-identityʳ x))

  -- One `put`, wherever its expression is lowered correctly: a histogram that
  -- squares each fill, one that goes through the scratch, and a cutflow row.
  module Puts {Γ : Schema} (p : Plan) (n : ℕ)
              (needed : (s : Summary) → Site s → Point → Bool) {I : Obj}
              (a₀ : ⟦ I ⟧ₒ) (t : ℕ) (ρ : Row Γ)
              (lower : Point → ∀ {τ} → Expr Γ τ → I ⇒ ValObj τ)
              (lower-ok : ∀ u {τ} (e : Expr Γ τ)
                        → asVal τ (sem (lower u e) a₀) ≡ evalExpr u ρ e) where
    at : ⟦ (I ×ₒ Here) ⟧ₒ
    at = a₀ , t

    emitsAt : ∀ s → Program Γ → KernelCtx I → Part p n s → ℚ
    emitsAt s = addedAt p n s needed a₀ ρ

    -- A value is added if the mask and the cell both match.
    masked : ∀ m q {y z : ℚ} → y ≡ z
           → (if m ∧ q then y else 0ℚ)
             ≡ (if m then (if q then z else 0ℚ) + 0ℚ else 0ℚ)
    masked false q     _    = refl
    masked true  false _    = sym (ℚP.+-identityʳ 0ℚ)
    masked true  true  refl = sym (ℚP.+-identityʳ _)

    weighted : ∀ a x → mkMoments a (a * a) (a * x)
                     ≡ mkMoments (a * 1ℚ) ((a * a) * 1ℚ) (a * x)
    weighted a x =
      cong₂ (λ s₁ s₂ → mkMoments s₁ s₂ (a * x))
            (sym (ℚP.*-identityʳ a)) (sym (ℚP.*-identityʳ (a * a)))

    -- A histogram that squares each fill.
    fills-correct
      : ∀ s path ax (e : Expr Γ num) (ctx : KernelCtx I)
      → needed moments (path , ax) (KernelCtx.kUniverse ctx) ≡ true
      → marks s path ≡ false
      → ∀ (o : ⟦ StateObj p n s ⟧ₒ) c
      → readAt s t (sem (putFills p n s path ax (lower (KernelCtx.kUniverse ctx) e) ctx)
                        (at , o)) c
        ≡ readAt s t o c + emitsAt s (put moments (path , ax) e) ctx c
    fills-correct s path (mkAxis zero lo hi) e ctx q mk o c =
      trans (same c) (nothing-added (readAt s t o c) (none-from c))
      where
        same : ∀ c → readAt s t
                       (sem (putFills p n s path (mkAxis zero lo hi)
                                      (lower (KernelCtx.kUniverse ctx) e) ctx) (at , o)) c
                     ≡ readAt s t o c
        same (out (histCell _)) = refl
        same (out (cutCell _))  = refl
        same (total _)          = refl

        none-from : ∀ c → emitsAt s (put moments (path , mkAxis zero lo hi) e) ctx c ≡ 0ℚ
        none-from (out (histCell _)) rewrite q = if-zero (sem (KernelCtx.kMask ctx) a₀)
        none-from (out (cutCell _))  = if-zero (sem (KernelCtx.kMask ctx) a₀)
        none-from (total _)          rewrite q = if-zero (sem (KernelCtx.kMask ctx) a₀)
    fills-correct s path (mkAxis (suc m) lo hi) e ctx q mk o (out (cutCell c)) =
      nothing-added (readAt s t o (out (cutCell c))) (if-zero (sem (KernelCtx.kMask ctx) a₀))
    fills-correct s path (mkAxis (suc m) lo hi) e ctx q mk o c@(total ((v , h) , b)) =
      nothing-added (readAt s t o c)
        (dropped (sem (KernelCtx.kMask ctx) a₀)
                 (needed moments (path , mkAxis (suc m) lo hi) u
                   ∧ (toℕ v ≡ᵇ findVarIdx u (planVars p))
                   ∧ (toℕ h ≡ᵇ findHistIdx path (planHists p))
                   ∧ (toℕ b ≡ᵇ binOf (mkAxis (suc m) lo hi) (evalExpr u ρ e)))
                 (marks s path)
                 (Reducer.act momentsR (sem (KernelCtx.kWeight ctx) a₀)
                                       (entry moments (evalExpr u ρ e)))
                 mk)
      where
        u = KernelCtx.kUniverse ctx

        dropped : ∀ m′ g b′ x → b′ ≡ false
                → (if m′ then (if g then toTotal b′ x else 0ℚ) + 0ℚ else 0ℚ) ≡ 0ℚ
        dropped false _     _     _ _ = refl
        dropped true  false _     _ _ = refl
        dropped true  true  false _ _ = refl
    fills-correct s path (mkAxis (suc m) lo hi) e ctx q mk (o , scr)
      (out (histCell ix@((v , h) , (b , k)))) =
      trans (settled-+ {p} s t scr ix (proj₁ o ix) _)
            (cong (settled {p} s t scr ix (proj₁ o ix) +_) filled-here)
      where
        u = KernelCtx.kUniverse ctx
        ax = mkAxis (suc m) lo hi
        slot = findVarIdx u (planVars p)
        idx = findHistIdx path (planHists p)
        M = sem (KernelCtx.kMask ctx) a₀
        W = sem (KernelCtx.kWeight ctx) a₀
        x = evalExpr u ρ e

        filled-here
          : fillDelta slot idx (binOf ax (sem (lower u e) a₀)) M W (sem (lower u e) a₀) ix
            ≡ emitsAt s (put moments (path , ax) e) ctx (out (histCell ix))
        filled-here =
          trans (cong (λ x → fillDelta slot idx (binOf ax x) M W x ix) (lower-ok u e))
            (trans (masked M ((toℕ v ≡ᵇ slot) ∧ (toℕ h ≡ᵇ idx) ∧ (toℕ b ≡ᵇ binOf ax x))
                           (cong (momentAt k) (weighted W x)))
                   -- The two tests of this fill, put back.
                   (cong₂ (λ d b′ → if M
                              then (if d ∧ (toℕ v ≡ᵇ slot) ∧ (toℕ h ≡ᵇ idx)
                                         ∧ (toℕ b ≡ᵇ binOf ax x)
                                    then momentAt k (perFill b′ (Reducer.act momentsR W
                                                                  (entry moments x)))
                                    else 0ℚ) + 0ℚ
                              else 0ℚ)
                          (sym q) (sym mk)))

    -- A histogram that goes through the scratch.
    module _ {f} where
      private
        S : Scratch
        S = perEvent f

      events-correct
        : ∀ path ax (e : Expr Γ num) (ctx : KernelCtx I)
        → needed moments (path , ax) (KernelCtx.kUniverse ctx) ≡ true
        → f path ≡ true
        → ∀ (o : ⟦ StateObj p n S ⟧ₒ) c
        → readAt S t (sem (putEvents p n S path ax (lower (KernelCtx.kUniverse ctx) e) ctx)
                          (at , o)) c
          ≡ readAt S t o c + emitsAt S (put moments (path , ax) e) ctx c
      events-correct path (mkAxis zero lo hi) e ctx q mk o c =
        trans (same c) (nothing-added (readAt S t o c) (none-from c))
        where
          same : ∀ c → readAt S t
                         (sem (putEvents p n S path (mkAxis zero lo hi)
                                         (lower (KernelCtx.kUniverse ctx) e) ctx) (at , o)) c
                       ≡ readAt S t o c
          same (out (histCell _)) = refl
          same (out (cutCell _))  = refl
          same (total _)          = refl

          none-from : ∀ c → emitsAt S (put moments (path , mkAxis zero lo hi) e) ctx c ≡ 0ℚ
          none-from (out (histCell _)) rewrite q = if-zero (sem (KernelCtx.kMask ctx) a₀)
          none-from (out (cutCell _))  = if-zero (sem (KernelCtx.kMask ctx) a₀)
          none-from (total _)          rewrite q = if-zero (sem (KernelCtx.kMask ctx) a₀)
      events-correct path (mkAxis (suc m) lo hi) e ctx q mk ((h , cuts) , scr) c =
        trans (eventFill-reads {p} {n} {f} t slot idx (binOf ax (sem (lower u e) a₀)) M W
                               (sem (lower u e) a₀) (h , scr) cuts c)
              (cong (readAt S t ((h , cuts) , scr) c +_)
                    (trans (cong (λ x → fillGain {p} {n} {f} slot idx (binOf ax x) M W x c)
                                 (lower-ok u e))
                           (added-here c q mk)))
        where
          u = KernelCtx.kUniverse ctx
          ax = mkAxis (suc m) lo hi
          slot = findVarIdx u (planVars p)
          idx = findHistIdx path (planHists p)
          M = sem (KernelCtx.kMask ctx) a₀
          W = sem (KernelCtx.kWeight ctx) a₀
          x = evalExpr u ρ e

          added-here
            : ∀ c → needed moments (path , ax) u ≡ true → f path ≡ true
            → fillGain {p} {n} {f} slot idx (binOf ax x) M W x c
              ≡ emitsAt S (put moments (path , ax) e) ctx c
          added-here (out (cutCell _)) _ _ = sym (if-zero M)
          added-here (out (histCell ((v , h) , (b , k)))) q′ mk′ =
            trans
              (masked M _ (cong (λ z → momentAt k (mkMoments z 0ℚ (W * x)))
                                (sym (ℚP.*-identityʳ W))))
              (cong₂ (λ d b′ → if M
                               then (if d ∧ isBin slot idx (binOf ax x) ((v , h) , b)
                                     then momentAt k (perFill b′ (Reducer.act momentsR W
                                                                   (entry moments x)))
                                     else 0ℚ) + 0ℚ
                               else 0ℚ)
                     (sym q′) (sym mk′))
          added-here (total ((v , h) , b)) q′ mk′ =
            trans
              (masked M _ (sym (ℚP.*-identityʳ W)))
              (cong₂ (λ d b′ → if M
                               then (if d ∧ isBin slot idx (binOf ax x) ((v , h) , b)
                                     then toTotal b′ (Reducer.act momentsR W (entry moments x))
                                     else 0ℚ) + 0ℚ
                               else 0ℚ)
                     (sym q′) (sym mk′))

    hist-correct
      : ∀ s path ax (e : Expr Γ num) (ctx : KernelCtx I)
      → needed moments (path , ax) (KernelCtx.kUniverse ctx) ≡ true
      → ∀ (o : ⟦ StateObj p n s ⟧ₒ) c
      → readAt s t (sem (putHist p n s path ax (lower (KernelCtx.kUniverse ctx) e) ctx)
                        (at , o)) c
        ≡ readAt s t o c + emitsAt s (put moments (path , ax) e) ctx c
    hist-correct none path ax e ctx q o c = fills-correct none path ax e ctx q refl o c
    hist-correct s@(perEvent f) path ax e ctx q o c = pick (f path) refl
      where
        x = lower (KernelCtx.kUniverse ctx) e

        pick : ∀ b → f path ≡ b
             → readAt s t (sem (if b then putEvents p n s path ax x ctx
                                else putFills p n s path ax x ctx) (at , o)) c
               ≡ readAt s t o c + emitsAt s (put moments (path , ax) e) ctx c
        pick true  mk = events-correct {f} path ax e ctx q mk o c
        pick false mk = fills-correct s path ax e ctx q mk o c

    cut-correct
      : ∀ s r (cond : Expr Γ bool) (ctx : KernelCtx I)
      → needed counts r (KernelCtx.kUniverse ctx) ≡ true
      → ∀ (o : ⟦ StateObj p n s ⟧ₒ) c
      → readAt s t (sem (putCut p n s r (lower (KernelCtx.kUniverse ctx) cond) ctx) (at , o)) c
        ≡ readAt s t o c + emitsAt s (put counts r cond) ctx c
    cut-correct s r cond ctx q o (out (histCell c)) =
      nothing-added (readAt s t o (out (histCell c))) (if-zero (sem (KernelCtx.kMask ctx) a₀))
    cut-correct s r cond ctx q o c@(total _) =
      nothing-added (readAt s t o c) (if-zero (sem (KernelCtx.kMask ctx) a₀))
    cut-correct s r cond ctx q (o , scr) (out (cutCell ix@((v , j) , f))) =
      cong (proj₂ o ix +_)
        (trans (cong (λ z → cutDelta slot r M z W ix) (lower-ok u cond))
          (trans (spec W M (evalExpr u ρ cond)) (same q)))
      where
        u = KernelCtx.kUniverse ctx
        slot = findVarIdx u (planVars p)
        M = sem (KernelCtx.kMask ctx) a₀
        W = sem (KernelCtx.kWeight ctx) a₀

        here′ : Bool
        here′ = (toℕ v ≡ᵇ slot) ∧ (toℕ j ≡ᵇ r)

        spec : ∀ a reached cond
             → (if here′ then cutField reached cond a f else 0ℚ)
               ≡ (if reached
                  then (if here′ then fieldAt f (Reducer.act countsR a (entry counts cond))
                        else 0ℚ) + 0ℚ
                  else 0ℚ)
        spec a true  c = masked true here′ (cut-reached f a c)
        spec a false c =
          trans (cong (λ z → if here′ then z else 0ℚ) (cut-unreached f a c)) (if-zero here′)

        same : needed counts r u ≡ true → _ ≡ emitsAt s (put counts r cond) ctx (out (cutCell ix))
        same q′ rewrite q′ = refl

  -- What a scope needs for the lowering in it to be correct: a way to say that
  -- the point `a` of the domain holds the row `ρ`, under which expressions and
  -- loops are right, kept by extending the scope.
  record Sound {p n s} (needed : (s : Summary) → Site s → Point → Bool)
               (S : Scope p n s) (t : ℕ) : Set₁ where
    open Scope S
    field
      Holds     : ∀ {Γ I} → Cols Γ I → ⟦ I ⟧ₒ → Row Γ → Set
      lower-ok  : ∀ {Γ I} {σ : Cols Γ I} {a ρ} → Holds σ a ρ
                → ∀ u {τ} (e : Expr Γ τ)
                → asVal τ (sem (lower σ u e) a) ≡ evalExpr u ρ e
      loop-ok   : ∀ {Γ I fs vs m′} {σ : Cols Γ I} {a ρ} → Holds σ a ρ
                → ∀ (r : Ref Γ (objs m′ fs)) (es : Exprs Γ vs)
                    (body : Program (inner fs (vars vs ++ Γ)))
                    (ctx : KernelCtx I) (o : ⟦ StateObj p n s ⟧ₒ) c
                → readAt s t (sem (loop σ r es body ctx) ((a , t) , o)) c
                  ≡ readAt s t o c + addedAt p n s needed a ρ (forObjects r es body) ctx c
      loop-past : ∀ {Γ I fs vs m′} (σ : Cols Γ I) (a : ⟦ I ⟧ₒ) (r : Ref Γ (objs m′ fs))
                    (es : Exprs Γ vs) (body : Program (inner fs (vars vs ++ Γ)))
                    (ctx : KernelCtx I) (o : ⟦ StateObj p n s ⟧ₒ)
                → Past {p} {n} s t o
                → Past {p} {n} s t (sem (loop σ r es body ctx) ((a , t) , o))
      extend-ok : ∀ {Γ I vs} {σ : Cols Γ I} {a ρ} → Holds σ a ρ
                → ∀ u (es : Exprs Γ vs)
                → Holds (extend vs σ) (a , sem (lowerAll (lower σ) u es) a)
                        (bindRow (evalExprs u ρ es) ρ)

  -- The values computed for a binding are the evaluator's.
  lowerAll-ok
    : ∀ {Γ I vs} (lower : Point → ∀ {τ} → Expr Γ τ → I ⇒ ValObj τ) (a : ⟦ I ⟧ₒ) (ρ : Row Γ)
    → (∀ u {τ} (e : Expr Γ τ) → asVal τ (sem (lower u e) a) ≡ evalExpr u ρ e)
    → ∀ u (es : Exprs Γ vs)
    → tupVal vs (sem (lowerAll lower u es) a) ≡ evalExprs u ρ es
  lowerAll-ok lower a ρ ok u done         = refl
  lowerAll-ok lower a ρ ok u (_ ≔ e ⨾ es) = cong₂ _∷_ (ok u e) (lowerAll-ok lower a ρ ok u es)

  -- The lowering of a program is correct in a sound scope.
  module _ {p n s needed} {S : Scope p n s} {t} (H : Sound needed S t) where
    open Scope S
    open Sound H

    lowerIn-correct
      : ∀ {Γ I} (σ : Cols Γ I) {a ρ} → Holds σ a ρ
      → ∀ (prog : Program Γ) ctx (o : ⟦ StateObj p n s ⟧ₒ) c
      → readAt s t (sem (lowerIn needed S σ prog ctx) ((a , t) , o)) c
        ≡ readAt s t o c + addedAt p n s needed a ρ prog ctx c

    lowerIn-correct σ {a₀} {ρ} h skip ctx o c =
      nothing-added (readAt s t o c) (if-zero (sem (KernelCtx.kMask ctx) a₀))

    lowerIn-correct σ {a₀} {ρ} h (a & b) ctx o c =
      trans (lowerIn-correct σ h b ctx (sem (lowerIn needed S σ a ctx) ((a₀ , t) , o)) c)
        (trans (cong (_+ emitsAt b ctx c) (lowerIn-correct σ h a ctx o c))
          (trans (ℚP.+-assoc (readAt s t o c) _ _)
                 (cong (readAt s t o c +_) (both (sem (KernelCtx.kMask ctx) a₀)))))
      where
        u = KernelCtx.kUniverse ctx
        emitsAt = addedAt p n s needed a₀ ρ
        W = sem (KernelCtx.kWeight ctx) a₀

        both : ∀ m → (if m then adds s needed u c (run u ρ W a) else 0ℚ)
                       + (if m then adds s needed u c (run u ρ W b) else 0ℚ)
                     ≡ (if m then adds s needed u c (run u ρ W (a & b)) else 0ℚ)
        both false = refl
        both true  = sym (Sum.reduce-++ (contrib s needed u c) (run u ρ W a) _)

    lowerIn-correct σ {a₀} {ρ} h (onlyIf cond a) ctx o c =
      trans (lowerIn-correct σ h a ctx′ o c) (cong (readAt s t o c +_) narrowed)
      where
        u = KernelCtx.kUniverse ctx
        emitsAt = addedAt p n s needed a₀ ρ
        ctx′ = record ctx
          { kMask = gen andI ∘ ⟨ KernelCtx.kMask ctx , lower σ u cond ⟩ }

        narrowed : emitsAt a ctx′ c ≡ emitsAt (onlyIf cond a) ctx c
        narrowed rewrite lower-ok h u cond
          with sem (KernelCtx.kMask ctx) a₀ | evalExpr u ρ cond
        ... | false | _     = refl
        ... | true  | false = refl
        ... | true  | true  = refl

    lowerIn-correct σ {a₀} {ρ} h (scale v a) ctx o c =
      trans (lowerIn-correct σ h a ctx′ o c) (cong (readAt s t o c +_) scaled)
      where
        u = KernelCtx.kUniverse ctx
        emitsAt = addedAt p n s needed a₀ ρ
        ctx′ = record ctx
          { kWeight = gen mulF ∘ ⟨ KernelCtx.kWeight ctx , lower σ u v ⟩ }

        scaled : emitsAt a ctx′ c ≡ emitsAt (scale v a) ctx c
        scaled rewrite lower-ok h u v = refl

    lowerIn-correct σ {a₀} {ρ} h (put moments (path , ax) e) ctx o c =
      gate (needed moments (path , ax) u) refl
      where
        module P = Puts p n needed a₀ t ρ (lower σ) (lower-ok h)
        u = KernelCtx.kUniverse ctx
        emitsAt = addedAt p n s needed a₀ ρ

        gate : ∀ b → needed moments (path , ax) u ≡ b
             → readAt s t (sem (if b then putHist p n s path ax (lower σ u e) ctx else π₂)
                               ((a₀ , t) , o)) c
               ≡ readAt s t o c + emitsAt (put moments (path , ax) e) ctx c
        gate true  q = P.hist-correct s path ax e ctx q o c
        gate false q = nothing-added (readAt s t o c) (skipped c)
          where
            skipped : ∀ c → emitsAt (put moments (path , ax) e) ctx c ≡ 0ℚ
            skipped (out (histCell _)) rewrite q = if-zero (sem (KernelCtx.kMask ctx) a₀)
            skipped (out (cutCell _))  = if-zero (sem (KernelCtx.kMask ctx) a₀)
            skipped (total _)          rewrite q = if-zero (sem (KernelCtx.kMask ctx) a₀)

    lowerIn-correct σ {a₀} {ρ} h (put counts r cond) ctx o c = gate (needed counts r u) refl
      where
        module P = Puts p n needed a₀ t ρ (lower σ) (lower-ok h)
        u = KernelCtx.kUniverse ctx
        emitsAt = addedAt p n s needed a₀ ρ

        gate : ∀ b → needed counts r u ≡ b
             → readAt s t (sem (if b then putCut p n s r (lower σ u cond) ctx else π₂)
                               ((a₀ , t) , o)) c
               ≡ readAt s t o c + emitsAt (put counts r cond) ctx c
        gate true  q = P.cut-correct s r cond ctx q o c
        gate false q = nothing-added (readAt s t o c) (skipped c)
          where
            skipped : ∀ c → emitsAt (put counts r cond) ctx c ≡ 0ℚ
            skipped (out (cutCell _))  rewrite q = if-zero (sem (KernelCtx.kMask ctx) a₀)
            skipped (out (histCell _)) = if-zero (sem (KernelCtx.kMask ctx) a₀)
            skipped (total _)          = if-zero (sem (KernelCtx.kMask ctx) a₀)

    lowerIn-correct σ h (forObjects r es body) ctx o c = loop-ok h r es body ctx o c

    lowerIn-correct σ h (define es a) ctx o c =
      lowerIn-correct (extend _ σ) (extend-ok h (KernelCtx.kUniverse ctx) es) a (weaken ctx) o c

    -- An update leaves no stamp later than its own.
    private
      events-past
        : ∀ {I f} {a₀ : ⟦ I ⟧ₒ} path ax (x : I ⇒ F64) (ctx : KernelCtx I)
            (o : ⟦ StateObj p n (perEvent f) ⟧ₒ)
        → Past {p} {n} (perEvent f) t o
        → Past {p} {n} (perEvent f) t
            (sem (putEvents p n (perEvent f) path ax x ctx) ((a₀ , t) , o))
      events-past {f = f} {a₀} path ax x ctx ((h , cuts) , scr) =
        accumEvent-past {n = n} {f} p (findVarIdx (KernelCtx.kUniverse ctx) (planVars p))
          (findHistIdx path (planHists p)) ax (KernelCtx.kMask ctx) (KernelCtx.kWeight ctx) x
          a₀ t (h , scr) cuts

      hist-past
        : ∀ {I} {a₀ : ⟦ I ⟧ₒ} s path ax (x : I ⇒ F64) (ctx : KernelCtx I)
            (o : ⟦ StateObj p n s ⟧ₒ)
        → Past {p} {n} s t o
        → Past {p} {n} s t (sem (putHist p n s path ax x ctx) ((a₀ , t) , o))
      hist-past none path ax x ctx o past = tt
      hist-past {a₀ = a₀} s@(perEvent f) path ax x ctx o past = pick (f path)
        where
          pick : ∀ b → Past {p} {n} s t (sem (if b then putEvents p n s path ax x ctx
                                              else putFills p n s path ax x ctx)
                                             ((a₀ , t) , o))
          pick true  = events-past {f = f} path ax x ctx o past
          pick false = past

      -- The cutflow is not in the scratch.
      cut-past
        : ∀ {I} {a₀ : ⟦ I ⟧ₒ} s r (x : I ⇒ I1) (ctx : KernelCtx I)
            (o : ⟦ StateObj p n s ⟧ₒ)
        → Past {p} {n} s t o
        → Past {p} {n} s t (sem (putCut p n s r x ctx) ((a₀ , t) , o))
      cut-past none         r x ctx o past = tt
      cut-past (perEvent _) r x ctx o past = past

    lowerIn-past
      : ∀ {Γ I} (σ : Cols Γ I) (a₀ : ⟦ I ⟧ₒ) (prog : Program Γ) ctx (o : ⟦ StateObj p n s ⟧ₒ)
      → Past {p} {n} s t o
      → Past {p} {n} s t (sem (lowerIn needed S σ prog ctx) ((a₀ , t) , o))
    lowerIn-past σ a₀ skip ctx o past = past
    lowerIn-past σ a₀ (a & b) ctx o past =
      lowerIn-past σ a₀ b ctx _ (lowerIn-past σ a₀ a ctx o past)
    lowerIn-past σ a₀ (onlyIf cond a) ctx o past = lowerIn-past σ a₀ a _ o past
    lowerIn-past σ a₀ (scale v a) ctx o past = lowerIn-past σ a₀ a _ o past
    lowerIn-past σ a₀ (put moments (path , ax) e) ctx o past
      with needed moments (path , ax) (KernelCtx.kUniverse ctx)
    ... | true  = hist-past s path ax (lower σ (KernelCtx.kUniverse ctx) e) ctx o past
    ... | false = past
    lowerIn-past σ a₀ (put counts r cond) ctx o past
      with needed counts r (KernelCtx.kUniverse ctx)
    ... | true  = cut-past s r (lower σ (KernelCtx.kUniverse ctx) cond) ctx o past
    ... | false = past
    lowerIn-past σ a₀ (forObjects r es body) ctx o past = loop-past σ a₀ r es body ctx o past
    lowerIn-past σ a₀ (define es a) ctx o past =
      lowerIn-past (extend _ σ) _ a (weaken ctx) o past

------------------------------------------------------------------------
-- Per-object loops
------------------------------------------------------------------------

  private
    sub-swap : ∀ x d q′ q → ((x + d) + (q′ - q)) - q′ ≡ (x - q) + d
    sub-swap =
      solve 4 (λ x d q′ q → ((x :+ d) :+ (q′ :- q)) :- q′ := (x :- q) :+ d) refl
      where open ℚS.+-*-Solver

  -- What the model says an `eachObj` does: every part, read at the stamp, gains
  -- what the objects add, and no stamp is later.
  gained-reads
    : ∀ {p n} s t (d : Part p n s → ℚ) (o : ⟦ StateObj p n s ⟧ₒ) c
    → readAt s t (gain s t d o) c ≡ readAt s t o c + d c
  gained-reads none t d o (out (histCell ix)) = refl
  gained-reads none t d o (out (cutCell ix))  = refl
  gained-reads (perEvent f) t d o (out (cutCell ix)) = refl
  gained-reads (perEvent f) t d (o , (y , st)) (total ix) rewrite ≡ᵇ-refl′ t = refl
  gained-reads {p} (perEvent f) t d ((h , c) , (y , st)) (out (histCell (vh , (b , k)))) =
    trans (cong (λ q → ((h (vh , (b , k)) + d (out (histCell (vh , (b , k)))))
                          + (atSquare k (square y′ (vh , b))
                               - atSquare k (square (running t y st) (vh , b))))
                         - atSquare k q)
                (cong (λ z → z * z) (current (y′ (vh , b)))))
          (sub-swap (h (vh , (b , k))) (d (out (histCell (vh , (b , k)))))
                    (atSquare k (square y′ (vh , b)))
                    (atSquare k (square (running t y st) (vh , b))))
    where
      y′ : BinIx (nVarSlots p) (nHistSlots p) (nBinSlots p) → ℚ
      y′ ix = running t y st ix + d (total ix)

      current : ∀ z → (if t ≡ᵇ t then z else 0ℚ) ≡ z
      current z rewrite ≡ᵇ-refl′ t = refl

  gained-past : ∀ {p n} s t (d : Part p n s → ℚ) (o : ⟦ StateObj p n s ⟧ₒ)
              → Past {p} {n} s t (gain s t d o)
  gained-past none         t d o    = tt
  gained-past (perEvent f) t d o ix = ℕP.≤-refl

  -- A column of the body reads the body's row.
  eachLoad-correct
    : ∀ fs Γ vs c i j (mx : ⟦ I1 ×ₒ F64 ⟧ₒ) (b : ⟦ TupObj vs ⟧ₒ)
        {τ} (r : Ref (inner fs (vars vs ++ Γ)) (val τ))
    → asVal τ (sem (eachLoad fs Γ vs c r) (((i , j) , mx) , b))
      ≡ lookupRow (eachRow env c fs Γ (tupVal vs b) i j) r
  eachLoad-correct fs Γ vs c i j mx b r =
    innerLoad-correct fs Γ vs c (π₁ ∘ π₁ ∘ π₁) (π₂ ∘ π₁ ∘ π₁) π₂ (((i , j) , mx) , b) r

  private
    boundLoad-correct
      : ∀ {A Γ τ} us (bs : ORow us) (get : ∀ {σ} → Ref (vars us) (val σ) → A ⇒ ValObj σ)
          (load : ∀ {σ} → Ref Γ (val σ) → A ⇒ ValObj σ) (a : ⟦ A ⟧ₒ) (ρ : Row Γ)
      → (∀ (q : Ref (vars us) (val τ)) → asVal τ (sem (get q) a) ≡ lookupRow (asRow bs) q)
      → (∀ (x : Ref Γ (val τ)) → asVal τ (sem (load x) a) ≡ lookupRow ρ x)
      → ∀ (r : Ref (vars us ++ Γ) (val τ))
      → asVal τ (sem (boundLoad us get load r) a) ≡ lookupRow (bindRow bs ρ) r
    boundLoad-correct []       []       get load a ρ gq lq r         = lq r
    boundLoad-correct (_ ∷ us) (v ∷ bs) get load a ρ gq lq here      = gq here
    boundLoad-correct (_ ∷ us) (v ∷ bs) get load a ρ gq lq (there r) =
      boundLoad-correct us bs (λ q → get (there q)) load a ρ (λ q → gq (there q)) lq r

  -- The scope of a body is sound: it has no loops, and reads one row.
  bodySound : ∀ p n s needed t → Sound needed (bodyScope p n s) t
  bodySound p n s needed t = record
    { Holds     = Holds
    ; lower-ok  = lower-ok
    ; loop-ok   = λ {_} {_} {_} {_} {_} {σ} _ r _ _ _ _ _ → ⊥-elim (BodySc.flat σ r)
    ; loop-past = λ σ _ r _ _ _ _ _ → ⊥-elim (BodySc.flat σ r)
    ; extend-ok = extend-ok
    }
    where
      Holds : ∀ {Γ I} → BodySc Γ I → ⟦ I ⟧ₒ → Row Γ → Set
      Holds {Γ} σ a ρ = ∀ {τ} (r : Ref Γ (val τ))
                      → asVal τ (sem (BodySc.load σ r) a) ≡ lookupRow ρ r

      lower-ok
        : ∀ {Γ I} {σ : BodySc Γ I} {a ρ} → Holds σ a ρ → ∀ u {τ} (e : Expr Γ τ)
        → asVal τ (sem (Lower.lowerOne (BodySc.load σ) (BodySc.flat σ) (resolve u e)) a)
          ≡ evalExpr u ρ e
      lower-ok {σ = σ} {a} {ρ} h u e =
        trans (lowerOne-correct (BodySc.load σ) (BodySc.flat σ) a ρ h (resolve u e))
              (resolve-correct u ρ e)

      extend-ok
        : ∀ {Γ I vs} {σ : BodySc Γ I} {a ρ} → Holds σ a ρ → ∀ u (es : Exprs Γ vs)
        → Holds (extendBody vs σ)
                (a , sem (lowerAll (λ u′ e → Lower.lowerOne (BodySc.load σ) (BodySc.flat σ)
                                                            (resolve u′ e)) u es) a)
                (bindRow (evalExprs u ρ es) ρ)
      extend-ok {vs = vs} {σ} {a} {ρ} h u es r =
        boundLoad-correct vs (evalExprs u ρ es) (λ q → proj q ∘ π₂)
          (λ x → BodySc.load σ x ∘ π₁) (a , b) ρ
          (λ q → trans (proj-correct q b)
                       (cong (λ z → lookupRow (asRow z) q)
                             (lowerAll-ok low a ρ (λ u′ e → lower-ok {σ = σ} {a} {ρ} h u′ e) u es)))
          (λ x → h x) r
        where
          low : Point → ∀ {τ} → Expr _ τ → _ ⇒ ValObj τ
          low u′ e = Lower.lowerOne (BodySc.load σ) (BodySc.flat σ) (resolve u′ e)

          b = sem (lowerAll low u es) a

  -- The body of an `each`, for object `j` of event `i`.
  lowerBody-correct
    : ∀ p n s needed u c fs Γ vs (body : Program (inner fs (vars vs ++ Γ))) i j m x
        (b : ⟦ TupObj vs ⟧ₒ) t (o : ⟦ StateObj p n s ⟧ₒ) part
    → readAt s t (sem (lowerBody p n s needed u c fs Γ vs body)
                      ((((((i , j) , (m , x)) , b) , t)) , o)) part
      ≡ readAt s t o part
        + (if m then adds s needed u part (run u (eachRow env c fs Γ (tupVal vs b) i j) x body)
           else 0ℚ)
  lowerBody-correct p n s needed u c fs Γ vs body i j m x b t o part =
    lowerIn-correct (bodySound p n s needed t) (rootBody fs Γ vs c)
      {((i , j) , (m , x)) , b} {eachRow env c fs Γ (tupVal vs b) i j}
      (λ r → eachLoad-correct fs Γ vs c i j (m , x) b r)
      body (mkKCtx u (π₁ ∘ π₂ ∘ π₁) (π₂ ∘ π₂ ∘ π₁)) o part

  lowerBody-past
    : ∀ p n s needed u c fs Γ vs (body : Program (inner fs (vars vs ++ Γ))) a t
        (o : ⟦ StateObj p n s ⟧ₒ)
    → Past {p} {n} s t o
    → Past {p} {n} s t (sem (lowerBody p n s needed u c fs Γ vs body) ((a , t) , o))
  lowerBody-past p n s needed u c fs Γ vs body a t o =
    lowerIn-past (bodySound p n s needed t) (rootBody fs Γ vs c) a body
      (mkKCtx u (π₁ ∘ π₂ ∘ π₁) (π₂ ∘ π₂ ∘ π₁)) o

  -- The printed loop runs the body over the objects of the event. That computes
  -- what the model takes `eachObj` to mean, as far as anything later can tell:
  -- the two states read the same at this stamp, and neither has a later one.
  -- (They differ in the totals with old stamps.)
  module _ (p : Plan) (n : ℕ) (s : Scratch) (needed : (s : Summary) → Site s → Point → Bool)
           (u : Point) (c : String) (top : ℕ) (fs : Fields) (Γ : Schema) (vs : Fields)
           (body : Program (inner fs (vars vs ++ Γ))) (i t : ℕ)
           (m : ⟦ I1 ⟧ₒ) (x : ⟦ F64 ⟧ₒ) (b : ⟦ TupObj vs ⟧ₒ) where

    private
      turn : ⟦ StateObj p n s ⟧ₒ → ℕ → ⟦ StateObj p n s ⟧ₒ
      turn o j = sem (lowerBody p n s needed u c fs Γ vs body) (((((i , j) , (m , x)) , b) , t) , o)

    eachLoop : ⟦ StateObj p n s ⟧ₒ → ⟦ StateObj p n s ⟧ₒ
    eachLoop o = foldl turn o (objectsOf env c top i)

    each-loop-correct
      : ∀ (o : ⟦ StateObj p n s ⟧ₒ) part
      → readAt s t (eachLoop o) part
        ≡ readAt s t (sem (gen (eachObj p n s needed u c top fs Γ vs body))
                          (o , ((i , t) , (m , (x , b))))) part
    each-loop-correct o part =
      trans (trans (Sum.reduce-foldl turn (λ o′ → readAt s t o′ part)
                      (λ j → if m then emits j else 0ℚ)
                      (λ o′ j → lowerBody-correct p n s needed u c fs Γ vs body i j m x b t o′ part)
                      (objectsOf env c top i) o)
                   (cong (readAt s t o part +_) (gate m (objectsOf env c top i))))
            (sym (gained-reads s t (eachAdds env p n s needed u c top fs Γ vs body i m x b) o part))
      where
        emits : ℕ → ℚ
        emits j = adds s needed u part (run u (eachRow env c fs Γ (tupVal vs b) i j) x body)

        gate : ∀ g js → Sum.reduce (λ j → if g then emits j else 0ℚ) js
                        ≡ (if g then Sum.reduce emits js else 0ℚ)
        gate true  js = refl
        gate false js = Sum.reduce-zero (λ _ → refl) js

    each-loop-past
      : ∀ (o : ⟦ StateObj p n s ⟧ₒ) → Past {p} {n} s t o → Past {p} {n} s t (eachLoop o)
    each-loop-past = over (objectsOf env c top i)
      where
        over : ∀ js o → Past {p} {n} s t o → Past {p} {n} s t (foldl turn o js)
        over []       o past = past
        over (j ∷ js) o past =
          over js _ (lowerBody-past p n s needed u c fs Γ vs body _ t o past)

------------------------------------------------------------------------
-- The kernel body
------------------------------------------------------------------------

  private
    ren-wk : ∀ {Γ Δ d c} (ρ : Ren Γ Δ) (x : Ref Δ c) → ren (wk {d = d} ρ) x ≡ past₁ (ren ρ x)
    ren-wk (_ ∷ ρ) here      = refl
    ren-wk (_ ∷ ρ) (there x) = ren-wk ρ x

    lookup-wk : ∀ {Γ Δ c m d} (v : ⟦ d ⟧ᶜ) (r : Row Γ) (ρ : Ren Γ Δ) (x : Ref Δ c)
              → lookupSource {Γ = column m d ∷ Γ} (v ∷ r) (ren (wk ρ) x) ≡ lookupSource r (ren ρ x)
    lookup-wk v r ρ x =
      trans (cong (lookupSource (v ∷ r)) (ren-wk ρ x)) (lookup-past₁ v r (ren ρ x))

  -- Binding more values, on both sides, keeps a renamed row reading.
  join-reads
    : ∀ {Γ Δ I} vs {ws} (ρ : Ren (vars ws ++ Γ) Δ)
        (x : I ⇒ TupObj vs) (y : I ⇒ TupObj ws) (a : ⟦ I ⟧ₒ)
        (r : Row Γ) (r′ : Row Δ)
    → Reads ρ (bindRow (tupVal ws (sem y a)) r) r′
    → Reads (joinʳ vs ρ)
        (bindRow (tupVal (vs ++ ws) (sem (appendT vs x y) a)) r)
        (bindRow (tupVal vs (sem x a)) r′)
  join-reads []       ρ x y a r r′ h z         = h z
  join-reads (_ ∷ vs) ρ x y a r r′ h here      = refl
  join-reads (_ ∷ vs) ρ x y a r r′ h (there z) =
    trans (lookup-wk _ _ (joinʳ vs ρ) z)
          (join-reads vs ρ (π₂ ∘ x) y a r r′ (λ {c} → h {c}) z)

  module _ {Γ} {event : ℕ → Event Γ} (st : Stores env event)
           (p : Plan) (n : ℕ) (s : Scratch)
           (needed : (s : Summary) → Site s → Point → Bool) where

    -- What the program emits for event `i`, if the mask lets it.
    added : Program Γ → KernelCtx IDX → ℕ → Part p n s → ℚ
    added prog ctx i = addedAt p n s needed i (row (event i)) prog ctx

    -- The scope of the kernel is sound: the columns hold the events, and a
    -- renamed row reads the event's.
    private
      rootSound : ∀ t → Sound needed (rootScope Γ p n s needed) t
      rootSound t = record
        { Holds     = Holds
        ; lower-ok  = lower-ok
        ; loop-ok   = λ {_} {_} {_} {_} {_} {σ} {a} {ρ′} h → loop-ok {σ = σ} {a} {ρ′} h
        ; loop-past = loop-past
        ; extend-ok = extend-ok
        }
        where
          open RootSc using (ws) renaming (index to ixᵣ; bound to bndᵣ)

          Holds : ∀ {Δ I} → RootSc Γ Δ I → ⟦ I ⟧ₒ → Row Δ → Set
          Holds σ a ρ′ =
            Reads (RootSc.ρ σ) (rootRow st nominal (ws σ) (sem (bndᵣ σ) a) (sem (ixᵣ σ) a)) ρ′

          lower-ok
            : ∀ {Δ I} {σ : RootSc Γ Δ I} {a ρ′} → Holds σ a ρ′
            → ∀ u {τ} (e : Expr Δ τ)
            → asVal τ (sem (lowerIn-root σ u e) a) ≡ evalExpr u ρ′ e
          lower-ok {σ = σ} {a} h u e =
            trans (lowerScalar-correct st u (ws σ) (ixᵣ σ) (bndᵣ σ) (rename (RootSc.ρ σ) e) a)
                  (rename-eval u (RootSc.ρ σ) _ _ h e)

          extend-ok
            : ∀ {Δ I vs} {σ : RootSc Γ Δ I} {a ρ′} → Holds σ a ρ′ → ∀ u (es : Exprs Δ vs)
            → Holds (extendRoot vs σ) (a , sem (lowerAll (lowerIn-root σ) u es) a)
                    (bindRow (evalExprs u ρ′ es) ρ′)
          extend-ok {vs = vs} {σ} {a} {ρ′} h u es x =
            trans (join-reads vs (RootSc.ρ σ) π₂ (bndᵣ σ ∘ π₁) (a , b) _ ρ′ h x)
                  (cong (λ v → lookupRow (bindRow v ρ′) x)
                        (lowerAll-ok (lowerIn-root σ) a ρ′
                                     (λ u′ e → lower-ok {σ = σ} {a} {ρ′} h u′ e) u es))
            where b = sem (lowerAll (lowerIn-root σ) u es) a

          loop-past
            : ∀ {Δ I fs vs m′} (σ : RootSc Γ Δ I) (a : ⟦ I ⟧ₒ) (r : Ref Δ (objs m′ fs))
                (es : Exprs Δ vs) (body : Program (inner fs (vars vs ++ Δ)))
                (ctx : KernelCtx I) (o : ⟦ StateObj p n s ⟧ₒ)
            → Past {p} {n} s t o
            → Past {p} {n} s t (sem (loopRoot p n s needed σ r es body ctx) ((a , t) , o))
          loop-past {fs = fs} {vs} σ a r es body ctx o _ =
            gained-past s t
              (eachAdds env p n s needed u (refName (source at)) (Within.bound at) fs Γ (vs ++ ws σ)
                 (renameᵖ (innerʳ fs (joinʳ vs (RootSc.ρ σ))) body) (sem (ixᵣ σ) a)
                 (sem (KernelCtx.kMask ctx) a) (sem (KernelCtx.kWeight ctx) a)
                 (sem (appendT vs (lowerAll (lowerIn-root σ) u es) (bndᵣ σ)) a)) o
            where
              u  = KernelCtx.kUniverse ctx
              at = ren (RootSc.ρ σ) r

          -- An `eachObj` adds what `each` emits for the event.
          loop-ok
            : ∀ {Δ I fs vs m′} {σ : RootSc Γ Δ I} {a ρ′} → Holds σ a ρ′
            → ∀ (r : Ref Δ (objs m′ fs)) (es : Exprs Δ vs)
                (body : Program (inner fs (vars vs ++ Δ)))
                (ctx : KernelCtx I) (o : ⟦ StateObj p n s ⟧ₒ) c
            → readAt s t (sem (loopRoot p n s needed σ r es body ctx) ((a , t) , o)) c
              ≡ readAt s t o c + addedAt p n s needed a ρ′ (forObjects r es body) ctx c
          loop-ok {Δ} {fs = fs} {vs} {σ = σ} {a} {ρ′} h r es body ctx o c =
            trans (gained-reads s t
                     (eachAdds env p n s needed u coll top fs Γ (vs ++ ws σ) body′ i m x b) o c)
                  (cong (λ z → readAt s t o c + (if m then z else 0ℚ)) (sym by-object))
            where
              u = KernelCtx.kUniverse ctx
              i = sem (ixᵣ σ) a
              m = sem (KernelCtx.kMask ctx) a
              x = sem (KernelCtx.kWeight ctx) a
              b = sem (appendT vs (lowerAll (lowerIn-root σ) u es) (bndᵣ σ)) a
              at = ren (RootSc.ρ σ) r
              coll = refName (source at)
              top = Within.bound at
              body′ = renameᵖ (innerʳ fs (joinʳ vs (RootSc.ρ σ))) body

              objectOf : ℕ → ORow fs
              objectOf = objectAt fs (Env.objNum env coll) (Env.objBool env coll)

              vals′ : ORow (vs ++ ws σ)
              vals′ = tupVal (vs ++ ws σ) b

              emits : ℕ → ℚ
              emits j = adds s needed u c (run u (eachRow env coll fs Γ vals′ i j) x body′)

              collection : objects ρ′ r ≡ map objectOf (objectsOf env coll top i)
              collection =
                trans (sym (reads-objects (RootSc.ρ σ) _ ρ′ h r))
                      (coll-lookup st (ws σ) (source at) (tupVal (ws σ) (sem (bndᵣ σ) a)) i)

              inside : Row (vars vs ++ Δ)
              inside = bindRow (evalExprs u ρ′ es) ρ′

              perItem : ORow fs → List Emission
              perItem ob = run u (innerRow ob inside) x body

              per-object : ORow fs → ℚ
              per-object ob = adds s needed u c (perItem ob)

              columns : Agrees (λ y → Env.numCol env y i) (λ y → Env.boolCol env y i)
                               (row (event i))
              columns = record
                { agreeNum  = λ y → storesNum st y i
                ; agreeBool = λ y → storesBool st y i
                }

              bound-reads : Reads (joinʳ vs (RootSc.ρ σ)) (bindRow vals′ (row (event i))) inside
              bound-reads z =
                trans (join-reads vs (RootSc.ρ σ) (lowerAll (lowerIn-root σ) u es)
                         (bndᵣ σ) a (row (event i)) ρ′ h z)
                      (cong (λ v → lookupRow (bindRow v ρ′) z)
                            (lowerAll-ok (lowerIn-root σ) a ρ′
                               (λ u′ e → lower-ok {σ = σ} {a} {ρ′} h u′ e) u es))

              reads : ∀ j → Reads (innerʳ fs (joinʳ vs (RootSc.ρ σ)))
                                  (eachRow env coll fs Γ vals′ i j)
                                  (innerRow (objectOf j) inside)
              reads j z =
                trans (cong (λ ρ″ → lookupSource ρ″ (ren (innerʳ fs (joinʳ vs (RootSc.ρ σ))) z))
                            (sym (innerRow-bound fs (objectOf j) vals′ (row (event i)) columns)))
                      (inner-reads fs (joinʳ vs (RootSc.ρ σ)) _ inside bound-reads
                                   (objectOf j) z)

              same : ∀ j → per-object (objectOf j) ≡ emits j
              same j =
                cong (adds s needed u c)
                     (sym (run-rename u (innerʳ fs (joinʳ vs (RootSc.ρ σ))) _ _ (reads j) x body))

              by-object
                : adds s needed u c (run u ρ′ x (forObjects r es body))
                  ≡ Sum.reduce emits (objectsOf env coll top i)
              by-object =
                trans (Sum.reduce-concatMap (contrib s needed u c) perItem (objects ρ′ r))
                  (trans (cong (Sum.reduce per-object) collection)
                    (trans (Sum.reduce-map per-object objectOf (objectsOf env coll top i))
                           (Sum.reduce-cong same (objectsOf env coll top i))))

      rootHolds : ∀ i → Reads (RootSc.ρ (rootSc {Γ})) (row (event i)) (row (event i))
      rootHolds i z = trans (cong (lookupSource (row (event i))) (ren-id z)) (lookup-itself (row (event i)) z)

    lower-correct
      : ∀ (prog : Program Γ) ctx i t (o : ⟦ StateObj p n s ⟧ₒ) c
      → readAt s t (sem (lowerProgram p n s needed prog ctx) ((i , t) , o)) c
        ≡ readAt s t o c + added prog ctx i c
    lower-correct prog ctx i t o c =
      lowerIn-correct (rootSound t) rootSc {i} {row (event i)} (rootHolds i) prog ctx o c

    lower-past
      : ∀ (prog : Program Γ) ctx i t (o : ⟦ StateObj p n s ⟧ₒ)
      → Past {p} {n} s t o
      → Past {p} {n} s t (sem (lowerProgram p n s needed prog ctx) ((i , t) , o))
    lower-past prog ctx i t o =
      lowerIn-past (rootSound t) rootSc i prog ctx o

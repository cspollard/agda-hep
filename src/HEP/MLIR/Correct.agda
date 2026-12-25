{-# OPTIONS --without-K --safe #-}

-- The lowering is correct in the model of `HEP.MLIR.Model`: one iteration of a
-- kernel body adds to every cell of the output tensors exactly what the core
-- program emits for the events of that iteration.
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
open import Data.List.Base using (List; []; _∷_; _++_; foldl; foldr; map; concatMap; allFin)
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
open import HEP.DSL.Rename using (Ren; _∷_; ren; ren-id; rename; innerʳ)
open import HEP.DSL.Arrow using (wk)
open import HEP.Semantics.Reads using (Reads; rename-eval; inner-reads; run-rename)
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

-- The columns hold the events: the structure-of-arrays view of the input.
record Stores {Γ} (env : Env) (event : ℕ → Event Γ) : Set where
  field
    storesNum  : ∀ (r : Ref Γ (val num)) j
               → Env.numCol env (refName r) j ≡ lookupRow (row (event j)) r
    storesBool : ∀ (r : Ref Γ (val bool)) j
               → Env.boolCol env (refName r) j ≡ lookupRow (row (event j)) r
    storesWgt  : ∀ j → Env.wgtCol env j ≡ weight (event j)
    -- A collection is ragged arrays: event `i` owns the slice of every field
    -- array between its offset and the next.
    storesObjs : ∀ {fs} (r : Ref Γ (objs fs)) i
               → lookupRow (row (event i)) r
                 ≡ map (objectAt fs (Env.objNum env (refName r))
                                    (Env.objBool env (refName r)))
                       (objectsOf env (refName r) i)

open Stores

------------------------------------------------------------------------
-- Expressions
------------------------------------------------------------------------

module _ (env : Env) where
  open Interpret (gens env) using () renaming (⟦_⟧ to sem)

  private
    numAt-nums : ∀ w f l → numAt w (nums w f) l ≡ f l
    numAt-nums one       f zero = refl
    numAt-nums (batch B) f l    = refl

    maskAt-masks : ∀ w f l → maskAt w (masks w f) l ≡ f l
    maskAt-masks one       f zero = refl
    maskAt-masks (batch B) f l    = refl

  -- Lane `l` of a lowered value.
  lane : ∀ w τ → ⟦ ValObj w τ ⟧ₒ → Fin (lanes w) → ⟦ τ ⟧ᵀ
  lane w num  = numAt w
  lane w bool = maskAt w

  private
    cong₃ : ∀ {A B C D : Set} (f : A → B → C → D) {a a′ b b′ c c′}
          → a ≡ a′ → b ≡ b′ → c ≡ c′ → f a b c ≡ f a′ b′ c′
    cong₃ f refl refl refl = refl

  -- A term computes its expression on a row, if its columns read that row.
  module _ {A : Obj} {Δ : Schema}
           (load : ∀ {τ} → Ref Δ (val τ) → A ⇒ ValObj one τ)
           (flat : ∀ {gs} → Ref Δ (objs gs) → ⊥)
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
  innerLoad-correct fs Γ vs c ix jx bx a {τ} r = objects fs r
    where
      i = sem ix a
      j = sem jx a
      b = sem bx a
      numAt′  = λ x → Env.numCol env x i
      boolAt′ = λ x → Env.boolCol env x i
      evs = eventRow numAt′ boolAt′ Γ

      evCol : String → _ ⇒ ValObj one τ
      evCol x = loadCol one τ x ∘ ix

      objCol : String → _ ⇒ ValObj one τ
      objCol f = loadObj τ c f ∘ jx

      -- An event column, looked up by name.
      events : ∀ {σ} (e : Ref (scalars Γ) (val σ))
             → asVal σ (sem (loadCol one σ (refName e)) i) ≡ lookupRow (scalarRow Γ evs) e
      events {num} e =
        sym (trans (cong (λ ρ → lookupRow ρ e)
                         (scalarRow-from Γ evs (eventRow-agrees numAt′ boolAt′ Γ)))
                   (lookup-innerNum (λ _ → 0ℚ) (λ _ → false) numAt′ boolAt′ [] Γ e))
      events {bool} e =
        sym (trans (cong (λ ρ → lookupRow ρ e)
                         (scalarRow-from Γ evs (eventRow-agrees numAt′ boolAt′ Γ)))
                   (lookup-innerBool (λ _ → 0ℚ) (λ _ → false) numAt′ boolAt′ [] Γ e))

      col-ok : ∀ σ x → asVal σ (sem (loadCol one σ x ∘ ix) a)
                       ≡ asVal σ (sem (loadCol one σ x) i)
      col-ok num  x = refl
      col-ok bool x = refl

      -- Past the object's fields: the bound values, then the event columns.
      values
        : ∀ us (bs : ⟦ TupObj us ⟧ₒ) (e : Ref (scalars (vars us ++ Γ)) (val τ))
            (get : Ref (vars us) (val τ) → _ ⇒ ValObj one τ)
        → (∀ q → asVal τ (sem (get q) a) ≡ lookupRow (asRow (tupVal us bs)) q)
        → asVal τ (sem (innerCase [] us e objCol get evCol) a)
          ≡ lookupRow (scalarRow (vars us ++ Γ) (bindRow (tupVal us bs) evs)) e
      values []       bs e         get get-ok = trans (col-ok τ (refName e)) (events e)
      values (_ ∷ us) (b₀ , bs) here      get get-ok = get-ok here
      values (_ ∷ us) (b₀ , bs) (there e) get get-ok =
        values us bs e (λ q → get (there q)) (λ q → get-ok (there q))

      -- The object's fields come first.
      objects
        : ∀ gs (e : Ref (inner gs (vars vs ++ Γ)) (val τ))
        → asVal τ (sem (innerCase gs vs e objCol (λ q → proj q ∘ bx) evCol) a)
          ≡ lookupRow (innerRow (objectAt gs (Env.objNum env c) (Env.objBool env c) j)
                                (bindRow (tupVal vs b) evs)) e
      objects []                 e         =
        values vs b e (λ q → proj q ∘ bx) (λ q → proj-correct q b)
      objects ((n , num)  ∷ gs) here      = refl
      objects ((n , bool) ∷ gs) here      = refl
      objects ((n , num)  ∷ gs) (there e) = objects gs e
      objects ((n , bool) ∷ gs) (there e) = objects gs e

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

      load : ∀ {τ} → Ref (inner fs (vars ws ++ Γ)) (val τ) → ItemDom ws ⇒ ValObj one τ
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
    : ∀ fs Γ ws c {it st τ} (items : Exprs (inner fs (vars ws ++ Γ)) it) (start : Exprs [] st)
        (step : Exprs (vars (st ++ it)) st) (result : Expr (vars st) τ) i b
    → asVal τ (sem (lowerResult st result)
                 (foldl (λ s j → sem (lowerTurn fs Γ ws c items step) (((i , j) , b) , s))
                        (sem (lowerStart start) (lift tt))
                        (objectsOf env c i)))
      ≡ foldAt env c fs Γ ws items start step result (tupVal ws b) i
  loop-body-correct fs Γ ws c {st = st} items start step result i b =
    trans (lowerOne-correct proj (noCollsV st) final (asRow (tupVal st final))
             (λ r → proj-correct r final) result)
          (cong (λ s → evalExpr nominal (asRow s) result)
                (fusion (algebra (sem (lowerStart start) (lift tt))
                                 (λ s j → sem (lowerTurn fs Γ ws c items step) (((i , j) , b) , s)))
                        _ (tupVal st)
                        (lowerTup-correct (λ ()) (λ ()) (lift tt) [] (λ ()) start)
                        (λ s j → turn-correct fs Γ ws c items step i j b s)
                        (objectsOf env c i)))
    where
      final = foldl (λ s j → sem (lowerTurn fs Γ ws c items step) (((i , j) , b) , s))
                    (sem (lowerStart start) (lift tt))
                    (objectsOf env c i)

  private
    lane-val : ∀ τ (v : ⟦ ValObj one τ ⟧ₒ) l → lane one τ v l ≡ asVal τ v
    lane-val num  v l = refl
    lane-val bool v l = refl

    val-extract : ∀ w τ (x : ⟦ ValObj w τ ⟧ₒ) l → asVal τ (extract w τ x l) ≡ lane w τ x l
    val-extract w num  x l = refl
    val-extract w bool x l = refl

    -- A bound value, read from the tuple.
    projAt-correct
      : ∀ {w ws τ} (r : Ref (vars ws) (val τ)) x l
      → lane w τ (sem (projAt r) x) l ≡ lookupRow (asRow (tupVal ws (extractTup w ws x l))) r
    projAt-correct {ws = []}    ()
    projAt-correct {w} {_ ∷ _} {τ} here      x        l = sym (val-extract w τ _ l)
    projAt-correct {ws = _ ∷ _}    (there r) (_ , xs) l = projAt-correct r xs l

    -- A column of a schema with bound values ahead of the input columns.
    splitRef-correct
      : ∀ {w A τ} ws {Γ} (r : Ref (vars ws ++ Γ) (val τ))
          (bound : Ref (vars ws) (val τ) → A ⇒ ValObj w τ)
          (input : Ref Γ (val τ) → A ⇒ ValObj w τ)
          (a : ⟦ A ⟧ₒ) (l : Fin (lanes w)) (vals : ORow ws) (ρ : Row Γ)
      → (∀ q → lane w τ (sem (bound q) a) l ≡ lookupRow (asRow vals) q)
      → (∀ x → lane w τ (sem (input x) a) l ≡ lookupRow ρ x)
      → lane w τ (sem (splitRef ws r bound input) a) l ≡ lookupRow (bindRow vals ρ) r
    splitRef-correct []       r         bound input a l []       ρ bq iq = iq r
    splitRef-correct (_ ∷ ws) here      bound input a l (v ∷ vals) ρ bq iq = bq here
    splitRef-correct (_ ∷ ws) (there r) bound input a l (v ∷ vals) ρ bq iq =
      splitRef-correct ws r (λ q → bound (there q)) input a l vals ρ (λ q → bq (there q)) iq

  -- A collection is past the bound values.
  coll-lookup
    : ∀ {Γ} {event : ℕ → Event Γ} (st : Stores env event) ws {fs}
        (c : Ref (vars ws ++ Γ) (objs fs)) (vals : ORow ws) i
    → lookupRow (bindRow vals (row (event i))) c
      ≡ map (objectAt fs (Env.objNum env (refName c)) (Env.objBool env (refName c)))
            (objectsOf env (refName c) i)
  coll-lookup st []       c         []         i = storesObjs st c i
  coll-lookup st (_ ∷ ws) (there c) (v ∷ vals) i = coll-lookup st ws c vals i

  module _ {Γ} {event : ℕ → Event Γ} (st : Stores env event) (w : Width) (u : Point) where

    private
      binary : ∀ {a b c : Set} (f : a → b → c) {x x′ y y′}
             → x ≡ x′ → y ≡ y′ → f x y ≡ f x′ y′
      binary f refl refl = refl

      if-cong : ∀ {A : Set} {b b′ : Bool} {x x′ y y′ : A}
              → b ≡ b′ → x ≡ x′ → y ≡ y′
              → (if b then x else y) ≡ (if b′ then x′ else y′)
      if-cong refl refl refl = refl

    -- The row of lane `l` when the values `b` are bound and the event index is `i`.
    rootRow : ∀ ws → ⟦ TupObjAt w ws ⟧ₒ → ℕ → Fin (lanes w) → Row (vars ws ++ Γ)
    rootRow ws b i l = bindRow (tupVal ws (extractTup w ws b l)) (row (event (eventAt w i l)))

    lowerScalar-correct
      : ∀ {I τ} ws (index : I ⇒ IDX) (bound : I ⇒ TupObjAt w ws)
          (e : Expr (vars ws ++ Γ) τ) (at₀ : ⟦ I ⟧ₒ) l
      → lane w τ (sem (lowerScalar w ws index bound u e) at₀) l
        ≡ evalExpr u (rootRow ws (sem bound at₀) (sem index at₀) l) e
    lowerScalar-correct ws index bound (fold {fs} {τ = τ} r items start step result) at₀ l =
      trans (lane-vals τ _)
        (trans (resolve-correct u _ result)
          (cong (λ s → evalExpr u (asRow s) result)
            (trans (cata-cong (resolves-correct u [] start) one-step (objectsOf env c n))
              (trans (sym (cata-map alg objectOf (objectsOf env c n)))
                     (cong (cata alg) (sym (coll-lookup st ws r bvals n)))))))
      where
        n = eventAt w (sem index at₀) l
        c = refName r
        bvals = tupVal ws (extractTup w ws (sem bound at₀) l)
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

        lane-vals : ∀ σ (f : Fin (lanes w) → ⟦ σ ⟧ᵀ)
                  → lane w σ (vals w σ f) l ≡ f l
        lane-vals num  f = numAt-nums w f l
        lane-vals bool f = maskAt-masks w f l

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
    lowerScalar-correct ws index bound (col {num} r) at₀ l =
      splitRef-correct ws r (λ q → projAt q ∘ bound)
        (λ x → loadCol w num (refName x) ∘ index) at₀ l (tupVal ws (extractTup w ws (sem bound at₀) l))
        (row (event (eventAt w (sem index at₀) l)))
        (λ q → projAt-correct q (sem bound at₀) l)
        (λ x → trans (numAt-nums w _ l) (storesNum st x _))
    lowerScalar-correct ws index bound (col {bool} r) at₀ l =
      splitRef-correct ws r (λ q → projAt q ∘ bound)
        (λ x → loadCol w bool (refName x) ∘ index) at₀ l (tupVal ws (extractTup w ws (sem bound at₀) l))
        (row (event (eventAt w (sem index at₀) l)))
        (λ q → projAt-correct q (sem bound at₀) l)
        (λ x → trans (maskAt-masks w _ l) (storesBool st x _))
    lowerScalar-correct ws index bound (lit q) at₀ l  = numAt-nums w _ l
    lowerScalar-correct ws index bound (litB b) at₀ l = maskAt-masks w _ l
    lowerScalar-correct ws index bound (add a b) at₀ l =
      trans (numAt-nums w _ l) (binary _+_ (lowerScalar-correct ws index bound a at₀ l) (lowerScalar-correct ws index bound b at₀ l))
    lowerScalar-correct ws index bound (mul a b) at₀ l =
      trans (numAt-nums w _ l) (binary _*_ (lowerScalar-correct ws index bound a at₀ l) (lowerScalar-correct ws index bound b at₀ l))
    lowerScalar-correct ws index bound (ge a b) at₀ l =
      trans (maskAt-masks w _ l)
        (binary (λ x y → y ≤ᵇ x) (lowerScalar-correct ws index bound a at₀ l) (lowerScalar-correct ws index bound b at₀ l))
    lowerScalar-correct ws index bound (eqN a b) at₀ l =
      trans (maskAt-masks w _ l)
        (binary (λ x y → does (x ℚP.≟ y))
                (lowerScalar-correct ws index bound a at₀ l) (lowerScalar-correct ws index bound b at₀ l))
    lowerScalar-correct ws index bound (andB a b) at₀ l =
      trans (maskAt-masks w _ l) (binary _∧_ (lowerScalar-correct ws index bound a at₀ l) (lowerScalar-correct ws index bound b at₀ l))
    lowerScalar-correct ws index bound (orB a b) at₀ l =
      trans (maskAt-masks w _ l) (binary _∨_ (lowerScalar-correct ws index bound a at₀ l) (lowerScalar-correct ws index bound b at₀ l))
    lowerScalar-correct ws index bound (notB a) at₀ l =
      trans (maskAt-masks w _ l) (cong not (lowerScalar-correct ws index bound a at₀ l))
    lowerScalar-correct ws index bound (ite {num} c t f) at₀ l =
      trans (numAt-nums w _ l)
        (if-cong (lowerScalar-correct ws index bound c at₀ l) (lowerScalar-correct ws index bound t at₀ l) (lowerScalar-correct ws index bound f at₀ l))
    lowerScalar-correct ws index bound (ite {bool} c t f) at₀ l =
      trans (maskAt-masks w _ l)
        (if-cong (lowerScalar-correct ws index bound c at₀ l) (lowerScalar-correct ws index bound t at₀ l) (lowerScalar-correct ws index bound f at₀ l))
    lowerScalar-correct ws index bound (varied v s a b) at₀ l with active u v s
    ... | true  = lowerScalar-correct ws index bound b at₀ l
    ... | false = lowerScalar-correct ws index bound a at₀ l

------------------------------------------------------------------------
-- The accumulation steps
------------------------------------------------------------------------

  accum-correct
    : ∀ {I} (w : Width) (p : Plan) (v h m : ℕ) (lo hi : Decimal)
        (msk : I ⇒ MaskObj w) (wgt obs : I ⇒ NumObj w)
        i (t : ⟦ HistObj p ⟧ₒ) ix
    → sem (accum w p v h (mkAxis (suc m) lo hi) msk wgt obs) (i , t) ix
      ≡ t ix + Sum.reduce
                 (λ l → fillDelta v h (binOf (mkAxis (suc m) lo hi) (numAt w (sem obs i) l))
                          (maskAt w (sem msk i) l) (numAt w (sem wgt i) l)
                          (numAt w (sem obs i) l) ix)
                 (allFin (lanes w))
  accum-correct one p v h m lo hi msk wgt obs i t ix =
    cong (t ix +_) (sym (ℚP.+-identityʳ _))
  accum-correct (batch B) p v h m lo hi msk wgt obs i t ix =
    Sum.reduce-foldl
      (λ t′ l → addTensor t′ (fillDelta v h
                  (binOf (mkAxis (suc m) lo hi) (sem obs i l))
                  (sem msk i l) (sem wgt i l) (sem obs i l)))
      (λ t′ → t′ ix)
      (λ l → fillDelta v h (binOf (mkAxis (suc m) lo hi) (sem obs i l))
                (sem msk i l) (sem wgt i l) (sem obs i l) ix)
      (λ _ _ → refl) (allFin B) t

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
  settled-+ (perEvent L f) t (y , st) (vh , (b , k)) x d =
    sub-+ x d (atSquare k (squares (running t y st) (vh , b)))

  -- Adding `d` to each total adds this to the sum of their squares.
  squares-+ : ∀ {L nv nh nb} (y d y′ : ScratchIx L nv nh nb → ℚ) c
            → (∀ l → y′ (l , c) ≡ y (l , c) + d (l , c))
            → squares y′ c
              ≡ squares y c + Sum.reduce (λ l → growth (d (l , c)) (y (l , c))) (allFin L)
  squares-+ {L} y d y′ c q =
    trans (Sum.reduce-cong (λ l → trans (cong (λ z → z * z) (q l))
                                        (square-+ (y (l , c)) (d (l , c)))) (allFin L))
          (Sum.reduce-∙ (λ l → y (l , c) * y (l , c)) (λ l → growth (d (l , c)) (y (l , c)))
                        (allFin L))

  -- The state of a kernel, from the parts an accumulation through the scratch
  -- changes and the one it does not.
  join : ∀ {p n L f} → ⟦ EventObj p L ⟧ₒ → ⟦ CutObj p n ⟧ₒ → ⟦ StateObj p n (perEvent L f) ⟧ₒ
  join (h , scr) c = (h , c) , scr

  -- What one fill adds to each part, whatever was there.
  fillGain : ∀ {p n L f} → ℕ → ℕ → ℕ → ℕ → Bool → ℚ → ℚ → Part p n (perEvent L f) → ℚ
  fillGain ln v h b m w x (out (histCell (vh , (b′ , k)))) =
    if m ∧ isBin v h b (vh , b′) then momentAt k (mkMoments w 0ℚ (w * x)) else 0ℚ
  fillGain ln v h b m w x (out (cutCell _)) = 0ℚ
  fillGain ln v h b m w x (total (l , c)) =
    if m ∧ ((toℕ l ≡ᵇ ln) ∧ isBin v h b c) then w else 0ℚ

  eventFill-reads
    : ∀ {p n L f} t ln v h b m w x₀ (σ : ⟦ EventObj p L ⟧ₒ) (cuts : ⟦ CutObj p n ⟧ₒ)
        (c : Part p n (perEvent L f))
    → readAt (perEvent L f) t (join {p} {n} {L} {f} (eventFill t ln v h b m w x₀ σ) cuts) c
      ≡ readAt (perEvent L f) t (join {p} {n} {L} {f} σ cuts) c
        + fillGain {p} {n} {L} {f} ln v h b m w x₀ c
  eventFill-reads {p} {n} {L} {f} t ln v h b m w x₀ (hist , (y , s)) cuts = go
    where
      after = eventFill t ln v h b m w x₀ (hist , (y , s))
      y′ = proj₁ (proj₂ after)
      s′ = proj₂ (proj₂ after)

      Bins = BinIx (nVarSlots p) (nHistSlots p) (nBinSlots p)

      gainAt : Fin L × Bins → ℚ
      gainAt (l , c) = if m ∧ ((toℕ l ≡ᵇ ln) ∧ isBin v h b c) then w else 0ℚ

      stamped : ∀ q m sv yv
              → (if (if q then t else sv) ≡ᵇ t
                 then (if q then (if sv ≡ᵇ t then yv else 0ℚ) + (if m then w else 0ℚ) else yv)
                 else 0ℚ)
                ≡ (if sv ≡ᵇ t then yv else 0ℚ) + (if m ∧ q then w else 0ℚ)
      stamped true  true  sv yv rewrite ≡ᵇ-refl′ t = refl
      stamped true  false sv yv rewrite ≡ᵇ-refl′ t = refl
      stamped false true  sv yv = sym (ℚP.+-identityʳ _)
      stamped false false sv yv = sym (ℚP.+-identityʳ _)

      total-gain : ∀ ix → running t y′ s′ ix ≡ running t y s ix + gainAt ix
      total-gain (l , c) = stamped ((toℕ l ≡ᵇ ln) ∧ isBin v h b c) m (s (l , c)) (y (l , c))

      grown : Bins → ℚ
      grown c = Sum.reduce (λ l → if toℕ l ≡ᵇ ln then growth w (running t y s (l , c)) else 0ℚ)
                           (allFin L)

      hit : Bins → Bool
      hit c = m ∧ isBin v h b c

      one-lane : ∀ m q b′ r
               → growth (if m ∧ (q ∧ b′) then w else 0ℚ) r
                 ≡ (if m ∧ b′ then (if q then growth w r else 0ℚ) else 0ℚ)
      one-lane true  true  true  r = refl
      one-lane true  true  false r = ℚP.*-zeroˡ (0ℚ + (r + r))
      one-lane true  false true  r = ℚP.*-zeroˡ (0ℚ + (r + r))
      one-lane true  false false r = ℚP.*-zeroˡ (0ℚ + (r + r))
      one-lane false q     b′    r = ℚP.*-zeroˡ (0ℚ + (r + r))

      gate-out : ∀ g (φ : Fin L → ℚ)
               → Sum.reduce (λ l → if g then φ l else 0ℚ) (allFin L)
                 ≡ (if g then Sum.reduce φ (allFin L) else 0ℚ)
      gate-out true  φ = refl
      gate-out false φ = Sum.reduce-zero (λ _ → refl) (allFin L)

      squares-gain : ∀ c → squares (running t y′ s′) c
                           ≡ squares (running t y s) c + (if hit c then grown c else 0ℚ)
      squares-gain c =
        trans (squares-+ (running t y s) gainAt (running t y′ s′) c (λ l → total-gain (l , c)))
          (cong (squares (running t y s) c +_)
            (trans (Sum.reduce-cong (λ l → one-lane m (toℕ l ≡ᵇ ln) (isBin v h b c)
                                                    (running t y s (l , c))) (allFin L))
                   (gate-out (hit c) (λ l → if toℕ l ≡ᵇ ln then growth w (running t y s (l , c))
                                            else 0ℚ))))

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

      go : ∀ c → readAt (perEvent L f) t (join {p} {n} {L} {f} after cuts) c
                 ≡ readAt (perEvent L f) t (join {p} {n} {L} {f} (hist , (y , s)) cuts) c
                   + fillGain {p} {n} {L} {f} ln v h b m w x₀ c
      go (total ix)        = total-gain ix
      go (out (cutCell i)) = sym (ℚP.+-identityʳ (cuts i))
      go (out (histCell (vh , (b′ , k)))) =
        trans (cong (λ q → (hist (vh , (b′ , k)) + added) - atSquare k q) (squares-gain (vh , b′)))
              (moment (hit (vh , b′)) k (hist (vh , (b′ , k)))
                      (squares (running t y s) (vh , b′)) (grown (vh , b′)))
        where
          added = if hit (vh , b′)
                  then momentAt k (mkMoments w (grown (vh , b′)) (w * x₀)) else 0ℚ

  eventFill-past
    : ∀ {p n L f} t ln v h b m w x (σ : ⟦ EventObj p L ⟧ₒ) (cuts : ⟦ CutObj p n ⟧ₒ)
    → Past {p} {n} (perEvent L f) t (join {p} {n} {L} {f} σ cuts)
    → Past {p} {n} (perEvent L f) t (join {p} {n} {L} {f} (eventFill t ln v h b m w x σ) cuts)
  eventFill-past t ln v h b m w x (hist , (y , s)) cuts past (l , c) =
    either ((toℕ l ≡ᵇ ln) ∧ isBin v h b c)
    where
      either : ∀ q → (if q then t else s (l , c)) ≤ℕ t
      either true  = ℕP.≤-refl
      either false = past (l , c)

  -- An accumulation through the scratch adds each lane's fill.
  accumEvent-correct
    : ∀ {I n f} (w : Width) (p : Plan) (L v h m : ℕ) (lo hi : Decimal)
        (msk : I ⇒ MaskObj w) (wgt obs : I ⇒ NumObj w) i t ln
        (σ : ⟦ EventObj p L ⟧ₒ) (cuts : ⟦ CutObj p n ⟧ₒ) (c : Part p n (perEvent L f))
    → readAt (perEvent L f) t
        (join {p} {n} {L} {f}
          (sem (accumEvent w p L v h (mkAxis (suc m) lo hi) msk wgt obs) ((i , (t , ln)) , σ)) cuts) c
      ≡ readAt (perEvent L f) t (join {p} {n} {L} {f} σ cuts) c
        + Sum.reduce
            (λ l → fillGain {p} {n} {L} {f} (laneOf w ln l) v h
                     (binOf (mkAxis (suc m) lo hi) (numAt w (sem obs i) l))
                     (maskAt w (sem msk i) l) (numAt w (sem wgt i) l) (numAt w (sem obs i) l) c)
            (allFin (lanes w))
  accumEvent-correct {n = n} {f} one p L v h m lo hi msk wgt obs i t ln σ cuts c =
    trans (eventFill-reads {p} {n} {L} {f} t ln v h (binOf (mkAxis (suc m) lo hi) (sem obs i))
                           (sem msk i) (sem wgt i) (sem obs i) σ cuts c)
          (cong (readAt (perEvent L f) t (join {p} {n} {L} {f} σ cuts) c +_)
                (sym (ℚP.+-identityʳ _)))
  accumEvent-correct {n = n} {f} (batch B) p L v h m lo hi msk wgt obs i t ln σ cuts c =
    Sum.reduce-foldl
      (λ σ′ l → eventFill t (toℕ l) v h (binOf (mkAxis (suc m) lo hi) (sem obs i l))
                          (sem msk i l) (sem wgt i l) (sem obs i l) σ′)
      (λ σ′ → readAt (perEvent L f) t (join {p} {n} {L} {f} σ′ cuts) c)
      (λ l → fillGain {p} {n} {L} {f} (toℕ l) v h (binOf (mkAxis (suc m) lo hi) (sem obs i l))
                      (sem msk i l) (sem wgt i l) (sem obs i l) c)
      (λ σ′ l → eventFill-reads {p} {n} {L} {f} t (toℕ l) v h
                  (binOf (mkAxis (suc m) lo hi) (sem obs i l))
                  (sem msk i l) (sem wgt i l) (sem obs i l) σ′ cuts c)
      (allFin B) σ

  accumEvent-past
    : ∀ {I n f} (w : Width) (p : Plan) (L v h : ℕ) (ax : Axis)
        (msk : I ⇒ MaskObj w) (wgt obs : I ⇒ NumObj w) i t ln
        (σ : ⟦ EventObj p L ⟧ₒ) (cuts : ⟦ CutObj p n ⟧ₒ)
    → Past {p} {n} (perEvent L f) t (join {p} {n} {L} {f} σ cuts)
    → Past {p} {n} (perEvent L f) t
        (join {p} {n} {L} {f} (sem (accumEvent w p L v h ax msk wgt obs) ((i , (t , ln)) , σ)) cuts)
  accumEvent-past w p L v h (mkAxis zero _ _) msk wgt obs i t ln σ cuts past = past
  accumEvent-past {n = n} {f} one p L v h (mkAxis (suc m) lo hi) msk wgt obs i t ln σ cuts past =
    eventFill-past {p} {n} {L} {f} t ln v h (binOf (mkAxis (suc m) lo hi) (sem obs i))
                   (sem msk i) (sem wgt i) (sem obs i) σ cuts past
  accumEvent-past {n = n} {f} (batch B) p L v h (mkAxis (suc m) lo hi) msk wgt obs i t ln σ cuts =
    over (allFin B) σ
    where
      step : ⟦ EventObj p L ⟧ₒ → Fin B → ⟦ EventObj p L ⟧ₒ
      step σ′ l = eventFill t (toℕ l) v h (binOf (mkAxis (suc m) lo hi) (sem obs i l))
                            (sem msk i l) (sem wgt i l) (sem obs i l) σ′

      over : ∀ ls σ′ → Past {p} {n} (perEvent L f) t (join {p} {n} {L} {f} σ′ cuts)
           → Past {p} {n} (perEvent L f) t (join {p} {n} {L} {f} (foldl step σ′ ls) cuts)
      over []       σ′ past = past
      over (l ∷ ls) σ′ past =
        over ls (step σ′ l)
          (eventFill-past {p} {n} {L} {f} t (toℕ l) v h
             (binOf (mkAxis (suc m) lo hi) (sem obs i l))
             (sem msk i l) (sem wgt i l) (sem obs i l) σ′ cuts past)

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

  module _ {Γ : Schema} (w : Width) (p : Plan) (n : ℕ) (s : Scratch)
           (needed : (s : Summary) → Site s → Point → Bool) {I : Obj}
           (a₀ : ⟦ I ⟧ₒ) (ln : ℕ) (ρ : Fin (lanes w) → Row Γ) where

    -- What the program emits for the lanes that the mask keeps, at the point
    -- `a₀` of the domain, where lane `l` reads the row `ρ l`. `ln` is the lane
    -- of the scratch that code on one lane is told to use.
    addedAt : Program Γ → KernelCtx w I → Part p n s → Fin (lanes w) → ℚ
    addedAt prog ctx c l =
      if maskAt w (sem (KernelCtx.kMask ctx) a₀) l
      then adds s needed (KernelCtx.kUniverse ctx) (laneOf w ln l) c
             (run (KernelCtx.kUniverse ctx) (ρ l)
                  (numAt w (sem (KernelCtx.kWeight ctx) a₀) l) prog)
      else 0ℚ

  -- One `put`, wherever its expression is lowered correctly: a histogram that
  -- squares each fill, one that goes through the scratch, and a cutflow row.
  module Puts {Γ : Schema} (w : Width) (p : Plan) (n : ℕ)
              (needed : (s : Summary) → Site s → Point → Bool) {I : Obj}
              (a₀ : ⟦ I ⟧ₒ) (t ln : ℕ) (ρ : Fin (lanes w) → Row Γ)
              (lower : Point → ∀ {τ} → Expr Γ τ → I ⇒ ValObj w τ)
              (lower-ok : ∀ u {τ} (e : Expr Γ τ) l
                        → lane w τ (sem (lower u e) a₀) l ≡ evalExpr u (ρ l) e) where
    Ls : List (Fin (lanes w))
    Ls = allFin (lanes w)

    at : ⟦ (I ×ₒ Here) ⟧ₒ
    at = a₀ , (t , ln)

    emitsAt : ∀ s → Program Γ → KernelCtx w I → Part p n s → Fin (lanes w) → ℚ
    emitsAt s = addedAt w p n s needed a₀ ln ρ

    plus-none : ∀ x → x ≡ x + Sum.reduce (λ (_ : Fin (lanes w)) → 0ℚ) Ls
    plus-none x =
      sym (trans (cong (x +_) (Sum.reduce-zero (λ _ → refl) Ls)) (ℚP.+-identityʳ x))

    -- A part that emits nothing leaves the outputs alone.
    nothing-added : ∀ x {f : Fin (lanes w) → ℚ} → (∀ l → f l ≡ 0ℚ)
                  → x ≡ x + Sum.reduce f Ls
    nothing-added x q =
      sym (trans (cong (x +_) (Sum.reduce-zero q Ls)) (ℚP.+-identityʳ x))

    -- A lane adds its value if the mask and the cell both match.
    masked : ∀ m q {y z : ℚ} → y ≡ z
           → (if m ∧ q then y else 0ℚ)
             ≡ (if m then (if q then z else 0ℚ) + 0ℚ else 0ℚ)
    masked false q     _    = refl
    masked true  false _    = sym (ℚP.+-identityʳ 0ℚ)
    masked true  true  refl = sym (ℚP.+-identityʳ _)

    if-zero : ∀ b → (if b then 0ℚ else 0ℚ) ≡ 0ℚ
    if-zero true  = refl
    if-zero false = refl

    weighted : ∀ a x → mkMoments a (a * a) (a * x)
                     ≡ mkMoments (a * 1ℚ) ((a * a) * 1ℚ) (a * x)
    weighted a x =
      cong₂ (λ s₁ s₂ → mkMoments s₁ s₂ (a * x))
            (sym (ℚP.*-identityʳ a)) (sym (ℚP.*-identityʳ (a * a)))

    -- A histogram that squares each fill.
    fills-correct
      : ∀ s path ax (e : Expr Γ num) (ctx : KernelCtx w I)
      → needed moments (path , ax) (KernelCtx.kUniverse ctx) ≡ true
      → marks s path ≡ false
      → ∀ (o : ⟦ StateObj p n s ⟧ₒ) c
      → readAt s t (sem (putFills w p n s path ax (lower (KernelCtx.kUniverse ctx) e) ctx)
                        (at , o)) c
        ≡ readAt s t o c + Sum.reduce (emitsAt s (put moments (path , ax) e) ctx c) Ls
    fills-correct s path (mkAxis zero lo hi) e ctx q mk o c =
      trans (same c) (nothing-added (readAt s t o c) (none-from c))
      where
        same : ∀ c → readAt s t
                       (sem (putFills w p n s path (mkAxis zero lo hi)
                                      (lower (KernelCtx.kUniverse ctx) e) ctx) (at , o)) c
                     ≡ readAt s t o c
        same (out (histCell _)) = refl
        same (out (cutCell _))  = refl
        same (total _)          = refl

        none-from : ∀ c l → emitsAt s (put moments (path , mkAxis zero lo hi) e) ctx c l ≡ 0ℚ
        none-from (out (histCell _)) l rewrite q =
          if-zero (maskAt w (sem (KernelCtx.kMask ctx) a₀) l)
        none-from (out (cutCell _))  l = if-zero (maskAt w (sem (KernelCtx.kMask ctx) a₀) l)
        none-from (total (l′ , _))   l rewrite q | if-zero (toℕ l′ ≡ᵇ laneOf w ln l) =
          if-zero (maskAt w (sem (KernelCtx.kMask ctx) a₀) l)
    fills-correct s path (mkAxis (suc m) lo hi) e ctx q mk o (out (cutCell c)) =
      nothing-added (readAt s t o (out (cutCell c)))
                    (λ l → if-zero (maskAt w (sem (KernelCtx.kMask ctx) a₀) l))
    fills-correct s path (mkAxis (suc m) lo hi) e ctx q mk o c@(total (l′ , (v , h) , b)) =
      nothing-added (readAt s t o c) unmarked
      where
        u = KernelCtx.kUniverse ctx

        unmarked : ∀ l → emitsAt s (put moments (path , mkAxis (suc m) lo hi) e) ctx c l ≡ 0ℚ
        unmarked l =
          dropped (maskAt w (sem (KernelCtx.kMask ctx) a₀) l) (toℕ l′ ≡ᵇ laneOf w ln l)
                  (needed moments (path , mkAxis (suc m) lo hi) u
                    ∧ (toℕ v ≡ᵇ findVarIdx u (planVars p))
                    ∧ (toℕ h ≡ᵇ findHistIdx path (planHists p))
                    ∧ (toℕ b ≡ᵇ binOf (mkAxis (suc m) lo hi) (evalExpr u (ρ l) e)))
                  (marks s path)
                  (Reducer.act momentsR (numAt w (sem (KernelCtx.kWeight ctx) a₀) l)
                                        (entry moments (evalExpr u (ρ l) e)))
                  mk
          where
            dropped : ∀ m′ a g b′ x → b′ ≡ false
                    → (if m′ then (if a then (if g then toTotal b′ x else 0ℚ) else 0ℚ) + 0ℚ
                       else 0ℚ) ≡ 0ℚ
            dropped false _     _     _     _ _    = refl
            dropped true  false _     _     _ _    = refl
            dropped true  true  false _     _ _    = refl
            dropped true  true  true  false _ _    = refl
    fills-correct s path (mkAxis (suc m) lo hi) e ctx q mk (o , scr)
      (out (histCell ix@((v , h) , (b , k)))) =
      trans (cong (settled {p} s t scr ix)
                  (accum-correct w p slot idx m lo hi
                     (KernelCtx.kMask ctx) (KernelCtx.kWeight ctx) (lower u e)
                     a₀ (proj₁ o) ix))
        (trans (settled-+ {p} s t scr ix (proj₁ o ix) _)
               (cong (settled {p} s t scr ix (proj₁ o ix) +_) (Sum.reduce-cong lane-correct Ls)))
      where
        u = KernelCtx.kUniverse ctx
        ax = mkAxis (suc m) lo hi
        slot = findVarIdx u (planVars p)
        idx = findHistIdx path (planHists p)

        -- the same contribution, with the value the evaluator computes
        spec : ∀ l x → fillDelta slot idx (binOf ax x)
                         (maskAt w (sem (KernelCtx.kMask ctx) a₀) l)
                         (numAt w (sem (KernelCtx.kWeight ctx) a₀) l) x ix
                       ≡ (if maskAt w (sem (KernelCtx.kMask ctx) a₀) l
                          then (if (toℕ v ≡ᵇ slot) ∧ (toℕ h ≡ᵇ idx) ∧ (toℕ b ≡ᵇ binOf ax x)
                                then momentAt k (Reducer.act momentsR
                                       (numAt w (sem (KernelCtx.kWeight ctx) a₀) l)
                                       (entry moments x))
                                else 0ℚ) + 0ℚ
                          else 0ℚ)
        spec l x = masked (maskAt w (sem (KernelCtx.kMask ctx) a₀) l) _
                     (cong (momentAt k) (weighted _ x))

        lane-correct
          : ∀ l → fillDelta slot idx (binOf ax (numAt w (sem (lower u e) a₀) l))
                    (maskAt w (sem (KernelCtx.kMask ctx) a₀) l)
                    (numAt w (sem (KernelCtx.kWeight ctx) a₀) l)
                    (numAt w (sem (lower u e) a₀) l) ix
                  ≡ emitsAt s (put moments (path , ax) e) ctx (out (histCell ix)) l
        lane-correct l =
          trans (cong (λ x → fillDelta slot idx (binOf ax x)
                               (maskAt w (sem (KernelCtx.kMask ctx) a₀) l)
                               (numAt w (sem (KernelCtx.kWeight ctx) a₀) l) x ix)
                      (lower-ok u e l))
            (trans (spec l (evalExpr u (ρ l) e)) gated)
          where
            -- The two tests of this fill, put back.
            gated : _ ≡ emitsAt s (put moments (path , ax) e) ctx (out (histCell ix)) l
            gated =
              cong₂ (λ d b′ → if maskAt w (sem (KernelCtx.kMask ctx) a₀) l
                              then (if d ∧ (toℕ v ≡ᵇ slot) ∧ (toℕ h ≡ᵇ idx)
                                         ∧ (toℕ b ≡ᵇ binOf ax (evalExpr u (ρ l) e))
                                    then momentAt k (perFill b′ (Reducer.act momentsR
                                           (numAt w (sem (KernelCtx.kWeight ctx) a₀) l)
                                           (entry moments (evalExpr u (ρ l) e))))
                                    else 0ℚ) + 0ℚ
                              else 0ℚ)
                    (sym q) (sym mk)

    -- A histogram that goes through the scratch.
    module _ {L f} where
      private
        S : Scratch
        S = perEvent L f

      events-correct
        : ∀ path ax (e : Expr Γ num) (ctx : KernelCtx w I)
        → needed moments (path , ax) (KernelCtx.kUniverse ctx) ≡ true
        → f path ≡ true
        → ∀ (o : ⟦ StateObj p n S ⟧ₒ) c
        → readAt S t (sem (putEvents w p n S path ax (lower (KernelCtx.kUniverse ctx) e) ctx)
                          (at , o)) c
          ≡ readAt S t o c + Sum.reduce (emitsAt S (put moments (path , ax) e) ctx c) Ls
      events-correct path (mkAxis zero lo hi) e ctx q mk o c =
        trans (same c) (nothing-added (readAt S t o c) (none-from c))
        where
          same : ∀ c → readAt S t
                         (sem (putEvents w p n S path (mkAxis zero lo hi)
                                         (lower (KernelCtx.kUniverse ctx) e) ctx) (at , o)) c
                       ≡ readAt S t o c
          same (out (histCell _)) = refl
          same (out (cutCell _))  = refl
          same (total _)          = refl

          none-from : ∀ c l → emitsAt S (put moments (path , mkAxis zero lo hi) e) ctx c l ≡ 0ℚ
          none-from (out (histCell _)) l rewrite q =
            if-zero (maskAt w (sem (KernelCtx.kMask ctx) a₀) l)
          none-from (out (cutCell _))  l = if-zero (maskAt w (sem (KernelCtx.kMask ctx) a₀) l)
          none-from (total (l′ , _))   l rewrite q | if-zero (toℕ l′ ≡ᵇ laneOf w ln l) =
            if-zero (maskAt w (sem (KernelCtx.kMask ctx) a₀) l)
      events-correct path (mkAxis (suc m) lo hi) e ctx q mk ((h , cuts) , scr) c =
        trans (accumEvent-correct {n = n} {f} w p L slot idx m lo hi
                 (KernelCtx.kMask ctx) (KernelCtx.kWeight ctx) (lower u e)
                 a₀ t ln (h , scr) cuts c)
              (cong (readAt S t ((h , cuts) , scr) c +_)
                    (Sum.reduce-cong (λ l → trans (evaluated l) (lane-correct c l q mk)) Ls))
        where
          u = KernelCtx.kUniverse ctx
          ax = mkAxis (suc m) lo hi
          slot = findVarIdx u (planVars p)
          idx = findHistIdx path (planHists p)

          mask : Fin (lanes w) → Bool
          mask l = maskAt w (sem (KernelCtx.kMask ctx) a₀) l

          weightOf : Fin (lanes w) → ℚ
          weightOf l = numAt w (sem (KernelCtx.kWeight ctx) a₀) l

          evaluated
            : ∀ l → fillGain {p} {n} {L} {f} (laneOf w ln l) slot idx
                      (binOf ax (numAt w (sem (lower u e) a₀) l)) (mask l) (weightOf l)
                      (numAt w (sem (lower u e) a₀) l) c
                    ≡ fillGain {p} {n} {L} {f} (laneOf w ln l) slot idx
                        (binOf ax (evalExpr u (ρ l) e)) (mask l) (weightOf l)
                        (evalExpr u (ρ l) e) c
          evaluated l =
            cong (λ x → fillGain {p} {n} {L} {f} (laneOf w ln l) slot idx (binOf ax x)
                                 (mask l) (weightOf l) x c)
                 (lower-ok u e l)

          lane-correct
            : ∀ c l → needed moments (path , ax) u ≡ true → f path ≡ true
            → fillGain {p} {n} {L} {f} (laneOf w ln l) slot idx
                (binOf ax (evalExpr u (ρ l) e)) (mask l) (weightOf l) (evalExpr u (ρ l) e) c
              ≡ emitsAt S (put moments (path , ax) e) ctx c l
          lane-correct (out (cutCell _)) l _ _ = sym (if-zero (mask l))
          lane-correct (out (histCell ((v , h) , (b , k)))) l q′ mk′ =
            trans
              (masked (mask l) _
                (cong (λ z → momentAt k (mkMoments z 0ℚ (weightOf l * evalExpr u (ρ l) e)))
                      (sym (ℚP.*-identityʳ (weightOf l)))))
              (cong₂ (λ d b′ → if mask l
                               then (if d ∧ isBin slot idx (binOf ax (evalExpr u (ρ l) e))
                                                  ((v , h) , b)
                                     then momentAt k (perFill b′ (Reducer.act momentsR (weightOf l)
                                                         (entry moments (evalExpr u (ρ l) e))))
                                     else 0ℚ) + 0ℚ
                               else 0ℚ)
                     (sym q′) (sym mk′))
          lane-correct (total (l′ , ((v , h) , b))) l q′ mk′ =
            trans
              (total-lane (mask l) (toℕ l′ ≡ᵇ laneOf w ln l)
                 (isBin slot idx (binOf ax (evalExpr u (ρ l) e)) ((v , h) , b)))
              (cong₂ (λ d b′ → if mask l
                               then (if toℕ l′ ≡ᵇ laneOf w ln l
                                     then (if d ∧ isBin slot idx (binOf ax (evalExpr u (ρ l) e))
                                                        ((v , h) , b)
                                           then toTotal b′ (Reducer.act momentsR (weightOf l)
                                                         (entry moments (evalExpr u (ρ l) e)))
                                           else 0ℚ)
                                     else 0ℚ) + 0ℚ
                               else 0ℚ)
                     (sym q′) (sym mk′))
            where
              total-lane : ∀ m′ a b′
                → (if m′ ∧ (a ∧ b′) then weightOf l else 0ℚ)
                  ≡ (if m′ then (if a then (if b′ then weightOf l * 1ℚ else 0ℚ) else 0ℚ) + 0ℚ
                     else 0ℚ)
              total-lane false a     b′    = refl
              total-lane true  false b′    = refl
              total-lane true  true  false = refl
              total-lane true  true  true  =
                sym (trans (ℚP.+-identityʳ _) (ℚP.*-identityʳ (weightOf l)))

    hist-correct
      : ∀ s path ax (e : Expr Γ num) (ctx : KernelCtx w I)
      → needed moments (path , ax) (KernelCtx.kUniverse ctx) ≡ true
      → ∀ (o : ⟦ StateObj p n s ⟧ₒ) c
      → readAt s t (sem (putHist w p n s path ax (lower (KernelCtx.kUniverse ctx) e) ctx)
                        (at , o)) c
        ≡ readAt s t o c + Sum.reduce (emitsAt s (put moments (path , ax) e) ctx c) Ls
    hist-correct none path ax e ctx q o c = fills-correct none path ax e ctx q refl o c
    hist-correct s@(perEvent L f) path ax e ctx q o c = pick (f path) refl
      where
        x = lower (KernelCtx.kUniverse ctx) e

        pick : ∀ b → f path ≡ b
             → readAt s t (sem (if b then putEvents w p n s path ax x ctx
                                else putFills w p n s path ax x ctx) (at , o)) c
               ≡ readAt s t o c + Sum.reduce (emitsAt s (put moments (path , ax) e) ctx c) Ls
        pick true  mk = events-correct {L} {f} path ax e ctx q mk o c
        pick false mk = fills-correct s path ax e ctx q mk o c

    cut-correct
      : ∀ s r (cond : Expr Γ bool) (ctx : KernelCtx w I)
      → needed counts r (KernelCtx.kUniverse ctx) ≡ true
      → ∀ (o : ⟦ StateObj p n s ⟧ₒ) c
      → readAt s t (sem (putCut w p n s r (lower (KernelCtx.kUniverse ctx) cond) ctx) (at , o)) c
        ≡ readAt s t o c + Sum.reduce (emitsAt s (put counts r cond) ctx c) Ls
    cut-correct s r cond ctx q o (out (histCell c)) =
      nothing-added (readAt s t o (out (histCell c)))
                    (λ l → if-zero (maskAt w (sem (KernelCtx.kMask ctx) a₀) l))
    cut-correct s r cond ctx q o c@(total (l′ , _)) =
      nothing-added (readAt s t o c) unseen
      where
        unseen : ∀ l → emitsAt s (put counts r cond) ctx c l ≡ 0ℚ
        unseen l rewrite if-zero (toℕ l′ ≡ᵇ laneOf w ln l) =
          if-zero (maskAt w (sem (KernelCtx.kMask ctx) a₀) l)
    cut-correct s r cond ctx q (o , scr) (out (cutCell ix@((v , j) , f))) =
      trans (Sum.reduce-foldl
               (λ t′ l → addTensor t′ (cutDelta slot r (reached l) (passes l) (weightOf l)))
               (λ t′ → t′ ix)
               (λ l → cutDelta slot r (reached l) (passes l) (weightOf l) ix)
               (λ _ _ → refl) Ls (proj₂ o))
            (cong (proj₂ o ix +_) (Sum.reduce-cong lane-correct Ls))
      where
        u = KernelCtx.kUniverse ctx
        slot = findVarIdx u (planVars p)
        reached passes : Fin (lanes w) → Bool
        reached l = maskAt w (sem (KernelCtx.kMask ctx) a₀) l
        passes l = maskAt w (sem (lower u cond) a₀) l
        weightOf : Fin (lanes w) → ℚ
        weightOf l = numAt w (sem (KernelCtx.kWeight ctx) a₀) l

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

        lane-correct : ∀ l → cutDelta slot r (reached l) (passes l) (weightOf l) ix
                           ≡ emitsAt s (put counts r cond) ctx (out (cutCell ix)) l
        lane-correct l =
          trans (cong (λ z → cutDelta slot r (reached l) z (weightOf l) ix)
                      (lower-ok u cond l))
            (trans (spec (weightOf l) (reached l) (evalExpr u (ρ l) cond)) (same q))
          where
            same : needed counts r u ≡ true → _
                 ≡ emitsAt s (put counts r cond) ctx (out (cutCell ix)) l
            same q′ rewrite q′ = refl

  -- What a scope needs for the lowering in it to be correct: a way to say that
  -- the point `a` of the domain holds the row `ρ l` for each lane `l`, under
  -- which expressions and loops are right, kept by extending the scope.
  record Sound {w p n s} (needed : (s : Summary) → Site s → Point → Bool)
               (S : Scope w p n s) (t ln : ℕ) : Set₁ where
    open Scope S
    field
      Holds     : ∀ {Γ I} → Cols Γ I → ⟦ I ⟧ₒ → (Fin (lanes w) → Row Γ) → Set
      lower-ok  : ∀ {Γ I} {σ : Cols Γ I} {a ρ} → Holds σ a ρ
                → ∀ u {τ} (e : Expr Γ τ) l
                → lane w τ (sem (lower σ u e) a) l ≡ evalExpr u (ρ l) e
      loop-ok   : ∀ {Γ I fs vs} {σ : Cols Γ I} {a ρ} → Holds σ a ρ
                → ∀ (r : Ref Γ (objs fs)) (es : Exprs Γ vs)
                    (body : Program (inner fs (vars vs ++ Γ)))
                    (ctx : KernelCtx w I) (o : ⟦ StateObj p n s ⟧ₒ) c
                → readAt s t (sem (loop σ r es body ctx) ((a , (t , ln)) , o)) c
                  ≡ readAt s t o c
                    + Sum.reduce (addedAt w p n s needed a ln ρ (forObjects r es body) ctx c)
                                 (allFin (lanes w))
      loop-past : ∀ {Γ I fs vs} (σ : Cols Γ I) (a : ⟦ I ⟧ₒ) (r : Ref Γ (objs fs))
                    (es : Exprs Γ vs) (body : Program (inner fs (vars vs ++ Γ)))
                    (ctx : KernelCtx w I) (o : ⟦ StateObj p n s ⟧ₒ)
                → Past {p} {n} s t o
                → Past {p} {n} s t (sem (loop σ r es body ctx) ((a , (t , ln)) , o))
      extend-ok : ∀ {Γ I vs} {σ : Cols Γ I} {a ρ} → Holds σ a ρ
                → ∀ u (es : Exprs Γ vs)
                → Holds (extend vs σ) (a , sem (lowerAll (lower σ) u es) a)
                        (λ l → bindRow (evalExprs u (ρ l) es) (ρ l))

  -- The values computed for a binding are the evaluator's, lane by lane.
  lowerAll-ok
    : ∀ {w Γ I vs} (lower : Point → ∀ {τ} → Expr Γ τ → I ⇒ ValObj w τ)
        (a : ⟦ I ⟧ₒ) (ρ : Fin (lanes w) → Row Γ)
    → (∀ u {τ} (e : Expr Γ τ) l → lane w τ (sem (lower u e) a) l ≡ evalExpr u (ρ l) e)
    → ∀ u (es : Exprs Γ vs) l
    → tupVal vs (extractTup w vs (sem (lowerAll lower u es) a) l) ≡ evalExprs u (ρ l) es
  lowerAll-ok lower a ρ ok u done                 l = refl
  lowerAll-ok {w} lower a ρ ok u (_≔_⨾_ {τ = τ} _ e es) l =
    cong₂ _∷_ (trans (val-extract w τ _ l) (ok u e l)) (lowerAll-ok lower a ρ ok u es l)

  -- The lowering of a program is correct in a sound scope.
  module _ {w p n s needed} {S : Scope w p n s} {t ln} (H : Sound needed S t ln) where
    open Scope S
    open Sound H

    lowerIn-correct
      : ∀ {Γ I} (σ : Cols Γ I) {a ρ} → Holds σ a ρ
      → ∀ (prog : Program Γ) ctx (o : ⟦ StateObj p n s ⟧ₒ) c
      → readAt s t (sem (lowerIn needed S σ prog ctx) ((a , (t , ln)) , o)) c
        ≡ readAt s t o c
          + Sum.reduce (addedAt w p n s needed a ln ρ prog ctx c) (allFin (lanes w))

    lowerIn-correct σ {a₀} {ρ} h skip ctx o c =
      P.nothing-added (readAt s t o c)
        (λ l → P.if-zero (maskAt w (sem (KernelCtx.kMask ctx) a₀) l))
      where module P = Puts w p n needed a₀ t ln ρ (lower σ) (lower-ok h)

    lowerIn-correct σ {a₀} {ρ} h (a & b) ctx o c =
      trans (lowerIn-correct σ h b ctx (sem (lowerIn needed S σ a ctx) ((a₀ , (t , ln)) , o)) c)
        (trans (cong (_+ Sum.reduce (emitsAt b ctx c) Ls) (lowerIn-correct σ h a ctx o c))
          (trans (ℚP.+-assoc (readAt s t o c) _ _)
                 (cong (readAt s t o c +_)
                   (trans (sym (Sum.reduce-∙ (emitsAt a ctx c) (emitsAt b ctx c) Ls))
                          (Sum.reduce-cong both Ls)))))
      where
        u = KernelCtx.kUniverse ctx
        Ls = allFin (lanes w)
        emitsAt = addedAt w p n s needed a₀ ln ρ
        both : ∀ l → emitsAt a ctx c l + emitsAt b ctx c l ≡ emitsAt (a & b) ctx c l
        both l with maskAt w (sem (KernelCtx.kMask ctx) a₀) l
        ... | false = refl
        ... | true  = sym (Sum.reduce-++ (contrib s needed u (laneOf w ln l) c) (run u _ _ a) _)

    lowerIn-correct σ {a₀} {ρ} h (onlyIf cond a) ctx o c =
      trans (lowerIn-correct σ h a ctx′ o c)
            (cong (readAt s t o c +_) (Sum.reduce-cong narrowed (allFin (lanes w))))
      where
        u = KernelCtx.kUniverse ctx
        emitsAt = addedAt w p n s needed a₀ ln ρ
        ctx′ = record ctx
          { kMask = gen (andI w) ∘ ⟨ KernelCtx.kMask ctx , lower σ u cond ⟩ }

        narrowed : ∀ l → emitsAt a ctx′ c l ≡ emitsAt (onlyIf cond a) ctx c l
        narrowed l
          rewrite maskAt-masks w (λ l′ → maskAt w (sem (KernelCtx.kMask ctx) a₀) l′
                                      ∧ maskAt w (sem (lower σ u cond) a₀) l′) l
                | lower-ok h u cond l
          with maskAt w (sem (KernelCtx.kMask ctx) a₀) l | evalExpr u (ρ l) cond
        ... | false | _     = refl
        ... | true  | false = refl
        ... | true  | true  = refl

    lowerIn-correct σ {a₀} {ρ} h (scale v a) ctx o c =
      trans (lowerIn-correct σ h a ctx′ o c)
            (cong (readAt s t o c +_) (Sum.reduce-cong scaled (allFin (lanes w))))
      where
        u = KernelCtx.kUniverse ctx
        emitsAt = addedAt w p n s needed a₀ ln ρ
        ctx′ = record ctx
          { kWeight = gen (mulF w) ∘ ⟨ KernelCtx.kWeight ctx , lower σ u v ⟩ }

        scaled : ∀ l → emitsAt a ctx′ c l ≡ emitsAt (scale v a) ctx c l
        scaled l
          rewrite numAt-nums w (λ l′ → numAt w (sem (KernelCtx.kWeight ctx) a₀) l′
                                     * numAt w (sem (lower σ u v) a₀) l′) l
                | lower-ok h u v l = refl

    lowerIn-correct σ {a₀} {ρ} h (put moments (path , ax) e) ctx o c =
      gate (needed moments (path , ax) u) refl
      where
        module P = Puts w p n needed a₀ t ln ρ (lower σ) (lower-ok h)
        u = KernelCtx.kUniverse ctx
        emitsAt = addedAt w p n s needed a₀ ln ρ

        gate : ∀ b → needed moments (path , ax) u ≡ b
             → readAt s t (sem (if b then putHist w p n s path ax (lower σ u e) ctx else π₂)
                               ((a₀ , (t , ln)) , o)) c
               ≡ readAt s t o c
                 + Sum.reduce (emitsAt (put moments (path , ax) e) ctx c) (allFin (lanes w))
        gate true  q = P.hist-correct s path ax e ctx q o c
        gate false q = P.nothing-added (readAt s t o c) (skipped c)
          where
            skipped : ∀ c l → emitsAt (put moments (path , ax) e) ctx c l ≡ 0ℚ
            skipped (out (histCell _)) l rewrite q =
              P.if-zero (maskAt w (sem (KernelCtx.kMask ctx) a₀) l)
            skipped (out (cutCell _))  l = P.if-zero (maskAt w (sem (KernelCtx.kMask ctx) a₀) l)
            skipped (total (l′ , _))   l rewrite q | P.if-zero (toℕ l′ ≡ᵇ laneOf w ln l) =
              P.if-zero (maskAt w (sem (KernelCtx.kMask ctx) a₀) l)

    lowerIn-correct σ {a₀} {ρ} h (put counts r cond) ctx o c = gate (needed counts r u) refl
      where
        module P = Puts w p n needed a₀ t ln ρ (lower σ) (lower-ok h)
        u = KernelCtx.kUniverse ctx
        emitsAt = addedAt w p n s needed a₀ ln ρ

        gate : ∀ b → needed counts r u ≡ b
             → readAt s t (sem (if b then putCut w p n s r (lower σ u cond) ctx else π₂)
                               ((a₀ , (t , ln)) , o)) c
               ≡ readAt s t o c
                 + Sum.reduce (emitsAt (put counts r cond) ctx c) (allFin (lanes w))
        gate true  q = P.cut-correct s r cond ctx q o c
        gate false q = P.nothing-added (readAt s t o c) (skipped c)
          where
            skipped : ∀ c l → emitsAt (put counts r cond) ctx c l ≡ 0ℚ
            skipped (out (cutCell _))  l rewrite q =
              P.if-zero (maskAt w (sem (KernelCtx.kMask ctx) a₀) l)
            skipped (out (histCell _)) l = P.if-zero (maskAt w (sem (KernelCtx.kMask ctx) a₀) l)
            skipped (total (l′ , _))   l rewrite P.if-zero (toℕ l′ ≡ᵇ laneOf w ln l) =
              P.if-zero (maskAt w (sem (KernelCtx.kMask ctx) a₀) l)

    lowerIn-correct σ h (forObjects r es body) ctx o c = loop-ok h r es body ctx o c

    lowerIn-correct σ h (define es a) ctx o c =
      lowerIn-correct (extend _ σ) (extend-ok h (KernelCtx.kUniverse ctx) es) a (weaken ctx) o c

    -- An update leaves no stamp later than its own.
    private
      events-past
        : ∀ {I L f} {a₀ : ⟦ I ⟧ₒ} path ax (x : I ⇒ NumObj w) (ctx : KernelCtx w I)
            (o : ⟦ StateObj p n (perEvent L f) ⟧ₒ)
        → Past {p} {n} (perEvent L f) t o
        → Past {p} {n} (perEvent L f) t
            (sem (putEvents w p n (perEvent L f) path ax x ctx) ((a₀ , (t , ln)) , o))
      events-past {L = L} {f} {a₀} path ax x ctx ((h , cuts) , scr) =
        accumEvent-past {n = n} {f} w p L (findVarIdx (KernelCtx.kUniverse ctx) (planVars p))
          (findHistIdx path (planHists p)) ax (KernelCtx.kMask ctx) (KernelCtx.kWeight ctx) x
          a₀ t ln (h , scr) cuts

      hist-past
        : ∀ {I} {a₀ : ⟦ I ⟧ₒ} s path ax (x : I ⇒ NumObj w) (ctx : KernelCtx w I)
            (o : ⟦ StateObj p n s ⟧ₒ)
        → Past {p} {n} s t o
        → Past {p} {n} s t (sem (putHist w p n s path ax x ctx) ((a₀ , (t , ln)) , o))
      hist-past none path ax x ctx o past = tt
      hist-past {a₀ = a₀} s@(perEvent L f) path ax x ctx o past = pick (f path)
        where
          pick : ∀ b → Past {p} {n} s t (sem (if b then putEvents w p n s path ax x ctx
                                              else putFills w p n s path ax x ctx)
                                             ((a₀ , (t , ln)) , o))
          pick true  = events-past {L = L} {f} path ax x ctx o past
          pick false = past

      -- The cutflow is not in the scratch.
      cut-past
        : ∀ {I} {a₀ : ⟦ I ⟧ₒ} s r (x : I ⇒ MaskObj w) (ctx : KernelCtx w I)
            (o : ⟦ StateObj p n s ⟧ₒ)
        → Past {p} {n} s t o
        → Past {p} {n} s t (sem (putCut w p n s r x ctx) ((a₀ , (t , ln)) , o))
      cut-past none           r x ctx o past = tt
      cut-past (perEvent _ _) r x ctx o past = past

    lowerIn-past
      : ∀ {Γ I} (σ : Cols Γ I) (a₀ : ⟦ I ⟧ₒ) (prog : Program Γ) ctx (o : ⟦ StateObj p n s ⟧ₒ)
      → Past {p} {n} s t o
      → Past {p} {n} s t (sem (lowerIn needed S σ prog ctx) ((a₀ , (t , ln)) , o))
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
  gained-reads (perEvent L f) t d o (out (cutCell ix)) = refl
  gained-reads (perEvent L f) t d (o , (y , st)) (total ix) rewrite ≡ᵇ-refl′ t = refl
  gained-reads {p} (perEvent L f) t d ((h , c) , (y , st)) (out (histCell (vh , (b , k)))) =
    trans (cong (λ q → ((h (vh , (b , k)) + d (out (histCell (vh , (b , k)))))
                          + (atSquare k (squares y′ (vh , b))
                               - atSquare k (squares (running t y st) (vh , b))))
                         - atSquare k q)
                (Sum.reduce-cong (λ l → cong (λ z → z * z) (current (y′ (l , (vh , b))))) (allFin L)))
          (sub-swap (h (vh , (b , k))) (d (out (histCell (vh , (b , k)))))
                    (atSquare k (squares y′ (vh , b)))
                    (atSquare k (squares (running t y st) (vh , b))))
    where
      y′ : ScratchIx L (nVarSlots p) (nHistSlots p) (nBinSlots p) → ℚ
      y′ ix = running t y st ix + d (total ix)

      current : ∀ z → (if t ≡ᵇ t then z else 0ℚ) ≡ z
      current z rewrite ≡ᵇ-refl′ t = refl

  gained-past : ∀ {p n} s t (d : Part p n s → ℚ) (o : ⟦ StateObj p n s ⟧ₒ)
              → Past {p} {n} s t (gain s t d o)
  gained-past none           t d o  = tt
  gained-past (perEvent L f) t d o ix = ℕP.≤-refl

  -- A column of the body reads the body's row.
  eachLoad-correct
    : ∀ fs Γ vs c i j (mx : ⟦ MaskObj one ×ₒ NumObj one ⟧ₒ) (b : ⟦ TupObj vs ⟧ₒ)
        {τ} (r : Ref (inner fs (vars vs ++ Γ)) (val τ))
    → asVal τ (sem (eachLoad fs Γ vs c r) (((i , j) , mx) , b))
      ≡ lookupRow (eachRow env c fs Γ (tupVal vs b) i j) r
  eachLoad-correct fs Γ vs c i j mx b r =
    innerLoad-correct fs Γ vs c (π₁ ∘ π₁ ∘ π₁) (π₂ ∘ π₁ ∘ π₁) π₂ (((i , j) , mx) , b) r

  private
    -- One lane's tuple is the tuple.
    tupVal-one : ∀ vs (b : ⟦ TupObj vs ⟧ₒ) → tupVal vs (extractTup one vs b zero) ≡ tupVal vs b
    tupVal-one []               b        = refl
    tupVal-one ((_ , num)  ∷ vs) (x , xs) = cong (x ∷_) (tupVal-one vs xs)
    tupVal-one ((_ , bool) ∷ vs) (x , xs) = cong (x ∷_) (tupVal-one vs xs)

    boundLoad-correct
      : ∀ {A Γ τ} us (bs : ORow us) (get : ∀ {σ} → Ref (vars us) (val σ) → A ⇒ ValObj one σ)
          (load : ∀ {σ} → Ref Γ (val σ) → A ⇒ ValObj one σ) (a : ⟦ A ⟧ₒ) (ρ : Row Γ)
      → (∀ (q : Ref (vars us) (val τ)) → asVal τ (sem (get q) a) ≡ lookupRow (asRow bs) q)
      → (∀ (x : Ref Γ (val τ)) → asVal τ (sem (load x) a) ≡ lookupRow ρ x)
      → ∀ (r : Ref (vars us ++ Γ) (val τ))
      → asVal τ (sem (boundLoad us get load r) a) ≡ lookupRow (bindRow bs ρ) r
    boundLoad-correct []       []       get load a ρ gq lq r         = lq r
    boundLoad-correct (_ ∷ us) (v ∷ bs) get load a ρ gq lq here      = gq here
    boundLoad-correct (_ ∷ us) (v ∷ bs) get load a ρ gq lq (there r) =
      boundLoad-correct us bs (λ q → get (there q)) load a ρ (λ q → gq (there q)) lq r

  -- The scope of a body is sound: it has no loops, and reads one row.
  bodySound : ∀ p n s needed t ln → Sound needed (bodyScope p n s) t ln
  bodySound p n s needed t ln = record
    { Holds     = Holds
    ; lower-ok  = lower-ok
    ; loop-ok   = λ {_} {_} {_} {_} {σ} _ r _ _ _ _ _ → ⊥-elim (BodySc.flat σ r)
    ; loop-past = λ σ _ r _ _ _ _ _ → ⊥-elim (BodySc.flat σ r)
    ; extend-ok = extend-ok
    }
    where
      Holds : ∀ {Γ I} → BodySc Γ I → ⟦ I ⟧ₒ → (Fin 1 → Row Γ) → Set
      Holds {Γ} σ a ρ = ∀ l {τ} (r : Ref Γ (val τ))
                      → asVal τ (sem (BodySc.load σ r) a) ≡ lookupRow (ρ l) r

      lower-ok
        : ∀ {Γ I} {σ : BodySc Γ I} {a ρ} → Holds σ a ρ → ∀ u {τ} (e : Expr Γ τ) l
        → lane one τ (sem (Lower.lowerOne (BodySc.load σ) (BodySc.flat σ) (resolve u e)) a) l
          ≡ evalExpr u (ρ l) e
      lower-ok {σ = σ} {a} {ρ} h u {τ} e l =
        trans (lane-val τ _ l)
          (trans (lowerOne-correct (BodySc.load σ) (BodySc.flat σ) a (ρ l) (h l) (resolve u e))
                 (resolve-correct u (ρ l) e))

      extend-ok
        : ∀ {Γ I vs} {σ : BodySc Γ I} {a ρ} → Holds σ a ρ → ∀ u (es : Exprs Γ vs)
        → Holds (extendBody vs σ)
                (a , sem (lowerAll (λ u′ e → Lower.lowerOne (BodySc.load σ) (BodySc.flat σ)
                                                            (resolve u′ e)) u es) a)
                (λ l → bindRow (evalExprs u (ρ l) es) (ρ l))
      extend-ok {vs = vs} {σ} {a} {ρ} h u es l r =
        boundLoad-correct vs (evalExprs u (ρ l) es) (λ q → proj q ∘ π₂)
          (λ x → BodySc.load σ x ∘ π₁) (a , b) (ρ l)
          (λ q → trans (proj-correct q b) (cong (λ z → lookupRow (asRow z) q) values))
          (λ x → h l x) r
        where
          low : Point → ∀ {τ} → Expr _ τ → _ ⇒ ValObj one τ
          low u′ e = Lower.lowerOne (BodySc.load σ) (BodySc.flat σ) (resolve u′ e)

          b = sem (lowerAll low u es) a

          values : tupVal vs b ≡ evalExprs u (ρ l) es
          values =
            trans (sym (tupVal-one vs b))
              (trans (cong (λ z → tupVal vs (extractTup one vs b z)) refl)
                     (trans (lowerAll-ok low a ρ (λ u′ e l′ → lower-ok {σ = σ} {a} {ρ} h u′ e l′)
                                         u es zero)
                            (cong (λ z → evalExprs u (ρ z) es) (only l))))
            where
              only : (z : Fin 1) → zero ≡ z
              only zero = refl

  -- The body of an `each`, for object `j` of event `i`.
  lowerBody-correct
    : ∀ p n s needed u c fs Γ vs (body : Program (inner fs (vars vs ++ Γ))) i j m x
        (b : ⟦ TupObj vs ⟧ₒ) t ln (o : ⟦ StateObj p n s ⟧ₒ) part
    → readAt s t (sem (lowerBody p n s needed u c fs Γ vs body)
                      (((((i , j) , (m , x)) , b) , (t , ln)) , o)) part
      ≡ readAt s t o part
        + (if m then adds s needed u ln part
                      (run u (eachRow env c fs Γ (tupVal vs b) i j) x body)
           else 0ℚ)
  lowerBody-correct p n s needed u c fs Γ vs body i j m x b t ln o part =
    trans (lowerIn-correct (bodySound p n s needed t ln) (rootBody fs Γ vs c)
             {a₀} {λ _ → ρ₀} (λ _ r → eachLoad-correct fs Γ vs c i j (m , x) b r)
             body (mkKCtx u (π₁ ∘ π₂ ∘ π₁) (π₂ ∘ π₂ ∘ π₁)) o part)
          (cong (readAt s t o part +_) (ℚP.+-identityʳ _))
    where
      a₀ = (((i , j) , (m , x)) , b)
      ρ₀ = eachRow env c fs Γ (tupVal vs b) i j

  lowerBody-past
    : ∀ p n s needed u c fs Γ vs (body : Program (inner fs (vars vs ++ Γ))) a t ln
        (o : ⟦ StateObj p n s ⟧ₒ)
    → Past {p} {n} s t o
    → Past {p} {n} s t (sem (lowerBody p n s needed u c fs Γ vs body) ((a , (t , ln)) , o))
  lowerBody-past p n s needed u c fs Γ vs body a t ln o =
    lowerIn-past (bodySound p n s needed t ln) (rootBody fs Γ vs c) a body
      (mkKCtx u (π₁ ∘ π₂ ∘ π₁) (π₂ ∘ π₂ ∘ π₁)) o

  -- The printed loops run the body over the objects of one lane after another.
  -- That computes what the model takes `eachObj` to mean, as far as anything
  -- later can tell: the two states read the same at this stamp, and neither has
  -- a later one. (They differ in the totals with old stamps.)
  module _ (w : Width) (p : Plan) (n : ℕ) (s : Scratch) (needed : (s : Summary) → Site s → Point → Bool)
           (u : Point) (c : String) (fs : Fields) (Γ : Schema) (vs : Fields)
           (body : Program (inner fs (vars vs ++ Γ))) (i t ln : ℕ)
           (m : ⟦ MaskObj w ⟧ₒ) (x : ⟦ NumObj w ⟧ₒ) (b : ⟦ TupObjAt w vs ⟧ₒ) where

    eachLoops : ⟦ StateObj p n s ⟧ₒ → ⟦ StateObj p n s ⟧ₒ
    eachLoops o =
      foldl (λ o′ l →
               foldl (λ o″ j → sem (lowerBody p n s needed u c fs Γ vs body)
                                 ((((((eventAt w i l , j) , (maskAt w m l , numAt w x l))
                                    , extractTup w vs b l)) , (t , laneOf w ln l)) , o″))
                     o′ (objectsOf env c (eventAt w i l)))
            o (allFin (lanes w))

    each-loops-correct
      : ∀ (o : ⟦ StateObj p n s ⟧ₒ) part
      → readAt s t (eachLoops o) part
        ≡ readAt s t (sem (gen (eachObj w p n s needed u c fs Γ vs body))
                          (o , ((i , (t , ln)) , (m , (x , b))))) part
    each-loops-correct o part =
      trans (Sum.reduce-foldl _ (λ o′ → readAt s t o′ part) _ one-lane (allFin (lanes w)) o)
            (sym (gained-reads s t (eachAdds env w p n s needed u c fs Γ vs body i ln m x b) o part))
      where
        bs : Fin (lanes w) → ⟦ TupObj vs ⟧ₒ
        bs = extractTup w vs b

        emits : Fin (lanes w) → ℕ → ℚ
        emits l j = adds s needed u (laneOf w ln l) part
                      (run u (eachRow env c fs Γ (tupVal vs (bs l)) (eventAt w i l) j)
                           (numAt w x l) body)

        gate : ∀ g l js
             → Sum.reduce (λ j → if g then emits l j else 0ℚ) js
               ≡ (if g then Sum.reduce (emits l) js else 0ℚ)
        gate true  l js = refl
        gate false l js = Sum.reduce-zero (λ _ → refl) js

        one-lane
          : ∀ o′ l
          → readAt s t
              (foldl (λ o″ j → sem (lowerBody p n s needed u c fs Γ vs body)
                                 ((((((eventAt w i l , j) , (maskAt w m l , numAt w x l))
                                    , bs l)) , (t , laneOf w ln l)) , o″))
                     o′ (objectsOf env c (eventAt w i l)))
              part
            ≡ readAt s t o′ part
              + (if maskAt w m l then Sum.reduce (emits l) (objectsOf env c (eventAt w i l))
                 else 0ℚ)
        one-lane o′ l =
          trans (Sum.reduce-foldl _ (λ o″ → readAt s t o″ part)
                   (λ j → if maskAt w m l then emits l j else 0ℚ)
                   (λ o″ j → lowerBody-correct p n s needed u c fs Γ vs body (eventAt w i l) j
                               (maskAt w m l) (numAt w x l) (bs l) t (laneOf w ln l) o″ part)
                   (objectsOf env c (eventAt w i l)) o′)
                (cong (readAt s t o′ part +_)
                      (gate (maskAt w m l) l (objectsOf env c (eventAt w i l))))

    each-loops-past
      : ∀ (o : ⟦ StateObj p n s ⟧ₒ) → Past {p} {n} s t o → Past {p} {n} s t (eachLoops o)
    each-loops-past = over (allFin (lanes w))
      where
        within : ∀ l js o → Past {p} {n} s t o
               → Past {p} {n} s t
                   (foldl (λ o″ j → sem (lowerBody p n s needed u c fs Γ vs body)
                                      ((((((eventAt w i l , j) , (maskAt w m l , numAt w x l))
                                         , extractTup w vs b l)) , (t , laneOf w ln l)) , o″)) o js)
        within l []       o past = past
        within l (j ∷ js) o past =
          within l js _ (lowerBody-past p n s needed u c fs Γ vs body _ t (laneOf w ln l) o past)

        over : ∀ ls o → Past {p} {n} s t o
             → Past {p} {n} s t
                 (foldl (λ o′ l →
                    foldl (λ o″ j → sem (lowerBody p n s needed u c fs Γ vs body)
                                      ((((((eventAt w i l , j) , (maskAt w m l , numAt w x l))
                                         , extractTup w vs b l)) , (t , laneOf w ln l)) , o″))
                          o′ (objectsOf env c (eventAt w i l))) o ls)
        over []       o past = past
        over (l ∷ ls) o past =
          over ls _ (within l (objectsOf env c (eventAt w i l)) o past)

------------------------------------------------------------------------
-- The kernel body
------------------------------------------------------------------------

  private
    ren-wk : ∀ {Γ Δ d c} (ρ : Ren Γ Δ) (x : Ref Δ c) → ren (wk {d = d} ρ) x ≡ there (ren ρ x)
    ren-wk (_ ∷ ρ) here      = refl
    ren-wk (_ ∷ ρ) (there x) = ren-wk ρ x

    lookup-wk : ∀ {Γ Δ c m d} (v : ⟦ d ⟧ᶜ) (r : Row Γ) (ρ : Ren Γ Δ) (x : Ref Δ c)
              → lookupRow {column m d ∷ Γ} (v ∷ r) (ren (wk ρ) x) ≡ lookupRow r (ren ρ x)
    lookup-wk v r ρ x = cong (lookupRow (v ∷ r)) (ren-wk ρ x)

  -- Binding more values, on both sides, keeps a renamed row reading.
  join-reads
    : ∀ {w Γ Δ I} vs {ws} (ρ : Ren (vars ws ++ Γ) Δ)
        (x : I ⇒ TupObjAt w vs) (y : I ⇒ TupObjAt w ws) (a : ⟦ I ⟧ₒ) l
        (r : Row Γ) (r′ : Row Δ)
    → Reads ρ (bindRow (tupVal ws (extractTup w ws (sem y a) l)) r) r′
    → Reads (joinʳ vs ρ)
        (bindRow (tupVal (vs ++ ws) (extractTup w (vs ++ ws) (sem (appendT w vs x y) a) l)) r)
        (bindRow (tupVal vs (extractTup w vs (sem x a) l)) r′)
  join-reads []       ρ x y a l r r′ h z         = h z
  join-reads (_ ∷ vs) ρ x y a l r r′ h here      = refl
  join-reads (_ ∷ vs) ρ x y a l r r′ h (there z) =
    trans (lookup-wk _ _ (joinʳ vs ρ) z)
          (join-reads vs ρ (π₂ ∘ x) y a l r r′ (λ {c} → h {c}) z)

  module _ {Γ} {event : ℕ → Event Γ} (st : Stores env event)
           (w : Width) (p : Plan) (n : ℕ) (s : Scratch)
           (needed : (s : Summary) → Site s → Point → Bool) where

    private
      rowAt′ : ℕ → Fin (lanes w) → Row Γ
      rowAt′ i l = row (event (eventAt w i l))

    -- What the program emits for the lanes of iteration `i` that the mask keeps.
    added : Program Γ → KernelCtx w IDX → ℕ → ℕ → Part p n s → Fin (lanes w) → ℚ
    added prog ctx i ln = addedAt w p n s needed i ln (rowAt′ i) prog ctx

    -- The scope of the kernel is sound: the columns hold the events, and a
    -- renamed row reads the row of each lane.
    private
      rootSound : ∀ t ln → Sound needed (rootScope Γ w p n s needed) t ln
      rootSound t ln = record
        { Holds     = Holds
        ; lower-ok  = lower-ok
        ; loop-ok   = λ {Δ} {I} {fs} {vs} {σ} {a} {ρ′} h → loop-ok {σ = σ} {a} {ρ′} h
        ; loop-past = loop-past
        ; extend-ok = extend-ok
        }
        where
          open RootSc using (ws) renaming (index to ixᵣ; bound to bndᵣ)

          Holds : ∀ {Δ I} → RootSc w Γ Δ I → ⟦ I ⟧ₒ → (Fin (lanes w) → Row Δ) → Set
          Holds σ a ρ′ =
            ∀ l → Reads (RootSc.ρ σ)
                        (rootRow st w nominal (ws σ) (sem (bndᵣ σ) a) (sem (ixᵣ σ) a) l)
                        (ρ′ l)

          lower-ok
            : ∀ {Δ I} {σ : RootSc w Γ Δ I} {a ρ′} → Holds σ a ρ′
            → ∀ u {τ} (e : Expr Δ τ) l
            → lane w τ (sem (lowerIn-root w σ u e) a) l ≡ evalExpr u (ρ′ l) e
          lower-ok {σ = σ} {a} h u e l =
            trans (lowerScalar-correct st w u (ws σ) (ixᵣ σ) (bndᵣ σ) (rename (RootSc.ρ σ) e)
                     a l)
                  (rename-eval u (RootSc.ρ σ) _ _ (h l) e)

          extend-ok
            : ∀ {Δ I vs} {σ : RootSc w Γ Δ I} {a ρ′} → Holds σ a ρ′ → ∀ u (es : Exprs Δ vs)
            → Holds (extendRoot vs σ) (a , sem (lowerAll (lowerIn-root w σ) u es) a)
                    (λ l → bindRow (evalExprs u (ρ′ l) es) (ρ′ l))
          extend-ok {vs = vs} {σ} {a} {ρ′} h u es l x =
            trans (join-reads vs (RootSc.ρ σ) π₂ (bndᵣ σ ∘ π₁) (a , b) l _ (ρ′ l) (h l) x)
                  (cong (λ v → lookupRow (bindRow v (ρ′ l)) x)
                        (lowerAll-ok (lowerIn-root w σ) a ρ′
                                     (λ u′ e l′ → lower-ok {σ = σ} {a} {ρ′} h u′ e l′) u es l))
            where b = sem (lowerAll (lowerIn-root w σ) u es) a

          loop-past
            : ∀ {Δ I fs vs} (σ : RootSc w Γ Δ I) (a : ⟦ I ⟧ₒ) (r : Ref Δ (objs fs))
                (es : Exprs Δ vs) (body : Program (inner fs (vars vs ++ Δ)))
                (ctx : KernelCtx w I) (o : ⟦ StateObj p n s ⟧ₒ)
            → Past {p} {n} s t o
            → Past {p} {n} s t (sem (loopRoot w p n s needed σ r es body ctx)
                                     ((a , (t , ln)) , o))
          loop-past {fs = fs} {vs} σ a r es body ctx o _ =
            gained-past s t
              (eachAdds env w p n s needed u (refName (ren (RootSc.ρ σ) r)) fs Γ (vs ++ ws σ)
                 (renameᵖ (innerʳ fs (joinʳ vs (RootSc.ρ σ))) body) (sem (ixᵣ σ) a) ln
                 (sem (KernelCtx.kMask ctx) a) (sem (KernelCtx.kWeight ctx) a)
                 (sem (appendT w vs (lowerAll (lowerIn-root w σ) u es) (bndᵣ σ)) a)) o
            where u = KernelCtx.kUniverse ctx

          -- An `eachObj` adds what `each` emits for the events of this iteration.
          loop-ok
            : ∀ {Δ I fs vs} {σ : RootSc w Γ Δ I} {a ρ′} → Holds σ a ρ′
            → ∀ (r : Ref Δ (objs fs)) (es : Exprs Δ vs)
                (body : Program (inner fs (vars vs ++ Δ)))
                (ctx : KernelCtx w I) (o : ⟦ StateObj p n s ⟧ₒ) c
            → readAt s t (sem (loopRoot w p n s needed σ r es body ctx) ((a , (t , ln)) , o)) c
              ≡ readAt s t o c
                + Sum.reduce (addedAt w p n s needed a ln ρ′ (forObjects r es body) ctx c)
                             (allFin (lanes w))
          loop-ok {Δ} {fs = fs} {vs} {σ} {a} {ρ′} h r es body ctx o c =
            trans (gained-reads s t
                     (eachAdds env w p n s needed u coll fs Γ (vs ++ ws σ) body′ i ln m x b) o c)
                  (cong (readAt s t o c +_) (Sum.reduce-cong per-lane (allFin (lanes w))))
            where
              u = KernelCtx.kUniverse ctx
              i = sem (ixᵣ σ) a
              m = sem (KernelCtx.kMask ctx) a
              x = sem (KernelCtx.kWeight ctx) a
              b = sem (appendT w vs (lowerAll (lowerIn-root w σ) u es) (bndᵣ σ)) a
              coll = refName (ren (RootSc.ρ σ) r)
              body′ = renameᵖ (innerʳ fs (joinʳ vs (RootSc.ρ σ))) body

              objectOf : ℕ → ORow fs
              objectOf = objectAt fs (Env.objNum env coll) (Env.objBool env coll)

              vals′ : Fin (lanes w) → ORow (vs ++ ws σ)
              vals′ l = tupVal (vs ++ ws σ) (extractTup w (vs ++ ws σ) b l)

              emits : Fin (lanes w) → ℕ → ℚ
              emits l j =
                adds s needed u (laneOf w ln l) c
                  (run u (eachRow env coll fs Γ (vals′ l) (eventAt w i l) j) (numAt w x l) body′)

              objects
                : ∀ l
                → adds s needed u (laneOf w ln l) c (run u (ρ′ l) (numAt w x l) (forObjects r es body))
                  ≡ Sum.reduce (emits l) (objectsOf env coll (eventAt w i l))
              objects l =
                trans (Sum.reduce-concatMap (contrib s needed u (laneOf w ln l) c) perItem
                         (lookupRow (ρ′ l) r))
                  (trans (cong (Sum.reduce per-object) collection)
                    (trans (Sum.reduce-map per-object objectOf (objectsOf env coll k))
                           (Sum.reduce-cong same (objectsOf env coll k))))
                where
                  k = eventAt w i l

                  collection : lookupRow (ρ′ l) r ≡ map objectOf (objectsOf env coll k)
                  collection =
                    trans (sym (h l r))
                          (coll-lookup st (ws σ) (ren (RootSc.ρ σ) r)
                             (tupVal (ws σ) (extractTup w (ws σ) (sem (bndᵣ σ) a) l)) k)

                  inside : Row (vars vs ++ Δ)
                  inside = bindRow (evalExprs u (ρ′ l) es) (ρ′ l)

                  perItem : ORow fs → List Emission
                  perItem ob = run u (innerRow ob inside) (numAt w x l) body

                  per-object : ORow fs → ℚ
                  per-object ob = adds s needed u (laneOf w ln l) c (perItem ob)

                  columns : Agrees (λ y → Env.numCol env y k) (λ y → Env.boolCol env y k)
                                   (row (event k))
                  columns = record
                    { agreeNum  = λ y → storesNum st y k
                    ; agreeBool = λ y → storesBool st y k
                    }

                  bound-reads : Reads (joinʳ vs (RootSc.ρ σ)) (bindRow (vals′ l) (row (event k)))
                                      inside
                  bound-reads z =
                    trans (join-reads vs (RootSc.ρ σ) (lowerAll (lowerIn-root w σ) u es)
                             (bndᵣ σ) a l (row (event k)) (ρ′ l) (h l) z)
                          (cong (λ v → lookupRow (bindRow v (ρ′ l)) z)
                                (lowerAll-ok (lowerIn-root w σ) a ρ′
                                   (λ u′ e l′ → lower-ok {σ = σ} {a} {ρ′} h u′ e l′) u es l))

                  reads : ∀ j → Reads (innerʳ fs (joinʳ vs (RootSc.ρ σ)))
                                      (eachRow env coll fs Γ (vals′ l) k j)
                                      (innerRow (objectOf j) inside)
                  reads j z =
                    trans (cong (λ ρ″ → lookupRow ρ″ (ren (innerʳ fs (joinʳ vs (RootSc.ρ σ))) z))
                                (sym (innerRow-bound fs (objectOf j) (vals′ l) (row (event k))
                                                     columns)))
                          (inner-reads fs (joinʳ vs (RootSc.ρ σ)) _ inside bound-reads
                                       (objectOf j) z)

                  same : ∀ j → per-object (objectOf j) ≡ emits l j
                  same j =
                    cong (adds s needed u (laneOf w ln l) c)
                         (sym (run-rename u (innerʳ fs (joinʳ vs (RootSc.ρ σ))) _ _ (reads j)
                                          (numAt w x l) body))

              per-lane
                : ∀ l
                → (if maskAt w m l
                   then Sum.reduce (emits l) (objectsOf env coll (eventAt w i l))
                   else 0ℚ)
                  ≡ addedAt w p n s needed a ln ρ′ (forObjects r es body) ctx c l
              per-lane l = cong (λ z → if maskAt w m l then z else 0ℚ) (sym (objects l))

      rootHolds : ∀ i (l : Fin (lanes w))
                → Reads (RootSc.ρ (rootSc {w = w} {Γ})) (rowAt′ i l) (rowAt′ i l)
      rootHolds i l z = cong (lookupRow (rowAt′ i l)) (ren-id z)

    lower-correct
      : ∀ (prog : Program Γ) ctx i t ln (o : ⟦ StateObj p n s ⟧ₒ) c
      → readAt s t (sem (lowerProgram w p n s needed prog ctx) ((i , (t , ln)) , o)) c
        ≡ readAt s t o c + Sum.reduce (added prog ctx i ln c) (allFin (lanes w))
    lower-correct prog ctx i t ln o c =
      lowerIn-correct (rootSound t ln) rootSc {i} {rowAt′ i} (rootHolds i) prog ctx o c

    lower-past
      : ∀ (prog : Program Γ) ctx i t ln (o : ⟦ StateObj p n s ⟧ₒ)
      → Past {p} {n} s t o
      → Past {p} {n} s t (sem (lowerProgram w p n s needed prog ctx) ((i , (t , ln)) , o))
    lower-past prog ctx i t ln o =
      lowerIn-past (rootSound t ln) rootSc i prog ctx o

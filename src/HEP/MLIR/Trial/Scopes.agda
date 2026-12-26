{-# OPTIONS --without-K --safe #-}

-- The expressions of the trial kernels have their values (`HEP.MLIR.Trial.Lower`,
-- in the model of `HEP.MLIR.Trial.Model`). A term reads an expression through a
-- `Scope`; `Reading σ x ρ` says that at the point `x` of `I` the scope `σ` reads
-- the row `ρ`. Then
--
--   * `expr-correct`, `exprs-correct`: the term for `e` takes at `x` the value of
--     `e` on `ρ`, folds included;
--   * each way of making a scope reads the row it should: `columns-reading`,
--     `under-reading`, `binding-reading`, `object-reading`, `moved-reading`,
--     `values-reading` and `given-reading`;
--   * `range-correct`, `range-objects`: a loop runs over the first objects of the
--     event, at most as many as the maximum (truncation is here);
--   * `cellₖ-correct`: the cell of a value;
--   * `expr-columns`: from the hypothesis of `Statement.Correct`, an expression
--     read off the columns has its value on the truncated event.
--
-- Nothing here is about how values are added up.
module HEP.MLIR.Trial.Scopes where

open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_; _∨_; not)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; map; foldl) renaming (_++_ to _++ˡ_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _⊓_; _≤_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; _≤ᵇ_) renaming (_+_ to _+ℚ_; _*_ to _*ℚ_)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary.Decidable.Core using (does; recompute)

open import Syntax.Ty using (Obj)

open import HEP.DSL.Types
open import HEP.DSL.Expr
open import HEP.DSL.Output using (Cells; inOne; inBins; _×ᶜ_)
open import HEP.DSL.Point using (Point; active; nominal)
open import HEP.DSL.Renaming using (Ren; ren; Within; within; source)
open import HEP.Core.Algebra using (algebra; cata; next; fusion; cata-map)
open import HEP.Core.Ragged using (objectAt) renaming (range to rangeʳ)
open import HEP.Semantics.Expr using (evalExpr; evalExprs)
open import HEP.Semantics.Reads using (Reads; reads-objects)
open import HEP.Semantics.Written using (size; cellOf)
open import HEP.Semantics.Output using (binOf)
open import HEP.MLIR.Sig using (IDX; ValObj; TupObj)
open import HEP.MLIR.Model using (V; Env; asVal; tupVal; objectsOf)
open import HEP.MLIR.Correct using (Stores)
open import HEP.MLIR.Input using (Holds; stores)
open import HEP.MLIR.Trial.Sig using (Op; _⇒_; id; _∘_; !; π₁; π₂)
open import HEP.MLIR.Trial.Model using (sem)
open import HEP.MLIR.Trial.Lower
  using (Scope; columns; _under_; moved; binding; readBound; collBound; object; readObject;
         readEvent; values; component; joined; given; range; _+ᵢ_; expr; exprs; cellₖ)
open import HEP.MLIR.Trial.Statement using (inputsFrom)

open import Codegen.Correct Op V using (SetsCC)
open import Syntax.Free.Universal Op SetsCC V using (⟦_⟧ₒ)

open Scope

private variable
  Γ Δ : Schema
  I J : Obj
  τ   : BTy
  fs  : Fields

private
  cong₃ : ∀ {A B C D : Set} (f : A → B → C → D) {a a′ b b′ c c′}
        → a ≡ a′ → b ≡ b′ → c ≡ c′ → f a b c ≡ f a′ b′ c′
  cong₃ f refl refl refl = refl

  if-cong : ∀ {A : Set} {b b′ : Bool} {x x′ y y′ : A}
          → b ≡ b′ → x ≡ x′ → y ≡ y′ → (if b then x else y) ≡ (if b′ then x′ else y′)
  if-cong refl refl refl = refl

module _ (env : Env) (θ : ℕ → ℚ) where

  private
    ⟪_⟫ : ∀ {A B} → A ⇒ B → ⟦ A ⟧ₒ → ⟦ B ⟧ₒ
    ⟪ f ⟫ = sem env θ f

    -- The objects with these indices, of the collection `c`.
    objectsAt : ∀ fs → String → List ℕ → List (ORow fs)
    objectsAt fs c = map (objectAt fs (Env.objNum env c) (Env.objBool env c))

  -- At `x`, the scope reads the row `ρ`: its columns, and for each collection
  -- the first objects of the event in a collection of the input, at most as many
  -- as the scope says, which is no more than the schema does.
  record Reading (σ : Scope Γ I) (x : ⟦ I ⟧ₒ) (ρ : Row Γ) : Set where
    field
      reads   : ∀ {τ} (r : Ref Γ (val τ)) → asVal τ (⟪ read σ r ⟫ x) ≡ lookupRow ρ r
      holds   : ∀ {m fs} (r : Ref Γ (objs m fs))
              → objects ρ r
                ≡ objectsAt fs (proj₁ (coll σ r))
                    (objectsOf env (proj₁ (coll σ r)) (proj₂ (coll σ r)) (⟪ event σ ⟫ x))
      bounded : ∀ {m fs} (r : Ref Γ (objs m fs)) → proj₂ (coll σ r) ≤ m

  open Reading public

  ------------------------------------------------------------------------
  -- The scopes
  ------------------------------------------------------------------------

  columns-reading : ∀ {event : ℕ → Event Γ} → Stores env event
                  → ∀ i → Reading columns i (row (event i))
  columns-reading st i = record
    { reads   = λ { {num} r → Stores.storesNum st r i ; {bool} r → Stores.storesBool st r i }
    ; holds   = λ r → Stores.storesObjs st r i
    ; bounded = λ _ → ℕP.≤-refl }

  under-reading : ∀ {σ : Scope Γ I} {ρ} (k : J ⇒ I) {y} → Reading σ (⟪ k ⟫ y) ρ
                → Reading (σ under k) y ρ
  under-reading k R = record { reads = reads R ; holds = holds R ; bounded = bounded R }

  component-reads : (r : Ref (vars fs) (val τ)) (z : ⟦ TupObj fs ⟧ₒ)
                  → asVal τ (⟪ component r ⟫ z) ≡ lookupRow (asRow (tupVal fs z)) r
  component-reads {fs = _ ∷ _} here      z       = refl
  component-reads {fs = _ ∷ _} (there r) (_ , z) = component-reads r z

  values-reading : ∀ vs (v : I ⇒ TupObj vs) x
                 → Reading (values vs v) x (asRow (tupVal vs (⟪ v ⟫ x)))
  values-reading vs v x = record
    { reads   = λ r → component-reads r (⟪ v ⟫ x)
    ; holds   = λ r → ⊥-elim (noCollsV vs r)
    ; bounded = λ r → ⊥-elim (noCollsV vs r) }

  module _ {σ : Scope Γ I} {x ρ} (R : Reading σ x ρ) where

    private
      bound-reads : ∀ us (v : I ⇒ TupObj us) (r : Ref (vars us ++ˡ Γ) (val τ))
                  → asVal τ (⟪ readBound us v (read σ) r ⟫ x)
                    ≡ lookupRow (bindRow (tupVal us (⟪ v ⟫ x)) ρ) r
      bound-reads []       v r         = reads R r
      bound-reads (_ ∷ us) v here      = refl
      bound-reads (_ ∷ us) v (there r) = bound-reads us (π₂ ∘ v) r

      bound-holds : ∀ us (b : ORow us) {m fs} (r : Ref (vars us ++ˡ Γ) (objs m fs))
                  → let c = collBound us (coll σ) r in
                    objects (bindRow b ρ) r
                      ≡ objectsAt fs (proj₁ c)
                          (objectsOf env (proj₁ c) (proj₂ c) (⟪ event σ ⟫ x))
      bound-holds []       []      r         = holds R r
      bound-holds (_ ∷ us) (_ ∷ b) (there r) = bound-holds us b r

      bound-bounded : ∀ us {m fs} (r : Ref (vars us ++ˡ Γ) (objs m fs))
                    → proj₂ (collBound us (coll σ) r) ≤ m
      bound-bounded []       r         = bounded R r
      bound-bounded (_ ∷ us) (there r) = bound-bounded us r

    binding-reading : ∀ vs (v : I ⇒ TupObj vs)
                    → Reading (binding vs v σ) x (bindRow (tupVal vs (⟪ v ⟫ x)) ρ)
    binding-reading vs v = record
      { reads   = bound-reads vs v
      ; holds   = bound-holds vs (tupVal vs (⟪ v ⟫ x))
      ; bounded = bound-bounded vs }

    private
      event-reads : ∀ Δ (f : ∀ {τ} → Ref Δ (val τ) → I ⇒ ValObj τ) (r′ : Row Δ)
                  → (∀ {τ} (r : Ref Δ (val τ)) → asVal τ (⟪ f r ⟫ x) ≡ lookupRow r′ r)
                  → (r : Ref (scalars Δ) (val τ))
                  → asVal τ (⟪ readEvent Δ f r ⟫ x) ≡ lookupRow (scalarRow Δ r′) r
      event-reads (column _ (val _) ∷ Δ)    f (_ ∷ r′) p here      = p here
      event-reads (column _ (val _) ∷ Δ)    f (_ ∷ r′) p (there r) =
        event-reads Δ (λ y → f (there y)) r′ (λ y → p (there y)) r
      event-reads (column _ (objs _ _) ∷ Δ) f (_ ∷ r′) p r         =
        event-reads Δ (λ y → f (there y)) r′ (λ y → p (there y)) r

      object-reads : ∀ gs c (j : I ⇒ IDX) (r : Ref (inner gs Γ) (val τ))
                   → asVal τ (⟪ readObject gs c j (read σ) r ⟫ x)
                     ≡ lookupRow (innerRow (objectAt gs (Env.objNum env c) (Env.objBool env c)
                                                     (⟪ j ⟫ x)) ρ) r
      object-reads []               c j r         = event-reads Γ (read σ) ρ (reads R) r
      object-reads ((_ , num)  ∷ gs) c j here      = refl
      object-reads ((_ , bool) ∷ gs) c j here      = refl
      object-reads ((_ , num)  ∷ gs) c j (there r) = object-reads gs c j r
      object-reads ((_ , bool) ∷ gs) c j (there r) = object-reads gs c j r

    object-reading : ∀ gs c (j : I ⇒ IDX)
                   → Reading (object gs c j σ) x
                       (innerRow (objectAt gs (Env.objNum env c) (Env.objBool env c) (⟪ j ⟫ x)) ρ)
    object-reading gs c j = record
      { reads   = object-reads gs c j
      ; holds   = λ r → ⊥-elim (noColls gs r)
      ; bounded = λ r → ⊥-elim (noColls gs r) }

    private
      source-bounded : ∀ {m fs} (w : Within Γ m fs) → proj₂ (coll σ (source w)) ≤ m
      source-bounded {m} (within r p) = ℕP.≤-trans (bounded R r) (recompute (_ ℕP.≤? m) p)

    -- A renamed scope reads the row that the renaming picks out.
    moved-reading : (π : Ren Γ Δ) (ρ′ : Row Δ) → Reads π ρ ρ′ → Reading (moved π σ) x ρ′
    moved-reading π ρ′ q = record
      { reads   = λ r → trans (reads R (ren π r)) (q r)
      ; holds   = λ r → trans (sym (reads-objects π ρ ρ′ q r)) (holds R (source (ren π r)))
      ; bounded = λ r → source-bounded (ren π r) }

  -- The inputs from place `k` on.
  given-reading : ∀ {I} (gs : Fields) k (x : ⟦ I ⟧ₒ)
                → Reading (given {I = I} gs k) x (asRow (inputsFrom θ gs k))
  given-reading {I} gs k x = record
    { reads   = input-reads gs k
    ; holds   = λ r → ⊥-elim (noCollsV gs r)
    ; bounded = λ r → ⊥-elim (noCollsV gs r) }
    where
      input-reads : ∀ gs k (r : Ref (vars gs) (val τ))
                  → asVal τ (⟪ read (given {I = I} gs k) r ⟫ x) ≡ lookupRow (asRow (inputsFrom θ gs k)) r
      input-reads ((_ , num)  ∷ gs) k here      = refl
      input-reads ((_ , bool) ∷ gs) k here      = refl
      input-reads ((_ , num)  ∷ gs) k (there r) =
        trans (input-reads gs (suc k) r)
              (cong (λ n → lookupRow (asRow (inputsFrom θ gs n)) r) (ℕP.+-comm 1 k))
      input-reads ((_ , bool) ∷ gs) k (there r) =
        trans (input-reads gs (suc k) r)
              (cong (λ n → lookupRow (asRow (inputsFrom θ gs n)) r) (ℕP.+-comm 1 k))

  ------------------------------------------------------------------------
  -- Indices and ranges
  ------------------------------------------------------------------------

  +ᵢ-correct : (i : I ⇒ IDX) (n : ℕ) (x : ⟦ I ⟧ₒ) → ⟪ i +ᵢ n ⟫ x ≡ ⟪ i ⟫ x + n
  +ᵢ-correct i zero    x = sym (ℕP.+-identityʳ _)
  +ᵢ-correct i (suc n) x = refl

  -- A range starts where the event's objects do and has at most `m` of them.
  range-correct : ∀ c m (i : I ⇒ IDX) x
                → let lo = Env.offCol env c (⟪ i ⟫ x) in
                  ⟪ range (c , m) i ⟫ x
                  ≡ (lo , Env.offCol env c (suc (⟪ i ⟫ x)) ⊓ (lo + m))
  range-correct c m i x =
    cong (λ n → Env.offCol env c (⟪ i ⟫ x)
              , Env.offCol env c n ⊓ (Env.offCol env c (⟪ i ⟫ x) + m))
         (ℕP.+-comm (⟪ i ⟫ x) 1)

  range-objects : ∀ c m (i : I ⇒ IDX) x
                → rangeʳ (proj₁ (⟪ range (c , m) i ⟫ x)) (proj₂ (⟪ range (c , m) i ⟫ x))
                  ≡ objectsOf env c m (⟪ i ⟫ x)
  range-objects c m i x =
    cong (λ b → rangeʳ (proj₁ b) (proj₂ b)) (range-correct c m i x)

  ------------------------------------------------------------------------
  -- Expressions
  ------------------------------------------------------------------------

  private
    joined-row : ∀ st it (a : I ⇒ TupObj st) (b : I ⇒ TupObj it) x
               → asRow (tupVal (st ++ˡ it) (⟪ joined st a b ⟫ x))
                 ≡ stepRow (tupVal st (⟪ a ⟫ x)) (tupVal it (⟪ b ⟫ x))
    joined-row []       it a b x = refl
    joined-row (_ ∷ st) it a b x = cong (_ ∷_) (joined-row st it (π₂ ∘ a) b x)

  module _ (u : Point) where
    mutual
      expr-correct : ∀ {σ : Scope Γ I} {x ρ} → Reading σ x ρ → (e : Expr Γ τ)
                   → asVal τ (⟪ expr u σ e ⟫ x) ≡ evalExpr u ρ e
      expr-correct R (col r)    = reads R r
      expr-correct R (lit d)    = refl
      expr-correct R (litB b)   = refl
      expr-correct R (add a b)  = cong₂ _+ℚ_ (expr-correct R a) (expr-correct R b)
      expr-correct R (mul a b)  = cong₂ _*ℚ_ (expr-correct R a) (expr-correct R b)
      expr-correct R (ge a b)   =
        cong₂ (λ p q → q ≤ᵇ p) (expr-correct R a) (expr-correct R b)
      expr-correct R (eqN a b)  =
        cong₂ (λ p q → does (p ℚP.≟ q)) (expr-correct R a) (expr-correct R b)
      expr-correct R (andB a b) = cong₂ _∧_ (expr-correct R a) (expr-correct R b)
      expr-correct R (orB a b)  = cong₂ _∨_ (expr-correct R a) (expr-correct R b)
      expr-correct R (notB a)   = cong not (expr-correct R a)
      expr-correct R (ite {num} c a b) =
        if-cong (expr-correct R c) (expr-correct R a) (expr-correct R b)
      expr-correct R (ite {bool} c a b) =
        if-cong (expr-correct R c) (expr-correct R a) (expr-correct R b)
      expr-correct R (varied p s a b) with active u p s
      ... | true  = expr-correct R b
      ... | false = expr-correct R a
      -- The loop's state is the fold's, turn by turn.
      expr-correct {σ = σ} {x} {ρ} R (fold {fs} {it} {st} r items start step result) =
        trans (expr-correct (values-reading st id final) result)
          (cong (λ s → evalExpr u (asRow s) result) state)
        where
          c  = proj₁ (coll σ r)
          m  = proj₂ (coll σ r)
          i  = ⟪ event σ ⟫ x
          objectOf = objectAt fs (Env.objNum env c) (Env.objBool env c)

          turn = exprs u (values (st ++ˡ it) id) step
                   ∘ joined st π₂ (exprs u (object fs c π₂ (σ under π₁)) items ∘ π₁)

          bounds = ⟪ range (coll σ r) (event σ) ⟫ x
          js     = rangeʳ (proj₁ bounds) (proj₂ bounds)
          s₀     = ⟪ exprs u (values [] !) start ⟫ x
          next′  = λ s j → ⟪ turn ⟫ ((x , j) , s)
          final  = foldl next′ s₀ js

          alg = algebra (evalExprs u [] start)
                        (λ s o → evalExprs u (stepRow s (evalExprs u (innerRow o ρ) items)) step)

          one-turn : ∀ s j → tupVal st (next′ s j) ≡ next alg (tupVal st s) (objectOf j)
          one-turn s j =
            trans (exprs-correct (values-reading (st ++ˡ it) id _) step)
              (cong (λ z → evalExprs u z step)
                (trans (joined-row st it π₂ (exprs u (object fs c π₂ (σ under π₁)) items ∘ π₁)
                                   ((x , j) , s))
                       (cong (stepRow (tupVal st s))
                             (exprs-correct
                               (object-reading (under-reading π₁ R) fs c π₂) items))))

          state : tupVal st final ≡ cata alg (objects ρ r)
          state =
            trans (fusion (algebra s₀ next′)
                          (algebra (evalExprs u [] start) (λ s j → next alg s (objectOf j)))
                          (tupVal st)
                          (exprs-correct (values-reading [] ! x) start)
                          one-turn js)
              (trans (sym (cata-map alg objectOf js))
                     (cong (cata alg)
                           (trans (cong (map objectOf) (range-objects c m (event σ) x))
                                  (sym (holds R r)))))

      exprs-correct : ∀ {σ : Scope Γ I} {x ρ} → Reading σ x ρ → (es : Exprs Γ fs)
                    → tupVal fs (⟪ exprs u σ es ⟫ x) ≡ evalExprs u ρ es
      exprs-correct R done         = refl
      exprs-correct R (_ ≔ e ⨾ es) = cong₂ _∷_ (expr-correct R e) (exprs-correct R es)

  expr-columns : ∀ {input : ℕ → RawEvent Γ} → Holds env input
               → ∀ u i (e : Expr Γ τ)
               → asVal τ (⟪ expr u columns e ⟫ i) ≡ evalExpr u (row (truncate (input i))) e
  expr-columns h u i e = expr-correct u (columns-reading (stores h) i) e

  ------------------------------------------------------------------------
  -- Cells
  ------------------------------------------------------------------------

  cellₖ-correct : ∀ {ys} (c : Cells ys) (y : I ⇒ TupObj ys) x
                → ⟪ cellₖ c y ⟫ x ≡ cellOf c (tupVal ys (⟪ y ⟫ x))
  cellₖ-correct inOne                y x = refl
  cellₖ-correct {ys = ys} (inBins a e) y x =
    cong (binOf a) (expr-correct nominal (values-reading ys y x) e)
  cellₖ-correct (c ×ᶜ d)             y x =
    cong₂ (λ i j → i * size d + j) (cellₖ-correct c y x) (cellₖ-correct d y x)

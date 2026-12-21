{-# OPTIONS --without-K --safe #-}

-- The lowering is correct in the model of `HEP.MLIR.Model`: one iteration of a
-- kernel body adds to every cell of the output tensors exactly what the core
-- program emits for the events of that iteration, and the loop adds it for all
-- of them.
module HEP.MLIR.Correct where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; not; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.List.Base using (List; []; _∷_; _++_; foldl; foldr; map; concatMap; allFin)
open import Data.Maybe.Base using (nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _≡ᵇ_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _≤ᵇ_)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary.Decidable.Core using (does)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Variations using (Universe; universes)
open import HEP.DSL.Dependence using (reaches; selects)
open import HEP.Backend.Eval using (evalExpr; binOf; active)
open import HEP.Backend.Plan
open import HEP.Category.Fold using (BinMoments; mkMoments)
open import HEP.Core.Ragged
open import HEP.Core.Resolve using (resolve; resolve-correct)
open import HEP.Core.Reducer
open import HEP.Core.Program
open import HEP.Core.Elaborate using (elaborate)
open import HEP.MLIR.Sig
open import HEP.MLIR.Model
open import HEP.MLIR.LowerAnalysis
open import HEP.MLIR.Body using (ValObj; lowerBody)

open import Codegen.Correct ΣHEP V using (SetsCC; toS)
open import Syntax.Free.Universal ΣHEP SetsCC V using (⟦_⟧ₒ; module Interpret)
import Codegen.CSE ΣHEP eqHEP as CSE
open import Codegen.Functor ΣHEP using (emit)
open import Syntax.Free ΣHEP using (_⇒_; _∘_; gen; ⟨_,_⟩; π₂)

module Sum = Reduce sumℚ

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
-- Cells of the two output tensors, and what an emission contributes
------------------------------------------------------------------------

data Cell (p : Plan) (n : ℕ) : Set where
  histCell : HistIx (nVarSlots p) (nHistSlots p) (nBinSlots p) → Cell p n
  cutCell  : CutIx (nVarSlots p) n → Cell p n

read : ∀ {p n} → ⟦ OutObj p n ⟧ₒ → Cell p n → ℚ
read (h , c) (histCell i) = h i
read (h , c) (cutCell i)  = c i

nonEmpty : Axis → Bool
nonEmpty (mkAxis zero    _ _) = false
nonEmpty (mkAxis (suc _) _ _) = true

module _ {p : Plan} {n : ℕ} (needed : (s : Summary) → Site s → Universe → Bool)
         (u : Universe) where

  contrib : Cell p n → Emission → ℚ
  contrib (histCell ((v , h) , (b , k))) (emission moments (path , ax) i x) =
    if needed moments (path , ax) u ∧ nonEmpty ax
         ∧ (toℕ v ≡ᵇ findVarIdx u (planVars p))
         ∧ (toℕ h ≡ᵇ findHistIdx path (planHists p))
         ∧ (toℕ b ≡ᵇ i)
    then momentAt k x else 0ℚ
  contrib (cutCell ((v , j) , f)) (emission counts r i x) =
    if needed counts r u
         ∧ (toℕ v ≡ᵇ findVarIdx u (planVars p))
         ∧ (toℕ j ≡ᵇ r)
    then fieldAt f x else 0ℚ
  contrib (histCell _) (emission counts _ _ _)  = 0ℚ
  contrib (cutCell _) (emission moments _ _ _) = 0ℚ

  total : Cell p n → List Emission → ℚ
  total c = Sum.reduce (contrib c)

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

  -- The body of a sum computes its expression for one object.
  lowerBody-correct
    : ∀ fs Γ c {τ} (e : Expr (inner fs Γ) τ) i j
    → lane one τ (sem (lowerBody fs Γ c e) (i , j)) zero
      ≡ evalExpr nothing (bodyRow env c fs Γ i j) e
  lowerBody-correct fs Γ c {num} (col r) i j
    with ofObject fs r | lookup-innerNum (λ f → Env.objNum env c f j) (λ f → Env.objBool env c f j)
                           (λ x → Env.numCol env x i) (λ x → Env.boolCol env x i) fs Γ r
  ... | true  | p = sym p
  ... | false | p = sym p
  lowerBody-correct fs Γ c {bool} (col r) i j
    with ofObject fs r | lookup-innerBool (λ f → Env.objNum env c f j) (λ f → Env.objBool env c f j)
                           (λ x → Env.numCol env x i) (λ x → Env.boolCol env x i) fs Γ r
  ... | true  | p = sym p
  ... | false | p = sym p
  lowerBody-correct fs Γ c (lit d)  i j = refl
  lowerBody-correct fs Γ c (litB b) i j = refl
  lowerBody-correct fs Γ c (add a b) i j =
    cong₂ _+_ (lowerBody-correct fs Γ c a i j) (lowerBody-correct fs Γ c b i j)
  lowerBody-correct fs Γ c (mul a b) i j =
    cong₂ _*_ (lowerBody-correct fs Γ c a i j) (lowerBody-correct fs Γ c b i j)
  lowerBody-correct fs Γ c (ge a b) i j =
    cong₂ (λ x y → y ≤ᵇ x) (lowerBody-correct fs Γ c a i j) (lowerBody-correct fs Γ c b i j)
  lowerBody-correct fs Γ c (eqN a b) i j =
    cong₂ (λ x y → does (x ℚP.≟ y))
          (lowerBody-correct fs Γ c a i j) (lowerBody-correct fs Γ c b i j)
  lowerBody-correct fs Γ c (andB a b) i j =
    cong₂ _∧_ (lowerBody-correct fs Γ c a i j) (lowerBody-correct fs Γ c b i j)
  lowerBody-correct fs Γ c (orB a b) i j =
    cong₂ _∨_ (lowerBody-correct fs Γ c a i j) (lowerBody-correct fs Γ c b i j)
  lowerBody-correct fs Γ c (notB a) i j = cong not (lowerBody-correct fs Γ c a i j)
  lowerBody-correct fs Γ c (ite {num} b t f) i j =
    cong₃ (λ x y z → if x then y else z) (lowerBody-correct fs Γ c b i j)
          (lowerBody-correct fs Γ c t i j) (lowerBody-correct fs Γ c f i j)
  lowerBody-correct fs Γ c (ite {bool} b t f) i j =
    cong₃ (λ x y z → if x then y else z) (lowerBody-correct fs Γ c b i j)
          (lowerBody-correct fs Γ c t i j) (lowerBody-correct fs Γ c f i j)
  lowerBody-correct fs Γ c (varied v a b) i j = lowerBody-correct fs Γ c a i j
  lowerBody-correct fs Γ c (sum r _) i j = ⊥-elim (noColls fs r)

  -- So adding the body up over an event's objects, as the printed loop does,
  -- gives what the model takes `sumOver` to mean.
  loop-body-correct
    : ∀ fs Γ c (e : Expr (inner fs Γ) num) i
    → foldr (λ j s → sem (lowerBody fs Γ c e) (i , j) + s) 0ℚ (objectsOf env c i)
      ≡ sumAt env c fs Γ e i
  loop-body-correct fs Γ c e i = over (objectsOf env c i)
    where
      over : ∀ js → foldr (λ j s → sem (lowerBody fs Γ c e) (i , j) + s) 0ℚ js
                    ≡ foldr (λ j s → evalExpr nothing (bodyRow env c fs Γ i j) e + s) 0ℚ js
      over []       = refl
      over (j ∷ js) = cong₂ _+_ (lowerBody-correct fs Γ c e i j) (over js)

  module _ {Γ} {event : ℕ → Event Γ} (st : Stores env event) (w : Width) (u : Universe) where

    private
      binary : ∀ {a b c : Set} (f : a → b → c) {x x′ y y′}
             → x ≡ x′ → y ≡ y′ → f x y ≡ f x′ y′
      binary f refl refl = refl

      if-cong : ∀ {A : Set} {b b′ : Bool} {x x′ y y′ : A}
              → b ≡ b′ → x ≡ x′ → y ≡ y′
              → (if b then x else y) ≡ (if b′ then x′ else y′)
      if-cong refl refl refl = refl

    lowerExpr-correct
      : ∀ {τ} (e : Expr Γ τ) i l
      → lane w τ (sem (lowerExpr w u e) i) l
        ≡ evalExpr u (row (event (eventAt w i l))) e
    lowerExpr-correct (sum {fs} r body) i l =
      trans (numAt-nums w _ l)
        (trans (over (objectsOf env c n))
               (sym (cong (foldr (λ o s → evalExpr u (innerRow o (row (event n))) body + s) 0ℚ)
                          (storesObjs st r n))))
      where
        n = eventAt w i l
        c = refName r
        objectOf : ℕ → ORow fs
        objectOf = objectAt fs (Env.objNum env c) (Env.objBool env c)

        columns : Agrees (λ x → Env.numCol env x n) (λ x → Env.boolCol env x n) (row (event n))
        columns = record
          { agreeNum  = λ x → storesNum st x n
          ; agreeBool = λ x → storesBool st x n
          }

        one-object : ∀ j → evalExpr nothing (bodyRow env c fs Γ n j) (resolve u body)
                           ≡ evalExpr u (innerRow (objectOf j) (row (event n))) body
        one-object j =
          trans (resolve-correct u (bodyRow env c fs Γ n j) body)
                (cong (λ r′ → evalExpr u r′ body)
                      (sym (innerRow-from fs (Env.objNum env c) (Env.objBool env c) j
                                          (row (event n)) columns)))

        over : ∀ js
             → foldr (λ j s → evalExpr nothing (bodyRow env c fs Γ n j) (resolve u body) + s) 0ℚ js
               ≡ foldr (λ o s → evalExpr u (innerRow o (row (event n))) body + s) 0ℚ
                       (map objectOf js)
        over []       = refl
        over (j ∷ js) = cong₂ _+_ (one-object j) (over js)
    lowerExpr-correct (col {num} r) i l =
      trans (numAt-nums w _ l) (storesNum st r _)
    lowerExpr-correct (col {bool} r) i l =
      trans (maskAt-masks w _ l) (storesBool st r _)
    lowerExpr-correct (lit d) i l  = numAt-nums w _ l
    lowerExpr-correct (litB b) i l = maskAt-masks w _ l
    lowerExpr-correct (add a b) i l =
      trans (numAt-nums w _ l) (binary _+_ (lowerExpr-correct a i l) (lowerExpr-correct b i l))
    lowerExpr-correct (mul a b) i l =
      trans (numAt-nums w _ l) (binary _*_ (lowerExpr-correct a i l) (lowerExpr-correct b i l))
    lowerExpr-correct (ge a b) i l =
      trans (maskAt-masks w _ l)
        (binary (λ x y → y ≤ᵇ x) (lowerExpr-correct a i l) (lowerExpr-correct b i l))
    lowerExpr-correct (eqN a b) i l =
      trans (maskAt-masks w _ l)
        (binary (λ x y → does (x ℚP.≟ y))
                (lowerExpr-correct a i l) (lowerExpr-correct b i l))
    lowerExpr-correct (andB a b) i l =
      trans (maskAt-masks w _ l) (binary _∧_ (lowerExpr-correct a i l) (lowerExpr-correct b i l))
    lowerExpr-correct (orB a b) i l =
      trans (maskAt-masks w _ l) (binary _∨_ (lowerExpr-correct a i l) (lowerExpr-correct b i l))
    lowerExpr-correct (notB a) i l =
      trans (maskAt-masks w _ l) (cong not (lowerExpr-correct a i l))
    lowerExpr-correct (ite {num} c t f) i l =
      trans (numAt-nums w _ l)
        (if-cong (lowerExpr-correct c i l) (lowerExpr-correct t i l) (lowerExpr-correct f i l))
    lowerExpr-correct (ite {bool} c t f) i l =
      trans (maskAt-masks w _ l)
        (if-cong (lowerExpr-correct c i l) (lowerExpr-correct t i l) (lowerExpr-correct f i l))
    lowerExpr-correct (varied v a b) i l with active u v
    ... | true  = lowerExpr-correct b i l
    ... | false = lowerExpr-correct a i l

------------------------------------------------------------------------
-- The two accumulation steps
------------------------------------------------------------------------

  accum-correct
    : ∀ (w : Width) (p : Plan) (v h m : ℕ) (lo hi : Decimal)
        (msk : IDX ⇒ MaskObj w) (wgt obs : IDX ⇒ NumObj w)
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

  module _ {Γ} {event : ℕ → Event Γ} (st : Stores env event)
           (w : Width) (p : Plan) (n : ℕ)
           (needed : (s : Summary) → Site s → Universe → Bool) where

    private
      Ls : List (Fin (lanes w))
      Ls = allFin (lanes w)

      rowAt′ : ℕ → Fin (lanes w) → Row Γ
      rowAt′ i l = row (event (eventAt w i l))

    -- What the program emits for the lanes of iteration `i` that the mask keeps.
    added : Program Γ → KernelCtx w → ℕ → Cell p n → Fin (lanes w) → ℚ
    added prog ctx i c l =
      if maskAt w (sem (KernelCtx.kMask ctx) i) l
      then total needed (KernelCtx.kUniverse ctx) c
             (run (KernelCtx.kUniverse ctx) (rowAt′ i l)
                  (numAt w (sem (KernelCtx.kWeight ctx) i) l) prog)
      else 0ℚ

    private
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

    private
      weighted : ∀ a x → mkMoments a (a * a) (a * x)
                       ≡ mkMoments (a * 1ℚ) ((a * a) * 1ℚ) (a * x)
      weighted a x =
        cong₂ (λ s₁ s₂ → mkMoments s₁ s₂ (a * x))
              (sym (ℚP.*-identityʳ a)) (sym (ℚP.*-identityʳ (a * a)))

      hist-correct
        : ∀ path ax (e : Expr Γ num) ctx
        → needed moments (path , ax) (KernelCtx.kUniverse ctx) ≡ true
        → ∀ i (o : ⟦ OutObj p n ⟧ₒ) c
        → read (sem (putHist w p n path ax e ctx) (i , o)) c
          ≡ read o c + Sum.reduce (added (put moments (path , ax) e) ctx i c) Ls
      hist-correct path (mkAxis zero lo hi) e ctx q i o (histCell c) =
        nothing-added (proj₁ o c) none
        where
          none : ∀ l → added (put moments (path , mkAxis zero lo hi) e) ctx i (histCell c) l ≡ 0ℚ
          none l rewrite q = if-zero (maskAt w (sem (KernelCtx.kMask ctx) i) l)
      hist-correct path (mkAxis zero lo hi) e ctx q i o (cutCell c) =
        nothing-added (proj₂ o c) (λ l → if-zero (maskAt w (sem (KernelCtx.kMask ctx) i) l))
      hist-correct path (mkAxis (suc m) lo hi) e ctx q i o (cutCell c) =
        nothing-added (proj₂ o c) (λ l → if-zero (maskAt w (sem (KernelCtx.kMask ctx) i) l))
      hist-correct path (mkAxis (suc m) lo hi) e ctx q i o
        (histCell ix@((v , h) , (b , k))) =
        trans (accum-correct w p slot idx m lo hi
                 (KernelCtx.kMask ctx) (KernelCtx.kWeight ctx) (lowerExpr w u e)
                 i (proj₁ o) ix)
              (cong (proj₁ o ix +_) (Sum.reduce-cong lane-correct Ls))
        where
          u = KernelCtx.kUniverse ctx
          ax = mkAxis (suc m) lo hi
          slot = findVarIdx u (planVars p)
          idx = findHistIdx path (planHists p)

          here′ : Bool
          here′ = (toℕ v ≡ᵇ slot) ∧ (toℕ h ≡ᵇ idx)

          -- the same contribution, with the value the evaluator computes
          spec : ∀ l x → fillDelta slot idx (binOf ax x)
                           (maskAt w (sem (KernelCtx.kMask ctx) i) l)
                           (numAt w (sem (KernelCtx.kWeight ctx) i) l) x ix
                         ≡ (if maskAt w (sem (KernelCtx.kMask ctx) i) l
                            then (if (toℕ v ≡ᵇ slot) ∧ (toℕ h ≡ᵇ idx) ∧ (toℕ b ≡ᵇ binOf ax x)
                                  then momentAt k (Reducer.act momentsR
                                         (numAt w (sem (KernelCtx.kWeight ctx) i) l)
                                         (entry moments x))
                                  else 0ℚ) + 0ℚ
                            else 0ℚ)
          spec l x = masked (maskAt w (sem (KernelCtx.kMask ctx) i) l) _
                       (cong (momentAt k) (weighted _ x))

          lane-correct
            : ∀ l → fillDelta slot idx (binOf ax (numAt w (sem (lowerExpr w u e) i) l))
                      (maskAt w (sem (KernelCtx.kMask ctx) i) l)
                      (numAt w (sem (KernelCtx.kWeight ctx) i) l)
                      (numAt w (sem (lowerExpr w u e) i) l) ix
                    ≡ added (put moments (path , ax) e) ctx i (histCell ix) l
          lane-correct l =
            trans (cong (λ x → fillDelta slot idx (binOf ax x)
                                 (maskAt w (sem (KernelCtx.kMask ctx) i) l)
                                 (numAt w (sem (KernelCtx.kWeight ctx) i) l) x ix)
                        (lowerExpr-correct st w u e i l))
              (trans (spec l (evalExpr u (rowAt′ i l) e)) (same q))
            where
              same : needed moments (path , ax) u ≡ true → _
                   ≡ added (put moments (path , ax) e) ctx i (histCell ix) l
              same q′ rewrite q′ = refl

      cut-correct
        : ∀ r (cond : Expr Γ bool) ctx
        → needed counts r (KernelCtx.kUniverse ctx) ≡ true
        → ∀ i (o : ⟦ OutObj p n ⟧ₒ) c
        → read (sem (putCut w p n r cond ctx) (i , o)) c
          ≡ read o c + Sum.reduce (added (put counts r cond) ctx i c) Ls
      cut-correct r cond ctx q i o (histCell c) =
        nothing-added (proj₁ o c) (λ l → if-zero (maskAt w (sem (KernelCtx.kMask ctx) i) l))
      cut-correct r cond ctx q i o (cutCell ix@((v , j) , f)) =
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
          reached l = maskAt w (sem (KernelCtx.kMask ctx) i) l
          passes l = maskAt w (sem (lowerExpr w u cond) i) l
          weightOf : Fin (lanes w) → ℚ
          weightOf l = numAt w (sem (KernelCtx.kWeight ctx) i) l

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
                             ≡ added (put counts r cond) ctx i (cutCell ix) l
          lane-correct l =
            trans (cong (λ z → cutDelta slot r (reached l) z (weightOf l) ix)
                        (lowerExpr-correct st w u cond i l))
              (trans (spec (weightOf l) (reached l) (evalExpr u (rowAt′ i l) cond)) (same q))
            where
              same : needed counts r u ≡ true → _
                   ≡ added (put counts r cond) ctx i (cutCell ix) l
              same q′ rewrite q′ = refl

    lower-correct
      : ∀ (prog : Program Γ) ctx i (o : ⟦ OutObj p n ⟧ₒ) c
      → read (sem (lowerProgram w p n needed prog ctx) (i , o)) c
        ≡ read o c + Sum.reduce (added prog ctx i c) Ls

    lower-correct skip ctx i o c =
      nothing-added (read o c) (λ l → if-zero (maskAt w (sem (KernelCtx.kMask ctx) i) l))

    lower-correct (a & b) ctx i o c =
      trans (lower-correct b ctx i (sem (lowerProgram w p n needed a ctx) (i , o)) c)
        (trans (cong (_+ Sum.reduce (added b ctx i c) Ls) (lower-correct a ctx i o c))
          (trans (ℚP.+-assoc (read o c) _ _)
                 (cong (read o c +_)
                   (trans (sym (Sum.reduce-∙ (added a ctx i c) (added b ctx i c) Ls))
                          (Sum.reduce-cong both Ls)))))
      where
        u = KernelCtx.kUniverse ctx
        both : ∀ l → added a ctx i c l + added b ctx i c l ≡ added (a & b) ctx i c l
        both l with maskAt w (sem (KernelCtx.kMask ctx) i) l
        ... | false = refl
        ... | true  = sym (Sum.reduce-++ (contrib needed u c) (run u _ _ a) _)

    lower-correct (guard cond a) ctx i o c =
      trans (lower-correct a ctx′ i o c)
            (cong (read o c +_) (Sum.reduce-cong narrowed Ls))
      where
        u = KernelCtx.kUniverse ctx
        ctx′ = record ctx
          { kMask = gen (andI w) ∘ ⟨ KernelCtx.kMask ctx , lowerExpr w u cond ⟩ }

        narrowed : ∀ l → added a ctx′ i c l ≡ added (guard cond a) ctx i c l
        narrowed l
          rewrite maskAt-masks w (λ l′ → maskAt w (sem (KernelCtx.kMask ctx) i) l′
                                      ∧ maskAt w (sem (lowerExpr w u cond) i) l′) l
                | lowerExpr-correct st w u cond i l
          with maskAt w (sem (KernelCtx.kMask ctx) i) l | evalExpr u (rowAt′ i l) cond
        ... | false | _     = refl
        ... | true  | false = refl
        ... | true  | true  = refl

    lower-correct (scale v a) ctx i o c =
      trans (lower-correct a ctx′ i o c)
            (cong (read o c +_) (Sum.reduce-cong scaled Ls))
      where
        u = KernelCtx.kUniverse ctx
        ctx′ = record ctx
          { kWeight = gen (mulF w) ∘ ⟨ KernelCtx.kWeight ctx , lowerExpr w u v ⟩ }

        scaled : ∀ l → added a ctx′ i c l ≡ added (scale v a) ctx i c l
        scaled l
          rewrite numAt-nums w (λ l′ → numAt w (sem (KernelCtx.kWeight ctx) i) l′
                                     * numAt w (sem (lowerExpr w u v) i) l′) l
                | lowerExpr-correct st w u v i l = refl

    lower-correct (put moments (path , ax) e) ctx i o c =
      gate (needed moments (path , ax) u) refl
      where
        u = KernelCtx.kUniverse ctx

        gate : ∀ b → needed moments (path , ax) u ≡ b
             → read (sem (if b then putHist w p n path ax e ctx else π₂) (i , o)) c
               ≡ read o c + Sum.reduce (added (put moments (path , ax) e) ctx i c) Ls
        gate true  q = hist-correct path ax e ctx q i o c
        gate false q = nothing-added (read o c) (skipped c)
          where
            skipped : ∀ c l → added (put moments (path , ax) e) ctx i c l ≡ 0ℚ
            skipped (histCell _) l rewrite q = if-zero (maskAt w (sem (KernelCtx.kMask ctx) i) l)
            skipped (cutCell _)  l = if-zero (maskAt w (sem (KernelCtx.kMask ctx) i) l)

    lower-correct (put counts r cond) ctx i o c = gate (needed counts r u) refl
      where
        u = KernelCtx.kUniverse ctx

        gate : ∀ b → needed counts r u ≡ b
             → read (sem (if b then putCut w p n r cond ctx else π₂) (i , o)) c
               ≡ read o c + Sum.reduce (added (put counts r cond) ctx i c) Ls
        gate true  q = cut-correct r cond ctx q i o c
        gate false q = nothing-added (read o c) (skipped c)
          where
            skipped : ∀ c l → added (put counts r cond) ctx i c l ≡ 0ℚ
            skipped (cutCell _)  l rewrite q = if-zero (maskAt w (sem (KernelCtx.kMask ctx) i) l)
            skipped (histCell _) l = if-zero (maskAt w (sem (KernelCtx.kMask ctx) i) l)

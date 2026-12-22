{-# OPTIONS --without-K --safe #-}

-- The whole kernel: fill zeroed buffers over any range of iterations, then
-- finalize. Every histogram bin and cutflow row, in every universe, then holds
-- what the core says it should — and so, by `HEP.Semantics.Core`, what the
-- reference evaluator and cutflow give.
--
-- The statements are about the model of `HEP.MLIR.Model`: the loop is a fold of
-- the body over its indices and `finalize` is the copy of the listed slots.
-- That those two are what the printed `scf.for` loops do is tested
-- (`make rt-test`), not proved, as are the text of each operation, the
-- floating-point arithmetic and that indices are in bounds.
module HEP.MLIR.Kernel where

open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; zero; toℕ)
open import Data.List.Base using (List; []; _∷_; _++_; foldl; map; concatMap; allFin)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Properties using (concatMap-++)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties as AllP
import Data.List.Membership.DecPropositional as DecMembership
open import Data.Maybe.Base using (just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _≡ᵇ_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Product.Properties using (≡-dec; ,-injective)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
import Data.String.Properties as StrP
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable using (Dec; yes; no; does; dec-true; dec-false)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Variations using (Universe; universes)
open import HEP.DSL.Dependence using (reaches; selects; sameHist)
open import HEP.Backend.StaticProofs using (MemHist)
open import HEP.Backend.Plan
open import HEP.Backend.PlanProofs
open import HEP.Category.Fold using (BinMoments)
open import HEP.Core.Reducer
open import HEP.Core.Program
open import HEP.Core.Elaborate using (elaborate)
open import HEP.Semantics.Core using (core-unreached; core-unselected)
open import HEP.MLIR.Sig
open import HEP.MLIR.Model
open import HEP.MLIR.LowerAnalysis
open import HEP.MLIR.Update using (module KernelCtx)
open import HEP.MLIR.Correct

open import Codegen.Correct ΣHEP V using (SetsCC; toS)
open import Syntax.Free.Universal ΣHEP SetsCC V using (⟦_⟧ₒ; module Interpret)
import Codegen.Correct ΣHEP V as CodegenCorrect
import Codegen.CSE ΣHEP eqHEP as CSE
open import Codegen.Functor ΣHEP using (emit)

open DecMembership (≡-dec ℕP._≟_ ℕP._≟_) using () renaming (_∈?_ to _∈²?_)
open DecMembership ℕP._≟_ using (_∈?_)

-- Every histogram has at least one bin.
NonEmptyAxes : ∀ {Γ} → Analysis Γ → Set
NonEmptyAxes a = All (λ s → nonEmpty (proj₂ s) ≡ true) (histSites (elaborate a))

private
  if-same : ∀ b {x y : ℚ} → x ≡ y → b ≡ true → (if b then x else 0ℚ) ≡ y
  if-same true p _ = p

  ≡ᵇ-refl : ∀ n → (n ≡ᵇ n) ≡ true
  ≡ᵇ-refl zero    = refl
  ≡ᵇ-refl (suc n) = ≡ᵇ-refl n

  ≡ᵇ-≢ : ∀ m n → m ≢ n → (m ≡ᵇ n) ≡ false
  ≡ᵇ-≢ zero    zero    d = ⊥-elim (d refl)
  ≡ᵇ-≢ zero    (suc n) d = refl
  ≡ᵇ-≢ (suc m) zero    d = refl
  ≡ᵇ-≢ (suc m) (suc n) d = ≡ᵇ-≢ m n (λ e → d (cong suc e))

  ≡ᵇ-sym : ∀ m n → (m ≡ᵇ n) ≡ (n ≡ᵇ m)
  ≡ᵇ-sym zero    zero    = refl
  ≡ᵇ-sym zero    (suc n) = refl
  ≡ᵇ-sym (suc m) zero    = refl
  ≡ᵇ-sym (suc m) (suc n) = ≡ᵇ-sym m n

  ∧-false : ∀ x → x ∧ false ≡ false
  ∧-false true  = refl
  ∧-false false = refl

  count-+ : ∀ m n → count (m Data.Nat.Base.+ n) ≡ count m + count n
  count-+ zero    n = sym (ℚP.+-identityˡ (count n))
  count-+ (suc m) n =
    trans (cong (1ℚ +_) (count-+ m n)) (sym (ℚP.+-assoc 1ℚ (count m) (count n)))

  momentAt-+ : ∀ k x y → momentAt k (Reducer._∙_ momentsR x y) ≡ momentAt k x + momentAt k y
  momentAt-+ zero                   x y = refl
  momentAt-+ (Fin.suc zero)           x y = refl
  momentAt-+ (Fin.suc (Fin.suc zero)) x y = refl

  momentAt-ε : ∀ k → momentAt k (Reducer.ε momentsR) ≡ 0ℚ
  momentAt-ε zero                   = refl
  momentAt-ε (Fin.suc zero)           = refl
  momentAt-ε (Fin.suc (Fin.suc zero)) = refl

  fieldAt-+ : ∀ f x y → fieldAt f (Reducer._∙_ countsR x y) ≡ fieldAt f x + fieldAt f y
  fieldAt-+ zero                               x y = count-+ (nPass x) (nPass y)
  fieldAt-+ (Fin.suc zero)                     x y = count-+ (nFail x) (nFail y)
  fieldAt-+ (Fin.suc (Fin.suc zero))           x y = refl
  fieldAt-+ (Fin.suc (Fin.suc (Fin.suc zero))) x y = refl

  fieldAt-ε : ∀ f → fieldAt f (Reducer.ε countsR) ≡ 0ℚ
  fieldAt-ε zero                               = refl
  fieldAt-ε (Fin.suc zero)                     = refl
  fieldAt-ε (Fin.suc (Fin.suc zero))           = refl
  fieldAt-ε (Fin.suc (Fin.suc (Fin.suc zero))) = refl

module _ (env : Env) {Γ : Schema} {event : ℕ → Event Γ} (st : Stores env event)
         (w : Width) (a : Analysis Γ) where
  open Interpret (gens env) using () renaming (⟦_⟧ to sem)
  open Stores st

  private
    p : Plan
    p = planOf a

    n : ℕ
    n = nCuts a

    vs : List ℕ
    vs = planVars p

    program : Program Γ
    program = elaborate a

    Ls : List (Fin (lanes w))
    Ls = allFin (lanes w)

    Out : Set
    Out = ⟦ OutObj p n ⟧ₒ

  -- The events that iterations `is` work on.
  events : List ℕ → List (Event Γ)
  events = concatMap (λ i → map (λ l → event (eventAt w i l)) Ls)

  -- The kernel: the body, iterated.
  loop : Out → List ℕ → Out
  loop = foldl (λ o i → sem (updateOf w a) (i , o))

  -- Copy nominal into the slots the loop leaves empty (`emitFinalize`).
  finalize : Out → Cell p n → ℚ
  finalize (h , c) (histCell ((v , j) , bk)) =
    if does ((toℕ v , toℕ j) ∈²? nominalCopies a) then h ((zero , j) , bk) else h ((v , j) , bk)
  finalize (h , c) (cutCell ((v , k) , f)) =
    if does (toℕ v ∈? cutCopies a) then c ((zero , k) , f) else c ((v , k) , f)

  --------------------------------------------------------------------------
  -- One iteration, then the loop
  --------------------------------------------------------------------------

  private
    emitted : Universe → Cell p n → List Emission → ℚ
    emitted u = total (neededBy a) u

    lanePart : Universe → Cell p n → ℕ → Fin (lanes w) → ℚ
    lanePart u c i l =
      emitted u c (run u (row (event (eventAt w i l))) (weight (event (eventAt w i l))) program)

    masked-root : ∀ u i c l → added env st w p n (neededBy a) program (rootCtx w u) i c l
                            ≡ lanePart u c i l
    masked-root u i c l =
      cong₂ (λ m x → if m then emitted u c (run u (row (event (eventAt w i l))) x program) else 0ℚ)
            (root-mask w) (trans (root-weight w) (storesWgt _))
      where
        root-mask : ∀ w′ {l′} → maskAt w′ (sem (KernelCtx.kMask (rootCtx w′ u)) i) l′ ≡ true
        root-mask one       = refl
        root-mask (batch B) = refl
        root-weight : ∀ w′ {l′} → numAt w′ (sem (KernelCtx.kWeight (rootCtx w′ u)) i) l′
                                  ≡ Env.wgtCol env (eventAt w′ i l′)
        root-weight one {zero} = refl
        root-weight (batch B)  = refl

    iteration : List Universe → Cell p n → ℕ → ℚ
    iteration us c i = Sum.reduce (λ u → Sum.reduce (lanePart u c i) Ls) us

    body-correct
      : ∀ us i (o : Out) c
      → read (sem (lowerUniverses w p n (neededBy a) program us) (i , o)) c
        ≡ read o c + iteration us c i
    body-correct []       i o c = sym (ℚP.+-identityʳ (read o c))
    body-correct (u ∷ us) i o c =
      trans (body-correct us i
               (sem (lowerProgram w p n (neededBy a) program (rootCtx w u)) (i , o)) c)
        (trans (cong (_+ iteration us c i)
                  (trans (lower-correct env st w p n (neededBy a) program (rootCtx w u) i o c)
                         (cong (read o c +_) (Sum.reduce-cong (masked-root u i c) Ls))))
               (ℚP.+-assoc (read o c) _ _))

  -- After the loop, each cell has gained the sum of what the program emits for
  -- all the events, in the universes where the cell is filled.
  loop-correct
    : ∀ is (o : Out) c
    → read (loop o is) c
      ≡ read o c + Sum.reduce (λ u → emitted u c (runStream u program (events is))) (universes vs)
  loop-correct is o c =
    trans (Sum.reduce-foldl (λ o′ i → sem (updateOf w a) (i , o′)) (λ o′ → read o′ c)
             (iteration (universes vs) c)
             (λ o′ i → body-correct (universes vs) i o′ c) is o)
      (cong (read o c +_)
        (trans (Sum.reduce-swap (λ i u → Sum.reduce (lanePart u c i) Ls) is (universes vs))
               (Sum.reduce-cong stream (universes vs))))
    where
      stream : ∀ u → Sum.reduce (λ i → Sum.reduce (lanePart u c i) Ls) is
                     ≡ emitted u c (runStream u program (events is))
      stream u = sym
        (trans (Sum.reduce-concatMap (contrib (neededBy a) u c)
                  (λ e → run u (row e) (weight e) program) (events is))
          (trans (Sum.reduce-concatMap (λ e → emitted u c (run u (row e) (weight e) program))
                    (λ i → map (λ l → event (eventAt w i l)) Ls) is)
                 (Sum.reduce-cong (λ i → Sum.reduce-map (λ e → emitted u c (run u (row e) (weight e) program))
                                  (λ l → event (eventAt w i l)) Ls) is)))

  -- The same holds of the SSA code that is printed: `agda-mlir` proves code
  -- generation and CSE preserve the meaning.
  printed-correct
    : ∀ (i : ℕ) (o : Out) (leaves : _)
    → toS leaves ≡ (i , o)
    → toS (CodegenCorrect.Correct.Sem (gens env) (CSE.cseC (emit (updateOf w a))) leaves)
      ≡ sem (updateOf w a) (i , o)
  printed-correct i o leaves q =
    trans (CSE.Correct.cse-correct V (gens env) (updateOf w a) leaves)
          (cong (sem (updateOf w a)) q)

  --------------------------------------------------------------------------
  -- The kernel and finalize together
  --------------------------------------------------------------------------

  private
    -- What the emissions of an analysis satisfy.
    Planned : String × Axis → Set
    Planned s = MemHist (proj₁ s) (planHists p) × nonEmpty (proj₂ s) ≡ true

    planned : NonEmptyAxes a → ∀ u es → All (OnFill Planned) (runStream u program es)
    planned ne u [] = []
    planned ne u (e ∷ es) =
      AllP.++⁺ (All.map (λ { {x} q → good x q }) (run-sites program u (row e) (weight e)))
               (planned ne u es)
      where
        good : ∀ x → OnFill (_∈ histSites program) x → OnFill Planned x
        good (emission moments s i y) m = sites-planned program m , All.lookup ne m
        good (emission counts _ _ _)  _ = tt

    -- Sums that agree emission by emission agree.
    cong-emissions : ∀ {f g : Emission → ℚ} {Q : Emission → Set}
                   → (∀ e → Q e → f e ≡ g e) → ∀ {es} → All Q es
                   → Sum.reduce f es ≡ Sum.reduce g es
    cong-emissions h []       = refl
    cong-emissions h (q ∷ qs) = cong₂ _+_ (h _ q) (cong-emissions h qs)

    -- Only the universe whose slot it is contributes to a cell.
    only : ∀ {u} → u ∈ universes vs → (g : Universe → ℚ)
         → (∀ u′ → u′ ∈ universes vs → findVarIdx u′ vs ≢ findVarIdx u vs → g u′ ≡ 0ℚ)
         → Sum.reduce g (universes vs) ≡ g u
    only u∈ g other =
      Sum.reduce-only g (universes-unique (variations-unique a)) u∈
        (λ u′ u′∈ d → other u′ u′∈ (λ e → d (slot-injective u′∈ u∈ e)))

    nominal∈ : nothing ∈ universes vs
    nominal∈ = Data.List.Relation.Unary.Any.here refl
      where import Data.List.Relation.Unary.Any

  -- What every cell of `o` holds once the events `es` have been added to
  -- zeroed buffers.
  Filled : Out → List (Event Γ) → Set
  Filled o es = ∀ c → read o c
    ≡ Sum.reduce (λ u → emitted u c (runStream u program es)) (universes vs)

  loop-filled : ∀ (o₀ : Out) → (∀ c → read o₀ c ≡ 0ℚ) → ∀ is → Filled (loop o₀ is) (events is)
  loop-filled o₀ zeroed is c =
    trans (loop-correct is o₀ c)
      (trans (cong (_+ _) (zeroed c)) (ℚP.+-identityˡ _))

  -- `finalize` on any buffers that hold the events `es`, however they were
  -- filled.
  module _ (nonempty : NonEmptyAxes a) (o : Out) (es : List (Event Γ))
           (filled : Filled o es) where

    ------------------------------------------------------------------------
    -- Histograms
    ------------------------------------------------------------------------

    module _ {path ax} (h∈ : (path , ax) ∈ planHists p)
             (j : Fin (nHistSlots p)) (at-j : toℕ j ≡ findHistIdx path (planHists p))
             (b : Fin (nBinSlots p)) (k : Fin 3) where
      private
        member : MemHist path (planHists p)
        member = Data.List.Relation.Unary.Any.map (cong proj₁) h∈
          where import Data.List.Relation.Unary.Any

        cell : Fin (nVarSlots p) → Cell p n
        cell v = histCell ((v , j) , (b , k))

        bins : Universe → BinMoments ℚ
        bins u = histState path (toℕ b) (runStream u program es)

        need : Universe → Bool
        need u = neededBy a moments (path , ax) u

        need-path : ∀ ax′ u → neededBy a moments (path , ax′) u ≡ need u
        need-path ax′ nothing  = refl
        need-path ax′ (just v) = refl

        -- One emission, at the cell of this histogram in universe `u`.
        one-emission
          : ∀ u v → toℕ v ≡ findVarIdx u vs → ∀ e → OnFill Planned e
          → contrib (neededBy a) u (cell v) e
            ≡ (if need u then momentAt k (pickHist path (toℕ b) e) else 0ℚ)
        one-emission u v at-v (emission counts _ _ _) _ = sym (zero-if (need u))
          where
            zero-if : ∀ x → (if x then momentAt k (Reducer.ε momentsR) else 0ℚ) ≡ 0ℚ
            zero-if true  = momentAt-ε k
            zero-if false = refl
        one-emission u v at-v (emission moments (q , ax′) i x) (q∈ , ne)
          rewrite ne | at-v | ≡ᵇ-refl (findVarIdx u vs) | at-j
          = split (q StrP.≟ path)
          where
            idx = findHistIdx path (planHists p)

            picked : Bool → ℚ
            picked s = if need u
                       then momentAt k (if s ∧ (i ≡ᵇ toℕ b) then x else Reducer.ε momentsR)
                       else 0ℚ

            -- The emission is of this histogram, or of one in another slot.
            split : Dec (q ≡ path)
                  → (if neededBy a moments (q , ax′) u
                          ∧ (idx ≡ᵇ findHistIdx q (planHists p)) ∧ (toℕ b ≡ᵇ i)
                     then momentAt k x else 0ℚ)
                    ≡ picked (sameHist q path)
            split (yes refl) =
              trans (cong₂ (λ d s → if d ∧ s ∧ (toℕ b ≡ᵇ i) then momentAt k x else 0ℚ)
                           (need-path ax′ u) (≡ᵇ-refl idx))
                (trans (cong (λ e → if need u ∧ e then momentAt k x else 0ℚ)
                             (≡ᵇ-sym (toℕ b) i))
                  (trans (hit (need u) (i ≡ᵇ toℕ b))
                         (cong picked (sym (dec-true (q StrP.≟ q) refl)))))
              where
                hit : ∀ d e → (if d ∧ e then momentAt k x else 0ℚ)
                              ≡ (if d then momentAt k (if e then x else Reducer.ε momentsR) else 0ℚ)
                hit false e     = refl
                hit true  true  = refl
                hit true  false = sym (momentAt-ε k)
            split (no q≢path) =
              trans (cong (λ s → if neededBy a moments (q , ax′) u ∧ s ∧ (toℕ b ≡ᵇ i)
                                 then momentAt k x else 0ℚ)
                          (≡ᵇ-≢ _ _ (λ e → q≢path (sym (histIdx-injective member q∈ e)))))
                (trans (cong (λ z → if z then momentAt k x else 0ℚ)
                             (∧-false (neededBy a moments (q , ax′) u)))
                  (trans (sym (zero-if (need u)))
                         (cong picked (sym (dec-false (q StrP.≟ path) q≢path)))))
              where
                zero-if : ∀ d → (if d then momentAt k (Reducer.ε momentsR) else 0ℚ) ≡ 0ℚ
                zero-if true  = momentAt-ε k
                zero-if false = refl

        one-universe
          : ∀ u v → toℕ v ≡ findVarIdx u vs
          → emitted u (cell v) (runStream u program es)
            ≡ (if need u then momentAt k (bins u) else 0ℚ)
        one-universe u v at-v =
          trans (cong-emissions (one-emission u v at-v) (planned nonempty u es))
                (gathered (need u))
          where
            gathered : ∀ d
              → Sum.reduce (λ e → if d then momentAt k (pickHist path (toℕ b) e) else 0ℚ)
                  (runStream u program es)
                ≡ (if d then momentAt k (bins u) else 0ℚ)
            gathered false = Sum.reduce-zero (λ _ → refl) (runStream u program es)
            gathered true  =
              sym (Moments.reduce-hom _+_ 0ℚ (momentAt k) (momentAt-ε k) (momentAt-+ k)
                     (pickHist path (toℕ b)) (runStream u program es))

        -- The loop's value in the slot of universe `u`.
        looped
          : ∀ u → u ∈ universes vs → ∀ v → toℕ v ≡ findVarIdx u vs
          → read o (cell v) ≡ (if need u then momentAt k (bins u) else 0ℚ)
        looped u u∈ v at-v =
          trans (filled (cell v))
            (trans (only u∈ (λ u′ → emitted u′ (cell v) (runStream u′ program es)) elsewhere)
                   (one-universe u v at-v))
          where
            elsewhere : ∀ u′ → u′ ∈ universes vs → findVarIdx u′ vs ≢ findVarIdx u vs
                      → emitted u′ (cell v) (runStream u′ program es) ≡ 0ℚ
            elsewhere u′ _ d =
              Sum.reduce-zero zero-at (runStream u′ program es)
              where
                zero-at : ∀ e → contrib (neededBy a) u′ (cell v) e ≡ 0ℚ
                zero-at (emission counts _ _ _) = refl
                zero-at (emission moments (q , ax′) i x)
                  rewrite at-v | ≡ᵇ-≢ (findVarIdx u vs) (findVarIdx u′ vs) (λ e → d (sym e))
                        | ∧-false (nonEmpty ax′)
                        | ∧-false (neededBy a moments (q , ax′) u′) = refl

        -- Is the slot one that finalize fills?
        copied : ∀ u → u ∈ universes vs → need u ≡ false
               → (findVarIdx u vs , findHistIdx path (planHists p)) ∈ nominalCopies a
        copied (just x) u∈ q = nominalCopies-complete a (∈-universes u∈) h∈ q

        not-copied : ∀ u → u ∈ universes vs → need u ≡ true
                   → (findVarIdx u vs , findHistIdx path (planHists p)) ∈ nominalCopies a
                   → Data.Empty.⊥
        not-copied u u∈ q m with nominalCopies-sound a m
        ... | y , (q′ , ax′) , y∈ , h′∈ , miss , same
          with ,-injective same
        ... | at-v , at-h
          with slot-injective {u = u} {u′ = just y} u∈ (just∈ y∈) at-v
             | histIdx-injective {k = path} {j = q′} member
                 (Data.List.Relation.Unary.Any.map (cong proj₁) h′∈) at-h
          where
            import Data.List.Relation.Unary.Any
            just∈ : ∀ {y} → y ∈ vs → just y ∈ universes vs
            just∈ y∈ = Data.List.Relation.Unary.Any.there (∈-map⁺ just y∈)
              where open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
        ... | refl | refl with trans (sym q) miss
        ... | ()

      final-hist
        : ∀ u → u ∈ universes vs → ∀ v → toℕ v ≡ findVarIdx u vs
        → finalize o (cell v) ≡ momentAt k (bins u)
      final-hist u u∈ v at-v =
        choose ((toℕ v , toℕ j) ∈²? nominalCopies a) (need u) refl
        where
          here-slot : (toℕ v , toℕ j) ≡ (findVarIdx u vs , findHistIdx path (planHists p))
          here-slot = cong₂ _,_ at-v at-j

          choose : ∀ (d : Dec ((toℕ v , toℕ j) ∈ nominalCopies a)) x → need u ≡ x
                 → (if does d then proj₁ o ((zero , j) , (b , k))
                    else proj₁ o ((v , j) , (b , k)))
                   ≡ momentAt k (bins u)
          choose (yes m) true q =
            ⊥-elim (not-copied u u∈ q (subst (_∈ nominalCopies a) here-slot m))
          choose (no ¬m) false q =
            ⊥-elim (¬m (subst (_∈ nominalCopies a) (sym here-slot) (copied u u∈ q)))
          choose (no _) true q =
            trans (looped u u∈ v at-v)
                  (cong (λ x → if x then momentAt k (bins u) else 0ℚ) q)
          choose (yes _) false q =
            trans (looped nothing nominal∈ zero refl)
                  (cong (momentAt k) (sym (unreached u q)))
            where
              unreached : ∀ u′ → need u′ ≡ false → bins u′ ≡ bins nothing
              unreached (just x) miss =
                core-unreached a x path miss (toℕ b) es

    ------------------------------------------------------------------------
    -- Cutflow
    ------------------------------------------------------------------------

    module _ (j : Fin n) (f : Fin 4) where
      private
        cell : Fin (nVarSlots p) → Cell p n
        cell v = cutCell ((v , j) , f)

        line : Universe → Counts
        line u = cutState (toℕ j) (runStream u program es)

        need : Universe → Bool
        need u = neededBy a counts 0 u

        need-row : ∀ r u → neededBy a counts r u ≡ need u
        need-row r nothing  = refl
        need-row r (just v) = refl

        one-emission
          : ∀ u v → toℕ v ≡ findVarIdx u vs → ∀ e
          → contrib (neededBy a) u (cell v) e
            ≡ (if need u then fieldAt f (pickCut (toℕ j) e) else 0ℚ)
        one-emission u v at-v (emission moments _ _ _) = sym (zero-if (need u))
          where
            zero-if : ∀ x → (if x then fieldAt f (Reducer.ε countsR) else 0ℚ) ≡ 0ℚ
            zero-if true  = fieldAt-ε f
            zero-if false = refl
        one-emission u v at-v (emission counts r i x)
          rewrite need-row r u | at-v | ≡ᵇ-refl (findVarIdx u vs) | ≡ᵇ-sym (toℕ j) r
          = body (need u) (r ≡ᵇ toℕ j)
          where
            body : ∀ d e → (if d ∧ e then fieldAt f x else 0ℚ)
                           ≡ (if d then fieldAt f (if e then x else Reducer.ε countsR) else 0ℚ)
            body false e     = refl
            body true  true  = refl
            body true  false = sym (fieldAt-ε f)

        one-universe
          : ∀ u v → toℕ v ≡ findVarIdx u vs
          → emitted u (cell v) (runStream u program es)
            ≡ (if need u then fieldAt f (line u) else 0ℚ)
        one-universe u v at-v =
          trans (Sum.reduce-cong (one-emission u v at-v) (runStream u program es))
                (gathered (need u))
          where
            gathered : ∀ d
              → Sum.reduce (λ e → if d then fieldAt f (pickCut (toℕ j) e) else 0ℚ)
                  (runStream u program es)
                ≡ (if d then fieldAt f (line u) else 0ℚ)
            gathered false = Sum.reduce-zero (λ _ → refl) (runStream u program es)
            gathered true  =
              sym (Cuts.reduce-hom _+_ 0ℚ (fieldAt f) (fieldAt-ε f) (fieldAt-+ f)
                     (pickCut (toℕ j)) (runStream u program es))

        looped
          : ∀ u → u ∈ universes vs → ∀ v → toℕ v ≡ findVarIdx u vs
          → read o (cell v) ≡ (if need u then fieldAt f (line u) else 0ℚ)
        looped u u∈ v at-v =
          trans (filled (cell v))
            (trans (only u∈ (λ u′ → emitted u′ (cell v) (runStream u′ program es)) elsewhere)
                   (one-universe u v at-v))
          where
            elsewhere : ∀ u′ → u′ ∈ universes vs → findVarIdx u′ vs ≢ findVarIdx u vs
                      → emitted u′ (cell v) (runStream u′ program es) ≡ 0ℚ
            elsewhere u′ _ d =
              Sum.reduce-zero zero-at (runStream u′ program es)
              where
                zero-at : ∀ e → contrib (neededBy a) u′ (cell v) e ≡ 0ℚ
                zero-at (emission moments _ _ _) = refl
                zero-at (emission counts r i x)
                  rewrite at-v | ≡ᵇ-≢ (findVarIdx u vs) (findVarIdx u′ vs) (λ e → d (sym e))
                        | ∧-false (neededBy a counts r u′) = refl

        copied : ∀ u → u ∈ universes vs → need u ≡ false → findVarIdx u vs ∈ cutCopies a
        copied (just x) u∈ q = cutCopies-complete a (∈-universes u∈) q

        not-copied : ∀ u → u ∈ universes vs → need u ≡ true
                   → findVarIdx u vs ∈ cutCopies a → Data.Empty.⊥
        not-copied u u∈ q m with cutCopies-sound a m
        ... | y , y∈ , miss , at-v with slot-injective {u = u} {u′ = just y} u∈ (just∈ y∈) at-v
          where
            just∈ : ∀ {y} → y ∈ vs → just y ∈ universes vs
            just∈ y∈ = Data.List.Relation.Unary.Any.there (∈-map⁺ just y∈)
              where
                import Data.List.Relation.Unary.Any
                open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
        ... | refl with trans (sym q) miss
        ... | ()

      final-cut
        : ∀ u → u ∈ universes vs → ∀ v → toℕ v ≡ findVarIdx u vs
        → finalize o (cell v) ≡ fieldAt f (line u)
      final-cut u u∈ v at-v = choose (toℕ v ∈? cutCopies a) (need u) refl
        where
          choose : ∀ (d : Dec (toℕ v ∈ cutCopies a)) x → need u ≡ x
                 → (if does d then proj₂ o ((zero , j) , f)
                    else proj₂ o ((v , j) , f))
                   ≡ fieldAt f (line u)
          choose (yes m) true q =
            ⊥-elim (not-copied u u∈ q (subst (_∈ cutCopies a) at-v m))
          choose (no ¬m) false q =
            ⊥-elim (¬m (subst (_∈ cutCopies a) (sym at-v) (copied u u∈ q)))
          choose (no _) true q =
            trans (looped u u∈ v at-v)
                  (cong (λ x → if x then fieldAt f (line u) else 0ℚ) q)
          choose (yes _) false q =
            trans (looped nothing nominal∈ zero refl)
                  (cong (fieldAt f) (sym (unselected u q)))
            where
              unselected : ∀ u′ → need u′ ≡ false → line u′ ≡ line nothing
              unselected (just x) miss = core-unselected a x miss (toℕ j) es

  --------------------------------------------------------------------------
  -- One loop over zeroed buffers
  --------------------------------------------------------------------------

  module _ (nonempty : NonEmptyAxes a) (o₀ : Out) (zeroed : ∀ c → read o₀ c ≡ 0ℚ)
           (is : List ℕ) where

    module _ {path ax} (h∈ : (path , ax) ∈ planHists p)
             (j : Fin (nHistSlots p)) (at-j : toℕ j ≡ findHistIdx path (planHists p))
             (b : Fin (nBinSlots p)) (k : Fin 3) where

      kernel-hist
        : ∀ u → u ∈ universes vs → ∀ v → toℕ v ≡ findVarIdx u vs
        → finalize (loop o₀ is) (histCell ((v , j) , (b , k)))
          ≡ momentAt k (histState path (toℕ b) (runStream u program (events is)))
      kernel-hist =
        final-hist nonempty (loop o₀ is) (events is) (loop-filled o₀ zeroed is) h∈ j at-j b k

    module _ (j : Fin n) (f : Fin 4) where

      kernel-cut
        : ∀ u → u ∈ universes vs → ∀ v → toℕ v ≡ findVarIdx u vs
        → finalize (loop o₀ is) (cutCell ((v , j) , f))
          ≡ fieldAt f (cutState (toℕ j) (runStream u program (events is)))
      kernel-cut =
        final-cut nonempty (loop o₀ is) (events is) (loop-filled o₀ zeroed is) j f

------------------------------------------------------------------------
-- Two kernels on the same buffers
------------------------------------------------------------------------

-- A harness runs the kernel of one width over part of the events and that of
-- another, say the scalar one, over the rest. The buffers then hold all of them.
module _ (env : Env) {Γ : Schema} {event : ℕ → Event Γ} (st : Stores env event)
         (a : Analysis Γ) (w w′ : Width) where

  loop-split
    : ∀ o₀ → (∀ c → read o₀ c ≡ 0ℚ) → ∀ is is′
    → Filled env st w a (loop env st w′ a (loop env st w a o₀ is) is′)
             (events env st w a is ++ events env st w′ a is′)
  loop-split o₀ zeroed is is′ c =
    trans (loop-correct env st w′ a is′ (loop env st w a o₀ is) c)
      (trans (cong (_+ _) (loop-filled env st w a o₀ zeroed is c))
        (trans (sym (Sum.reduce-∙ (at es) (at es′) (universes (planVars (planOf a)))))
               (Sum.reduce-cong joined (universes (planVars (planOf a))))))
    where
      es  = events env st w a is
      es′ = events env st w′ a is′

      at : List (Event Γ) → Universe → ℚ
      at xs u = total (neededBy a) u c (runStream u (elaborate a) xs)

      joined : ∀ u → at es u + at es′ u ≡ at (es ++ es′) u
      joined u =
        sym (trans (cong (total (neededBy a) u c)
                     (concatMap-++ (λ e → run u (row e) (weight e) (elaborate a)) es es′))
              (Sum.reduce-++ (contrib (neededBy a) u c)
                             (runStream u (elaborate a) es) (runStream u (elaborate a) es′)))

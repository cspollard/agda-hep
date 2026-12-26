{-# OPTIONS --without-K --safe #-}

-- Proof of `HEP.MLIR.Trial.Statement.Correct` for `HEP.MLIR.Trial.Lower`.
--
-- Parameterized over an abstract layout `(z, allSlots, V₀)` in `WalkFor` so
-- Agda never unfolds `Layout.slots` during the structural induction; the final
-- `update-correct` instantiates `WalkFor` once with `Kernel.sizes`,
-- `Kernel.allSlots`, `layout-placed`, and `layout-out`.
module HEP.MLIR.Trial.Correct where

open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.List.Base
  using (List; []; _∷_; [_]; _++_; map; concatMap; foldl; length; upTo; zip; applyUpTo)
import Data.List.Properties as LP
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _<_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃)
open import Data.Rational.Base using (ℚ) renaming (_+_ to _+ℚ_; _*_ to _*ℚ_)
open import Data.String.Base using (String)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Vec.Base using () renaming (lookup to lookupV)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)

open import Syntax.Ty using (Obj; f64; ‵_; scalar) renaming (_×_ to _×ₒ_)
open import HEP.DSL.Types hiding (objects)
open import HEP.DSL.Analysis using (Analysis; empty; _∥_; module FreeAnalyses)
import HEP.DSL.Arrow
open import HEP.DSL.Expr using (Exprs)
open import HEP.DSL.Generators
open import HEP.DSL.Output using (Outputˢ; Written; sums; keeps; cells; asWritten)
open import HEP.DSL.Point using (Point; nominal)
open import HEP.DSL.Variations using (universes)
open import HEP.Backend.Accumulation using (Kindᵒ; binsᵏ; rowᵏ; foldᵏ; kindᵒ; sameKind; Way; direct; carried; paired; way)
open import HEP.Backend.Plan using (planOf; planVars; nVarSlots)
import HEP.Core.Ragged
open HEP.Core.Ragged using () renaming (range to rangeʳ)
open import HEP.Semantics.Arrow using (arrow-reads)
open import HEP.Semantics.Bounded using (Binned)
import HEP.Semantics.Expr
open HEP.Semantics.Expr using (evalExpr; evalExprs)
open import HEP.Semantics.Meaning
  using (meaning; meaning-none; meaning-∥; meaning-leaf; meaning-within
        ; meaning-keep; meaning-weigh; meaning-arr; meaning-each; meaning-bind)
open import HEP.Semantics.Output using (Record; keptʳ; at)
import HEP.Semantics.Reads
open import HEP.Semantics.Run using (of)
open import HEP.Semantics.Specification using (meaningEvent)
open import HEP.Semantics.Written using (output; size)
open import HEP.MLIR.Input using (Holds; stores; holdsWgt)
open import HEP.MLIR.Model using (Env; V; tupVal)
import HEP.MLIR.Sig
open HEP.MLIR.Sig using (F64; I1; IDX; TupObj; mulF; constB; loadWeight)
open import HEP.MLIR.Trial.Sig using (Op; _⇒_; _∘_; ⟨_,_⟩; !; π₁; π₂)
open import Codegen.Correct Op V using (SetsCC)
open import Syntax.Free.Universal Op SetsCC V using (⟦_⟧ₒ)
open import HEP.MLIR.Trial.Model using (sem) renaming (at to cell)
open import HEP.MLIR.Trial.Lower
open import HEP.MLIR.Trial.Scopes
  using (Reading; columns-reading; under-reading; binding-reading; object-reading
        ; moved-reading; range-objects; expr-correct; exprs-correct)
open import HEP.MLIR.Trial.Statement
  using (keptBy; PairedForm; LeafAt; hereˡ; leftˡ; rightˡ; underˡ
        ; Distinct; Checked; Correct)
open import HEP.MLIR.Trial.LayoutProps
  using (Disjoint; slotOutSize; capOf; Placed; OutLayout; inOuts; selfDisj; diffDisj; layout-placed; layout-out)
open import HEP.MLIR.Trial.CorrectHelpers
  using (∈-allSlots-computed; distinct-computed; bins-fold-place; slot-how
        ; keptBy-atMost; keptBy-once; find-key-≡; find-none-≢; keptBy-mismatch; alive-false)
open import HEP.MLIR.Trial.CorrectState
open import HEP.MLIR.Trial.CorrectPaired

open FreeAnalyses using (leaf; act)
open Scope using (coll; event)
open Slot
open Sizes

------------------------------------------------------------------------
-- Abstract-layout traversal & pass proofs
------------------------------------------------------------------------

module WalkFor {Γ₀} (a₀ : Analysis Γ₀) (env : Env) (θ : ℕ → ℚ)
               (z : Sizes) (allSlots : List Slot) (V₀ : ℕ)
               (pPl : Placed a₀ z allSlots)
               (inO : ∀ {o v} → o ∈ allSlots → v < V₀ → from o + v * span o + slotOutSize o ≤ outs z)
               (selfD : ∀ {o} → o ∈ allSlots → ∀ {v₁ v₂} → v₁ < V₀ → v₂ < V₀ → v₁ ≢ v₂
                      → Disjoint (from o + v₁ * span o) (slotOutSize o) (from o + v₂ * span o) (slotOutSize o))
               (diffD : ∀ {o₁ o₂} → o₁ ∈ allSlots → o₂ ∈ allSlots → o₁ ≢ o₂ → ∀ {v₁ v₂} → v₁ < V₀ → v₂ < V₀
                      → Disjoint (from o₁ + v₁ * span o₁) (slotOutSize o₁) (from o₂ + v₂ * span o₂) (slotOutSize o₂))
               (binned : ∀ {o} → o ∈ allSlots → Binned (cells (what o)))
               (pairedOk : ∀ {o} → o ∈ allSlots → how o ≡ paired → PairedForm (what o))
               (howEq : ∀ {o} → o ∈ allSlots → how o ≡ way (kind o) (path o) (size (cells (what o))) a₀)
               (djAll : Distinct allSlots)
               (leavesOk : ∀ {Δ q ys} (l : String) (o : Outputˢ ys) (es : Exprs Δ ys)
                         → LeafAt "" q (observeᵍ l o es) a₀
                         → ∃ λ s → s ∈ allSlots
                                 × kind s ≡ kindᵒ o
                                 × place s ≡ (if sameKind (kindᵒ o) rowᵏ then q else "")
                                 × label s ≡ (if sameKind (kindᵒ o) rowᵏ then l else joinPath q l)
                                 × ∃ λ (e : ys ≡ fields s) → subst Written e (asWritten o) ≡ what s)
               (bfPlace : ∀ {o} → o ∈ allSlots → kind o ≡ binsᵏ ⊎ kind o ≡ foldᵏ → place o ≡ "")
               (onceBound : ∀ {o} → o ∈ allSlots → how o ≡ direct → ∀ u e → length (concatMap (keptBy o) (meaningEvent u a₀ e)) ≤ 1)
               (pairCap : ∀ {o} → o ∈ allSlots → ∀ u e → length (concatMap (keptBy o) (meaningEvent u a₀ e)) ≤ capOf a₀ o)
               where

  open StateFor a₀ env θ z allSlots V₀ pPl inO diffD binned pairedOk howEq
  open PairedFor a₀ env θ z allSlots V₀ pPl inO diffD binned pairedOk howEq

  module PointWalk (u : Point) (v : ℕ) (v<V : v < V₀) (live : List Slot)
                   (sub : ∀ {s} → s ∈ live → s ∈ allSlots) (dj : Distinct live)
                   (out₀ : Fin NO → ℚ) where

    open AtPt u v v<V live sub dj out₀
    open PairedAtPt u v v<V live sub dj out₀

    private
      if-false : ∀ {A : Set} {b : Bool} (t e : A) → b ≡ false → (if b then t else e) ≡ e
      if-false _ _ refl = refl

      if-true : ∀ {A : Set} {b : Bool} (t e : A) → b ≡ true → (if b then t else e) ≡ t
      if-true _ _ refl = refl

    -- `walk` with condition `false` is the identity on state.
    walk-false : ∀ {Δ I q} (σ : Scope Δ I) (c : I ⇒ I1) (w : I ⇒ F64) (b : Analysis Δ)
                   (x : ⟦ I ⟧ₒ) (st : ⟦ St ⟧ₒ)
               → ⟪ c ⟫ x ≡ false
               → ⟪ AtPoint.walk z u v live q σ c w b ⟫ (x , st) ≡ st
    walk-false {q = q} σ c w b x st cf with AtPoint.alive z u v live q b
    ... | false = refl
    walk-false {q = q} σ c w empty x st cf | true = refl
    walk-false {q = q} σ c w (b₁ ∥ b₂) x st cf | true =
      trans (cong (λ s′ → ⟪ AtPoint.walk z u v live q σ c w b₂ ⟫ (x , s′)) (walk-false σ c w b₁ x st cf))
            (walk-false σ c w b₂ x st cf)
    walk-false {q = q} σ c w (leaf (observeᵍ l o′ es)) x st cf | true with AtPoint.slotˡ z u v live q o′ l
    ... | nothing = refl
    ... | just o  = keep-false o (how o) refl (⟪ exprs u σ es ⟫ x)
      where
        keep-false : ∀ (o : Slot) (wy : Way) → how o ≡ wy → ∀ y
                   → ⟪ AtPoint.keep z u v live (asWritten o′) o (c ∘ π₁ ∘ π₁) (w ∘ π₁ ∘ π₁) (π₂ ∘ π₁) π₂ ⟫ ((x , y) , st) ≡ st
        keep-false (record { how = direct })  direct  _ y =
          cong (λ o′′ → (stCar st , stCnt st) , (o′′ , (stPC st , stPW st))) (if-false _ (stOut st) cf)
        keep-false (record { how = carried }) carried _ y =
          cong (λ c′′ → (c′′ , stCnt st) , (stOut st , (stPC st , stPW st))) (if-false _ (stCar st) cf)
        keep-false o′′@(record { how = paired }) paired _ y = goW (asWritten o′)
          where
            goW : ∀ (W : Written _)
                → ⟪ AtPoint.keep z u v live W o′′ (c ∘ π₁ ∘ π₁) (w ∘ π₁ ∘ π₁) (π₂ ∘ π₁) π₂ ⟫ ((x , y) , st) ≡ st
            goW (record { sums = _ ∷ [] })        = if-false _ st cf
            goW (record { sums = _ ∷ _ ∷ [] })    = if-false _ st cf
            goW (record { sums = [] })            = refl
            goW (record { sums = _ ∷ _ ∷ _ ∷ _ }) = refl
        keep-false (record { how = direct })  carried () _
        keep-false (record { how = direct })  paired  () _
        keep-false (record { how = carried }) direct  () _
        keep-false (record { how = carried }) paired  () _
        keep-false (record { how = paired })  direct  () _
        keep-false (record { how = paired })  carried () _
    walk-false {q = q} σ c w (act (withinᵍ s) b) x st cf | true = walk-false σ c w b x st cf
    walk-false {q = q} σ c w (act (keepᵍ e) b)   x st cf | true = walk-false (σ under π₁) π₂ (w ∘ π₁) b _ st (cong (_∧ _) cf)
    walk-false {q = q} σ c w (act (weighᵍ _ e) b) x st cf | true = walk-false (σ under π₁) (c ∘ π₁) π₂ b _ st cf
    walk-false {q = q} σ c w (act (bindᵍ es) b)   x st cf | true = walk-false (binding _ π₂ (σ under π₁)) (c ∘ π₁) (w ∘ π₁) b _ st cf
    walk-false {q = q} σ c w (act (arrᵍ f) b)     x st cf | true = walk-false _ (c ∘ π₁) (w ∘ π₁) b _ st cf
    walk-false {q = q} σ c w (act (eachᵍ r es) b) x st cf | true = if-false _ st cf

    -- Structural induction on `b : Analysis Δ`.
    walk-ok : ∀ {Δ I} (p : List String) (σ : Scope Δ I) (c : I ⇒ I1) (w : I ⇒ F64)
                (b : Analysis Δ) (x : ⟦ I ⟧ₒ) (ρ : Row Δ) (st : ⟦ St ⟧ₒ) (rs : List Record)
            → (∀ {Δ′ r} {l : Leaf Δ′} → LeafAt (at p) r l b → LeafAt "" r l a₀)
            → Reading env θ σ x ρ
            → ⟪ c ⟫ x ≡ true
            → (∀ {o} → o ∈ live → budget o (rs ++ meaning u b (p , ⟪ w ⟫ x) ρ))
            → StateOK st rs
            → StateOK (⟪ AtPoint.walk z u v live (at p) σ c w b ⟫ (x , st)) (rs ++ meaning u b (p , ⟪ w ⟫ x) ρ)
    walk-ok p σ c w b x ρ st rs inA R ct bud S with AtPoint.alive z u v live (at p) b in eAl
    ... | false =
      stateOK-cong
        (λ {o} m → sym (trans (LP.concatMap-++ (keptBy o) rs (meaning u b (p , ⟪ w ⟫ x) ρ))
                              (trans (cong (slotVec o rs ++_) (alive-false a₀ {z = z} {u = u} {v = v} {live = live} b p eAl (λ {o′} m′ k → bfPlace (sub m′) k) m (⟪ w ⟫ x) ρ))
                                     (LP.++-identityʳ (slotVec o rs)))))
        S
    walk-ok p σ c w empty x ρ st rs _ _ _ _ S | true =
      subst (λ mm → StateOK st (rs ++ mm)) (sym (meaning-none u (p , ⟪ w ⟫ x) ρ))
            (subst (StateOK st) (sym (LP.++-identityʳ rs)) S)
    walk-ok p σ c w (b₁ ∥ b₂) x ρ st rs inA R ct bud S | true =
      let m₁ = meaning u b₁ (p , ⟪ w ⟫ x) ρ
          m₂ = meaning u b₂ (p , ⟪ w ⟫ x) ρ
          eqM = trans (cong (rs ++_) (meaning-∥ u b₁ b₂ (p , ⟪ w ⟫ x) ρ)) (sym (LP.++-assoc rs m₁ m₂))
          bud₁ = λ {o} m → budget-left {o} {rs ++ m₁} {m₂} (subst (budget o) eqM (bud m))
          st₁ = ⟪ AtPoint.walk z u v live (at p) σ c w b₁ ⟫ (x , st)
          S₁ = walk-ok p σ c w b₁ x ρ st rs (λ lf → inA (leftˡ lf)) R ct bud₁ S
          S₂ = walk-ok p σ c w b₂ x ρ st₁ (rs ++ m₁) (λ lf → inA (rightˡ lf)) R ct (λ {o} m → subst (budget o) eqM (bud m)) S₁
      in subst (StateOK (⟪ AtPoint.walk z u v live (at p) σ c w b₂ ⟫ (x , st₁))) (sym eqM) S₂
    walk-ok p σ c w (leaf (observeᵍ l o′ es)) x ρ st rs inA R ct bud S | true with AtPoint.slotˡ z u v live (at p) o′ l in eq
    ... | nothing =
      let r = keptʳ p l o′ (evalExprs u ρ es) (⟪ w ⟫ x)
          eqM = meaning-leaf u (observeᵍ l o′ es) (p , ⟪ w ⟫ x) ρ
          fNone = find-none-≢ a₀ {z} {u} {v} {live} eq
      in stateOK-cong
           (λ {o} m → sym (trans (LP.concatMap-++ (keptBy o) rs (meaning u (leaf (observeᵍ l o′ es)) (p , ⟪ w ⟫ x) ρ))
                                 (trans (cong (slotVec o rs ++_)
                                               (trans (cong (concatMap (keptBy o)) eqM)
                                                      (trans (concatMap-single (keptBy o) r)
                                                             (keptBy-mismatch a₀ o p l o′ (evalExprs u ρ es) (⟪ w ⟫ x) (fNone m) (λ k → bfPlace (sub m) k)))))
                                        (LP.++-identityʳ (slotVec o rs)))))
           S
    ... | just o =
      subst (StateOK (⟪ AtPoint.keep z u v live (asWritten o′) o (c ∘ π₁ ∘ π₁) (w ∘ π₁ ∘ π₁) (π₂ ∘ π₁) π₂ ⟫ ((x , ⟪ exprs u σ es ⟫ x) , st))) (sym (cong (rs ++_) eqM))
        (keep-ok o′ o eYs′ eqW (c ∘ π₁ ∘ π₁) (w ∘ π₁ ∘ π₁) (π₂ ∘ π₁) π₂
                 ((x , ⟪ exprs u σ es ⟫ x) , st) rs r m ct match mis
                 (subst (λ mm → budget o (rs ++ mm)) eqM (bud m))
                 (λ {o″} m″ → budget-left {o″} {rs} {[ r ]} (subst (λ mm → budget o″ (rs ++ mm)) eqM (bud m″)))
                 S)
      where
        r = keptʳ p l o′ (evalExprs u ρ es) (⟪ w ⟫ x)
        eqM : meaning u (leaf (observeᵍ l o′ es)) (p , ⟪ w ⟫ x) ρ ≡ [ r ]
        eqM = meaning-leaf u (observeᵍ l o′ es) (p , ⟪ w ⟫ x) ρ
        pairK = find-key-≡ a₀ {z} {u} {v} {live} eq
        m  = proj₁ pairK ; ke = proj₂ pairK
        lf = leavesOk l o′ es (inA hereˡ)
        s  = proj₁ lf ; sIn = proj₁ (proj₂ lf)
        sk = proj₁ (proj₂ (proj₂ lf)) ; sp = proj₁ (proj₂ (proj₂ (proj₂ lf)))
        sl = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ lf))))
        eYs = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ lf)))))
        eW  = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ lf)))))
        s≡o : s ≡ o
        s≡o = distinct-≡ djAll sIn (sub m) (trans (cong₂ _,_ sk (cong₂ _,_ sp sl)) (sym ke))
        eYs′ : _ ≡ fields o
        eYs′ = subst (λ t → _ ≡ fields t) s≡o eYs
        eqW : subst Written eYs′ (asWritten o′) ≡ what o
        eqW = aux s≡o eYs eW
          where
            aux : ∀ {s′} (q : s ≡ s′) (e : _ ≡ fields s) → subst Written e (asWritten o′) ≡ what s
                → subst Written (subst (λ t → _ ≡ fields t) q e) (asWritten o′) ≡ what s′
            aux refl e ew = ew
        mis : ∀ {o″} → o″ ∈ live → o″ ≢ o → keptBy o″ r ≡ []
        mis {o″} m″ ne = keptBy-mismatch a₀ o″ p l o′ (evalExprs u ρ es) (⟪ w ⟫ x)
                           (λ eq′ → ne (distinct-≡ dj m″ m (trans eq′ (sym ke)))) (λ k → bfPlace (sub m″) k)
        ek = cong proj₁ ke
        ep = cong (λ t → proj₁ (proj₂ t)) ke
        el = cong (λ t → proj₂ (proj₂ t)) ke
        match : keptBy o r ≡ (⟪ w ⟫ x , subst ORow eYs′ (tupVal _ (⟪ exprs u σ es ⟫ x))) ∷ []
        match = trans (keptBy-match o p l o′ (evalExprs u ρ es) (⟪ w ⟫ x) ek ep el eYs′)
                      (cong (λ vv → (⟪ w ⟫ x , subst ORow eYs′ vv) ∷ []) (sym (exprs-correct env θ u R es)))
    walk-ok p σ c w (act (withinᵍ s) b) x ρ st rs inA R ct bud S | true =
      let atEq = LP.foldl-++ joinPath "" p [ s ]
          inA′ : ∀ {Δ′ r} {l : Leaf Δ′} → LeafAt (at (p ++ [ s ])) r l b → LeafAt "" r l a₀
          inA′ = λ {Δ′} {r} {l} lf → inA (underˡ (withinᵍ s) (subst (λ q → LeafAt q r l b) atEq lf))
          bud′ = λ {o} m → subst (λ mm → budget o (rs ++ mm)) (meaning-within u s b p (⟪ w ⟫ x) ρ) (bud m)
      in subst (λ q → StateOK (⟪ AtPoint.walk z u v live q σ c w b ⟫ (x , st)) (rs ++ meaning u (act (withinᵍ s) b) (p , ⟪ w ⟫ x) ρ)) atEq
           (subst (λ mm → StateOK (⟪ AtPoint.walk z u v live (at (p ++ [ s ])) σ c w b ⟫ (x , st)) (rs ++ mm)) (sym (meaning-within u s b p (⟪ w ⟫ x) ρ))
             (walk-ok (p ++ [ s ]) σ c w b x ρ st rs inA′ R ct bud′ S))
    walk-ok p σ c w (act (keepᵍ e) b) x ρ st rs inA R ct bud S | true =
      subst (λ mm → StateOK (⟪ AtPoint.walk z u v live (at p) (σ under π₁) π₂ (w ∘ π₁) b ⟫
                               ((x , ⟪ two HEP.MLIR.Sig.andI c (expr u σ e) ⟫ x) , st)) (rs ++ mm)) (sym mEq) (goB (evalExpr u ρ e) refl)
      where
        ev = expr-correct env θ u R e
        cv : ⟪ two HEP.MLIR.Sig.andI c (expr u σ e) ⟫ x ≡ evalExpr u ρ e
        cv = trans (cong (λ b′ → b′ ∧ ⟪ expr u σ e ⟫ x) ct) ev
        mEq = meaning-keep u e b (p , ⟪ w ⟫ x) ρ
        goB : ∀ bv → evalExpr u ρ e ≡ bv
            → StateOK (⟪ AtPoint.walk z u v live (at p) (σ under π₁) π₂ (w ∘ π₁) b ⟫
                          ((x , ⟪ two HEP.MLIR.Sig.andI c (expr u σ e) ⟫ x) , st))
                      (rs ++ (if bv then meaning u b (p , ⟪ w ⟫ x) ρ else []))
        goB true eb =
          let bud′ = λ {o} m → subst (λ mm → budget o (rs ++ mm)) (trans mEq (cong (λ bv′ → if bv′ then _ else []) eb)) (bud m)
          in walk-ok p (σ under π₁) π₂ (w ∘ π₁) b (x , ⟪ two HEP.MLIR.Sig.andI c (expr u σ e) ⟫ x) ρ st rs
               (λ lf → inA (underˡ (keepᵍ e) lf)) (under-reading env θ π₁ R) (trans cv eb) bud′ S
        goB false eb =
          subst (λ s → StateOK s (rs ++ [])) (sym (walk-false (σ under π₁) π₂ (w ∘ π₁) b _ st (trans cv eb)))
            (subst (StateOK st) (sym (LP.++-identityʳ rs)) S)
    walk-ok p σ c w (act (weighᵍ k e) b) x ρ st rs inA R ct bud S | true =
      let wEq = cong (⟪ w ⟫ x *ℚ_) (expr-correct env θ u R e)
          mEq = meaning-weigh u k e b p (⟪ w ⟫ x) ρ
          bud′ = λ {o} m → subst (λ mm → budget o (rs ++ mm)) (trans mEq (cong (λ ww → meaning u b (p , ww) ρ) (sym wEq))) (bud m)
      in subst (λ mm → StateOK (⟪ AtPoint.walk z u v live (at p) (σ under π₁) (c ∘ π₁) π₂ b ⟫ ((x , ⟪ two mulF w (expr u σ e) ⟫ x) , st)) (rs ++ mm))
               (sym (trans mEq (cong (λ ww → meaning u b (p , ww) ρ) (sym wEq))))
           (walk-ok p (σ under π₁) (c ∘ π₁) π₂ b (x , ⟪ two mulF w (expr u σ e) ⟫ x) ρ st rs
              (λ lf → inA (underˡ (weighᵍ k e) lf)) (under-reading env θ π₁ R) ct bud′ S)
    walk-ok p σ c w (act (bindᵍ {vs} es) b) x ρ st rs inA R ct bud S | true =
      let eEq = exprs-correct env θ u R es
          mEq = meaning-bind u es b (p , ⟪ w ⟫ x) ρ
          R′ = binding-reading env θ (under-reading env θ π₁ R) vs π₂
          bud′ = λ {o} m → subst (λ mm → budget o (rs ++ mm)) (trans mEq (cong (λ r → meaning u b (p , ⟪ w ⟫ x) (bindRow r ρ)) (sym eEq))) (bud m)
      in subst (λ mm → StateOK (⟪ AtPoint.walk z u v live (at p) (binding vs π₂ (σ under π₁)) (c ∘ π₁) (w ∘ π₁) b ⟫ ((x , ⟪ exprs u σ es ⟫ x) , st)) (rs ++ mm))
               (sym (trans mEq (cong (λ r → meaning u b (p , ⟪ w ⟫ x) (bindRow r ρ)) (sym eEq))))
           (walk-ok p (binding vs π₂ (σ under π₁)) (c ∘ π₁) (w ∘ π₁) b (x , ⟪ exprs u σ es ⟫ x) _ st rs
              (λ lf → inA (underˡ (bindᵍ es) lf)) R′ ct bud′ S)
    walk-ok p σ c w (act (arrᵍ f) b) x ρ st rs inA R ct bud S | true =
      let eEq = exprs-correct env θ u R (HEP.DSL.Arrow.valuesOf f)
          mEq = meaning-arr u f b (p , ⟪ w ⟫ x) ρ
          R′ = moved-reading env θ (binding-reading env θ (under-reading env θ π₁ R) _ π₂)
                 (HEP.DSL.Arrow.columnsOf f) _
                 (subst (λ r → HEP.Semantics.Reads.Reads (HEP.DSL.Arrow.columnsOf f) (bindRow r ρ) (HEP.Semantics.Expr.⟦ f ⟧⇒ u ρ))
                        (sym eEq) (arrow-reads f u ρ))
          bud′ = λ {o} m → subst (λ mm → budget o (rs ++ mm)) mEq (bud m)
      in subst (λ mm → StateOK (⟪ AtPoint.walk z u v live (at p) (moved (HEP.DSL.Arrow.columnsOf f) (binding _ π₂ (σ under π₁))) (c ∘ π₁) (w ∘ π₁) b ⟫ ((x , ⟪ exprs u σ (HEP.DSL.Arrow.valuesOf f) ⟫ x) , st)) (rs ++ mm))
               (sym mEq)
           (walk-ok p (moved (HEP.DSL.Arrow.columnsOf f) (binding _ π₂ (σ under π₁))) (c ∘ π₁) (w ∘ π₁) b
              (x , ⟪ exprs u σ (HEP.DSL.Arrow.valuesOf f) ⟫ x) _ st rs
              (λ lf → inA (underˡ (arrᵍ f) lf)) R′ ct bud′ S)
    walk-ok {I = I} p σ c w (act (eachᵍ {fs} {vs} r es) b) x ρ st rs inA R ct bud S | true =
      subst (λ s′ → StateOK s′ (rs ++ meaning u (act (eachᵍ r es) b) (p , ⟪ w ⟫ x) ρ))
        (sym (if-true _ st ct))
        (subst (λ mm → StateOK (foldl (λ ss j → ⟪ body ⟫ ((rd , j) , ss)) st js) (rs ++ mm)) (sym mEq)
          (loopOk js st rs (λ {o} m → subst (λ mm → budget o (rs ++ mm)) mEq (bud m)) S))
      where
        col = coll σ r ; cname = proj₁ col ; cmax = proj₂ col
        objOf = HEP.Core.Ragged.objectAt fs (Env.objNum env cname) (Env.objBool env cname)
        js = rangeʳ (proj₁ (⟪ range col (event σ) ⟫ x)) (proj₂ (⟪ range col (event σ) ⟫ x))
        eEq = exprs-correct env θ u R es
        objsEq : HEP.DSL.Types.objects ρ r ≡ map objOf js
        objsEq = trans (Reading.holds R r) (cong (map objOf) (sym (range-objects env θ cname cmax (event σ) x)))
        mEq : meaning u (act (eachᵍ r es) b) (p , ⟪ w ⟫ x) ρ
            ≡ concatMap (λ j → meaning u b (p , ⟪ w ⟫ x) (innerRow (objOf j) (bindRow (tupVal vs (⟪ exprs u σ es ⟫ x)) ρ))) js
        mEq = trans (meaning-each u r es b (p , ⟪ w ⟫ x) ρ)
                (trans (cong (concatMap _) objsEq)
                  (trans (LP.concatMap-map _ objOf js)
                         (LP.concatMap-cong (λ j → cong (λ vv → meaning u b (p , ⟪ w ⟫ x) (innerRow (objOf j) (bindRow vv ρ))) (sym eEq)) js)))
        Read = F64 ×ₒ (I ×ₒ TupObj vs)
        rd : ⟦ Read ⟧ₒ
        rd = ⟪ w ⟫ x , (x , ⟪ exprs u σ es ⟫ x)
        body = AtPoint.walk z u v live (at p)
                 (object fs cname π₂ (binding vs (π₂ ∘ π₂ ∘ π₁) (σ under (π₁ ∘ π₂ ∘ π₁))))
                 (prim (constB true) ∘ !) (π₁ ∘ π₁) b
        loopOk : ∀ ks st₀ rs₀
               → (∀ {o} → o ∈ live → budget o (rs₀ ++ concatMap (λ j → meaning u b (p , ⟪ w ⟫ x) (innerRow (objOf j) (bindRow (tupVal vs (⟪ exprs u σ es ⟫ x)) ρ))) ks))
               → StateOK st₀ rs₀
               → StateOK (foldl (λ ss j → ⟪ body ⟫ ((rd , j) , ss)) st₀ ks)
                         (rs₀ ++ concatMap (λ j → meaning u b (p , ⟪ w ⟫ x) (innerRow (objOf j) (bindRow (tupVal vs (⟪ exprs u σ es ⟫ x)) ρ))) ks)
        loopOk []       st₀ rs₀ _    S₀ = subst (StateOK st₀) (sym (LP.++-identityʳ rs₀)) S₀
        loopOk (j ∷ ks) st₀ rs₀ budK S₀ =
          let mj = meaning u b (p , ⟪ w ⟫ x) (innerRow (objOf j) (bindRow (tupVal vs (⟪ exprs u σ es ⟫ x)) ρ))
              mk = concatMap (λ j′ → meaning u b (p , ⟪ w ⟫ x) (innerRow (objOf j′) (bindRow (tupVal vs (⟪ exprs u σ es ⟫ x)) ρ))) ks
              eqK = sym (LP.++-assoc rs₀ mj mk)
              Rj = object-reading env θ (binding-reading env θ (under-reading env θ (π₁ ∘ π₂ ∘ π₁) R) vs (π₂ ∘ π₂ ∘ π₁)) fs cname π₂
              budj = λ {o} m → budget-left {o} {rs₀ ++ mj} {mk} (subst (budget o) eqK (budK m))
              Sj = walk-ok p _ (prim (constB true) ∘ !) (π₁ ∘ π₁) b (rd , j) _ st₀ rs₀
                     (λ lf → inA (underˡ (eachᵍ r es) lf)) Rj refl budj S₀
          in subst (StateOK (foldl (λ ss j′ → ⟪ body ⟫ ((rd , j′) , ss)) (⟪ body ⟫ ((rd , j) , st₀)) ks)) (sym eqK)
                   (loopOk ks (⟪ body ⟫ ((rd , j) , st₀)) (rs₀ ++ mj) (λ {o} m → subst (budget o) eqK (budK m)) Sj)

    private
      constant-eq : ∀ {I J s} n (f : I ⇒ ‵ scalar s) (g : J ⇒ ‵ scalar s) x y
                  → ⟪ f ⟫ x ≡ ⟪ g ⟫ y → ⟪ constant n f ⟫ x ≡ ⟪ constant n g ⟫ y
      constant-eq zero    _ _ _ _ _ = refl
      constant-eq (suc n) f g x y p = cong₂ _,_ p (constant-eq n f g x y p)

    pass-ok : ∀ {input : ℕ → RawEvent Γ₀} (h : Holds env input) (i : ℕ) pc pw
            → let after = proj₁ (⟪ AtPoint.pass z u v live a₀ ⟫ (i , (out₀ , (pc , pw)))) in
              (∀ {o} → o ∈ live → ∀ c → c < size (cells (what o)) → ∀ (j : Fin (length (keeps (what o)))) →
                 cell {NO} {f64} after (baseAt v o + c * length (keeps (what o)) + toℕ j)
                 ≡ cell {NO} {f64} out₀ (baseAt v o + c * length (keeps (what o)) + toℕ j)
                   +ℚ lookupV (of (output (what o) (θOf o)) (slotVec o (meaningEvent u a₀ (truncate (input i)))) c) j)
            × (∀ k → (∀ {o} → o ∈ live → k < baseAt v o ⊎ baseAt v o + slotOutSize o ≤ k) →
                 cell {NO} {f64} after k ≡ cell {NO} {f64} out₀ k)
    pass-ok {input = input} h i pc pw =
      let arg = i , (out₀ , (pc , pw))
          st₀ = (⟪ constant N zeroF ⟫ arg , ⟪ constant NC (idx 0) ⟫ arg) , (out₀ , (pc , pw))
          st₀-eq : initSt pc pw ≡ st₀
          st₀-eq = cong (λ p → p , (out₀ , (pc , pw)))
                     (cong₂ _,_ (constant-eq N zeroF zeroF _ arg refl)
                                (constant-eq NC (idx 0) (idx 0) _ arg refl))
          S₀ = subst (λ s → StateOK s []) st₀-eq (stateOK-init pc pw)
          R₀ = columns-reading env θ (stores h) i
          eqM = cong (λ wt → meaning u a₀ ([] , wt) (row (truncate (input i)))) (holdsWgt h i)
          bud₀ : ∀ {o} → o ∈ live → budget o ([] ++ meaning u a₀ ([] , ⟪ prim loadWeight ⟫ i) (row (truncate (input i))))
          bud₀ {o} m = subst (budget o) (sym (trans (LP.++-identityˡ _) eqM))
                         ((λ hd → onceBound (sub m) hd u (truncate (input i))) , (λ _ → pairCap (sub m) u (truncate (input i))))
          stW = ⟪ AtPoint.walk z u v live "" columns (prim (constB true) ∘ !) (prim loadWeight) a₀ ⟫ (i , st₀)
          SW : StateOK stW (meaningEvent u a₀ (truncate (input i)))
          SW = subst (StateOK stW) (trans (LP.++-identityˡ _) eqM)
                 (walk-ok [] columns (prim (constB true) ∘ !) (prim loadWeight) a₀ i _ st₀ [] (λ lf → lf) R₀ refl bud₀ S₀)
          es1 , es2 = endSlots-ok {stW} {meaningEvent u a₀ (truncate (input i))} live (λ m → m) dj (slotsOK SW)
      in es1 , λ k outAll → trans (es2 k outAll) (outside SW k outAll)

  -- Fold `pass-ok` over all points.
  module AllPoints (comp : ℕ → Point → List Slot)
                   (subC : ∀ {v u s} → s ∈ comp v u → s ∈ allSlots)
                   (djC  : ∀ {v u} → Distinct (comp v u))
                   (runPasses : ℕ → List Point → (IDX ×ₒ AtPoint.Buffers z nominal 0 []) ⇒ AtPoint.Buffers z nominal 0 [])
                   (passes-nil  : ∀ v → runPasses v [] ≡ π₂)
                   (passes-cons : ∀ v u us → runPasses v (u ∷ us) ≡ runPasses (suc v) us ∘ ⟨ π₁ , AtPoint.pass z u v (comp v u) a₀ ⟩)
                   where

    passes-ok : ∀ {input : ℕ → RawEvent Γ₀} (h : Holds env input) (i : ℕ) v (us : List Point)
              → v + length us ≤ V₀
              → ∀ (out₀ : Fin NO → ℚ) pc pw
              → let after = ⟪ runPasses v us ⟫ (i , (out₀ , (pc , pw))) in
                (∀ {w u} → (w , u) ∈ zip (applyUpTo (v +_) (length us)) us
                 → ∀ {o} → o ∈ comp w u
                 → ∀ c → c < size (cells (what o)) → ∀ (j : Fin (length (keeps (what o)))) →
                    let k = baseAt w o + c * length (keeps (what o)) + toℕ j in
                    cell {NO} {f64} (proj₁ after) k
                    ≡ cell {NO} {f64} out₀ k
                      +ℚ lookupV (of (output (what o) (θOf o)) (slotVec o (meaningEvent u a₀ (truncate (input i)))) c) j)
              × (∀ {w} → w < v → ∀ {o} → o ∈ allSlots
                 → ∀ c → c < size (cells (what o)) → ∀ (j : Fin (length (keeps (what o)))) →
                    let k = baseAt w o + c * length (keeps (what o)) + toℕ j in
                    cell {NO} {f64} (proj₁ after) k ≡ cell {NO} {f64} out₀ k)
    passes-ok h i v [] _ out₀ pc pw =
      (λ ()) , λ _ _ _ _ _ → cong (λ f → cell {NO} {f64} (proj₁ (⟪ f ⟫ (i , (out₀ , (pc , pw))))) _) (passes-nil v)
    passes-ok {input = input} h i v (u ∷ us) le out₀ pc pw =
        (λ { (here refl) {o} m c c< j →
               let m′ = subst (λ w′ → o ∈ comp w′ u) (ℕP.+-identityʳ v) m
               in subst (λ w′ →
                    let k = baseAt w′ o + c * length (keeps (what o)) + toℕ j in
                    cell {NO} {f64} (proj₁ (⟪ runPasses v (u ∷ us) ⟫ (i , (out₀ , (pc , pw))))) k
                    ≡ cell {NO} {f64} out₀ k
                      +ℚ lookupV (of (output (what o) (θOf o)) (slotVec o (meaningEvent u a₀ (truncate (input i)))) c) j)
                    (sym (ℕP.+-identityʳ v))
                    (trans (cong (λ f → cell {NO} {f64} (proj₁ (⟪ f ⟫ (i , (out₀ , (pc , pw))))) _) (passes-cons v u us))
                           (trans (ih2 (ℕP.n<1+n v) (subC m′) c c< j) (p1 m′ c c< j)))
           ; (there mem) {o} m c c< j →
               let mem′ = subst (λ l → (_ , _) ∈ zip l us) (upTo-suc v (length us)) mem
                   bnds = zip-upTo-bound (suc v) us mem′
                   lo = proj₁ bnds ; hi = proj₂ bnds
                   w<V = ℕP.<-≤-trans hi le′
                   ne : v ≢ _
                   ne eq = ℕP.<-irrefl eq lo
               in trans (cong (λ f → cell {NO} {f64} (proj₁ (⟪ f ⟫ (i , (out₀ , (pc , pw))))) _) (passes-cons v u us))
                        (trans (ih1 mem′ m c c< j) (cong (_+ℚ _) (out-from-v ne w<V (subC m) c c< j))) })
      , λ w<v oIn c c< j →
          trans (cong (λ f → cell {NO} {f64} (proj₁ (⟪ f ⟫ (i , (out₀ , (pc , pw))))) _) (passes-cons v u us))
                (trans (ih2 (ℕP.<-trans w<v (ℕP.n<1+n v)) oIn c c< j)
                       (out-from-v (λ p → ℕP.<-irrefl (sym p) w<v) (ℕP.<-trans w<v v<V) oIn c c< j))
      where
        v<V : v < V₀
        v<V = subst (_≤ V₀) (ℕP.+-comm v 1) (ℕP.≤-trans (ℕP.+-monoʳ-≤ v (s≤s z≤n)) le)
        le′ : suc v + length us ≤ V₀
        le′ = subst (_≤ V₀) (ℕP.+-suc v (length us)) le
        buf₁ = ⟪ AtPoint.pass z u v (comp v u) a₀ ⟫ (i , (out₀ , (pc , pw)))
        out₁ = proj₁ buf₁
        pP   = PointWalk.pass-ok u v v<V (comp v u) subC djC out₀ h i pc pw
        p1 = proj₁ pP ; p2 = proj₂ pP
        ihP  = passes-ok h i (suc v) us le′ out₁ (proj₁ (proj₂ buf₁)) (proj₂ (proj₂ buf₁))
        ih1 = proj₁ ihP ; ih2 = proj₂ ihP
        dec-slot-or-diff : ∀ {w o′ o} → w < V₀ → v ≢ w → o′ ∈ allSlots → o ∈ allSlots
                         → Disjoint (baseAt w o) (slotOutSize o) (baseAt v o′) (slotOutSize o′)
        dec-slot-or-diff {w} {o′} {o} w<V ne m′ m = go (dec-slot-eq djAll m m′)
          where
            go : o ≡ o′ ⊎ o ≢ o′ → Disjoint (baseAt w o) (slotOutSize o) (baseAt v o′) (slotOutSize o′)
            go (inj₁ refl) = selfD m w<V v<V (λ p → ne (sym p))
            go (inj₂ neO)  = diffD m m′ neO w<V v<V
        out-from-v : ∀ {w} → v ≢ w → w < V₀ → ∀ {o} → o ∈ allSlots
                   → ∀ c → c < size (cells (what o)) → ∀ (j : Fin (length (keeps (what o))))
                   → let k = baseAt w o + c * length (keeps (what o)) + toℕ j in
                     cell {NO} {f64} out₁ k ≡ cell {NO} {f64} out₀ k
        out-from-v {w} ne w<V {o} oIn c c< j =
          p2 _ (λ {o′} m′ →
            let lh = slot-idx-in {w} {o} c< j
            in in-disj-out (dec-slot-or-diff w<V ne (subC m′) oIn) (proj₁ lh) (proj₂ lh))

------------------------------------------------------------------------
-- The theorem (one concrete instantiation)
------------------------------------------------------------------------

update-correct : ∀ {Γ} (a : Analysis Γ) → Correct a (Checked a)
update-correct a chk env input θ holds i out pcells pweights =
  proj₁ (AllPoints.passes-ok (Kernel.computed a)
           (λ {v} {u} → ∈-allSlots-computed a {v} {u})
           (λ {v} {u} → distinct-computed a {v} {u} (Checked.distinct chk))
           (Kernel.passes a) (λ _ → refl) (λ _ _ _ → refl)
           holds i 0 (universes (planVars (planOf a))) ℕP.≤-refl out pcells pweights)
  where
    oPl = layout-out a
    open WalkFor a env θ (Kernel.sizes a) (Kernel.allSlots a) (nVarSlots (planOf a))
           (layout-placed a) (inOuts oPl)
           (λ {o} m {v₁} {v₂} → selfDisj oPl {o} {v₁} {v₂} m)
           (λ {o₁} {o₂} m₁ m₂ ne {v₁} {v₂} → diffDisj oPl {o₁} {o₂} {v₁} {v₂} m₁ m₂ ne)
           (Checked.binned chk) (Checked.pairedOk chk) (slot-how a)
           (Checked.distinct chk) (Checked.leavesOk chk)
           (bins-fold-place a) (keptBy-once a) (keptBy-atMost a)

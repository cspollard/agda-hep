{-# OPTIONS --without-K --safe #-}

-- Paired-accumulation and 3-way `keep` correctness lemmas for
-- `HEP.MLIR.Trial.Correct`. Split out from `CorrectState` so every module stays
-- compact and checks well under one minute.
module HEP.MLIR.Trial.CorrectPaired where

open import Axiom.UniquenessOfIdentityProofs using (module Decidable⇒UIP)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.List.Base using (List; []; _∷_; [_]; _++_; concatMap; foldl; length)
import Data.List.Properties as LP
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _<_; _≤_; _≡ᵇ_; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ) renaming (_+_ to _+ℚ_; _*_ to _*ℚ_)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
import Data.String.Properties as StrP
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Vec.Base using (Vec; []; _∷_) renaming (lookup to lookupV)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Nullary.Negation.Core using (contradiction)

open import Syntax.Ty using (Obj; f64; index) renaming (_×_ to _×ₒ_)
open import HEP.DSL.Types hiding (objects)
open import HEP.DSL.Analysis using (Analysis)
open import HEP.DSL.Output using (Outputˢ; Written; written; nums; inputs; sums; keeps; cells; asWritten)
open import HEP.DSL.Point using (Point)
open import HEP.Backend.Accumulation using (Way; direct; carried; paired; way)
open import HEP.Core.Ragged using () renaming (range to rangeʳ)
open import HEP.Semantics.Bounded using (Binned; cellOf-<)
open import HEP.Semantics.Output using (Record)
open import HEP.Semantics.Run using (of)
open import HEP.Semantics.Written using (output; size; cellOf; eachOf; endOf; sumsOf; toVec)
open import HEP.MLIR.Model using (Env; V; tupVal)
open import HEP.MLIR.Sig using (F64; I1; IDX; TupObj; addF; mulF; selectF)
open import HEP.MLIR.Trial.Sig using (Op; Array; _⇒_; _∘_; gen; ⟨_,_⟩; π₁; π₂; get; set; eqI; loop; old)
open import Codegen.Correct Op V using (SetsCC)
open import Syntax.Free.Universal Op SetsCC V using (⟦_⟧ₒ)
open import HEP.MLIR.Trial.Model using (sem) renaming (at to cell)
open import HEP.MLIR.Trial.Lower
open import HEP.MLIR.Trial.Scopes using (cellₖ-correct; +ᵢ-correct)
open import HEP.MLIR.Trial.Statement using (keptBy; PairedForm; paired1; paired2; Distinct)
import HEP.MLIR.Trial.ModelProps as MP
open MP using (lookupList; at-set-≡; at-set-≢)
open import HEP.MLIR.Trial.LayoutProps
  using (Disjoint; disjoint-≢; slotOutSize; capOf; Placed; pairBound; counterBound
        ; pairDisj; counterDisj)
open import HEP.MLIR.Trial.CorrectHelpers
  using (eqᵇ-true; sumsOf-snoc-≡; sumsOf-snoc-≢; nthL; nthL-snoc-old; nthL-snoc-last
        ; pairSum-loop; sumSame-sumsOf)
open import HEP.MLIR.Trial.CorrectState

open Slot
open Sizes

------------------------------------------------------------------------
-- Paired-step algebra helpers
------------------------------------------------------------------------

private
  paired1-upd : ∀ (s v : ℚ) (j : Fin 2)
              → (if toℕ j ≡ᵇ 0 then s else s *ℚ s)
                +ℚ lookupList (v ∷ (v *ℚ (v +ℚ (s +ℚ s))) ∷ []) j
                ≡ (if toℕ j ≡ᵇ 0 then s +ℚ v else (s +ℚ v) *ℚ (s +ℚ v))
  paired1-upd s v zero       = refl
  paired1-upd s v (suc zero) = MP.paired-step-ℚ s v

  paired2-upd : ∀ (s m v m′ : ℚ) (j : Fin 3)
              → (if toℕ j ≡ᵇ 0 then s else (if toℕ j ≡ᵇ 1 then s *ℚ s else m))
                +ℚ lookupList (v ∷ (v *ℚ (v +ℚ (s +ℚ s))) ∷ m′ ∷ []) j
                ≡ (if toℕ j ≡ᵇ 0 then s +ℚ v else (if toℕ j ≡ᵇ 1 then (s +ℚ v) *ℚ (s +ℚ v) else m +ℚ m′))
  paired2-upd s m v m′ zero             = refl
  paired2-upd s m v m′ (suc zero)       = MP.paired-step-ℚ s v
  paired2-upd s m v m′ (suc (suc zero)) = refl

  len-vals-ℚ : ∀ bw (a b c : ℚ) → (if bw then 3 else 2) ≡ length (if bw then a ∷ b ∷ c ∷ [] else a ∷ b ∷ [])
  len-vals-ℚ true  _ _ _ = refl
  len-vals-ℚ false _ _ _ = refl

  headSum-irr : ∀ {ss : List String} {s₁ s₂ : String} {m₁ m₂ : List String}
                  (p₁ : ss ≡ s₁ ∷ m₁) (p₂ : ss ≡ s₂ ∷ m₂) (v : Vec ℚ (length ss))
              → lookupV (subst (λ ns → Vec ℚ (length ns)) p₁ v) zero
                ≡ lookupV (subst (λ ns → Vec ℚ (length ns)) p₂ v) zero
  headSum-irr refl refl v = refl

------------------------------------------------------------------------
-- Paired and 3-way `keep` correctness (abstract layout)
------------------------------------------------------------------------

module PairedFor {Γ₀} (a₀ : Analysis Γ₀) (env : Env) (θ : ℕ → ℚ)
                 (z : Sizes) (allSlots : List Slot) (V₀ : ℕ)
                 (pPl : Placed a₀ z allSlots)
                 (inOuts : ∀ {o v} → o ∈ allSlots → v < V₀ → from o + v * span o + slotOutSize o ≤ outs z)
                 (diffDisj : ∀ {o₁ o₂} → o₁ ∈ allSlots → o₂ ∈ allSlots → o₁ ≢ o₂ → ∀ {v₁ v₂} → v₁ < V₀ → v₂ < V₀
                           → Disjoint (from o₁ + v₁ * span o₁) (slotOutSize o₁) (from o₂ + v₂ * span o₂) (slotOutSize o₂))
                 (binned : ∀ {o} → o ∈ allSlots → Binned (cells (what o)))
                 (pairedOk : ∀ {o} → o ∈ allSlots → how o ≡ paired → PairedForm (what o))
                 (howEq : ∀ {o} → o ∈ allSlots → how o ≡ way (kind o) (path o) (size (cells (what o))) a₀)
                 where

  open StateFor a₀ env θ z allSlots V₀ pPl inOuts diffDisj binned pairedOk howEq

  module PairedAtPt (u : Point) (v : ℕ) (v<V : v < V₀) (live : List Slot)
                    (sub : ∀ {s} → s ∈ live → s ∈ allSlots) (dj : Distinct live)
                    (out₀ : Fin NO → ℚ) where

    open AtPt u v v<V live sub dj out₀

    -- Body of `AtPoint.keep` when `how o ≡ paired`.
    pairBody : ∀ {I} (o : Slot) (c : I ⇒ I1) (y : I ⇒ TupObj (fields o)) (s : I ⇒ St)
             → Bool → I ⇒ F64 → I ⇒ F64 → I ⇒ St
    pairBody o c y s hasWX w′ wx′ =
      let W = what o ; K = length (keeps W) ; b = baseAt v o
          qPC = π₁ ∘ π₂ ∘ π₂ ∘ π₂ ; qPW = π₂ ∘ π₂ ∘ π₂ ∘ π₂
          qOut = π₁ ∘ π₂ ∘ π₂ ; qCar = π₁ ∘ π₁ ∘ π₂ ; qCnt = π₂ ∘ π₁ ∘ π₂
          i′ = π₁ ∘ π₁ ; w″ = π₁ ∘ π₂ ∘ π₁ ; wx″ = π₂ ∘ π₂ ∘ π₁
          cnt′ = nth NC (counter₀ o) (idx 0) qCnt
          pos  = cnt′ +ᵢ pairs₀ o
          idxQ = (π₂ ∘ π₁) +ᵢ pairs₀ o
          cQ   = gen (get NP index) ∘ ⟨ π₁ ∘ π₂ ∘ π₁ ∘ π₁ , idxQ ⟩
          wQ   = gen (get NP f64)   ∘ ⟨ π₂ ∘ π₂ ∘ π₁ ∘ π₁ , idxQ ⟩
          same = gen eqI ∘ ⟨ cQ , π₁ ∘ π₁ ∘ π₁ ⟩
          pairSum = two addF π₂ (gen (old selectF) ∘ ⟨ same , ⟨ wQ , zeroF ⟩ ⟩)
          sQ   = gen (loop pairSum) ∘ ⟨ ⟨ idx 0 , cnt′ ⟩ , ⟨ ⟨ i′ , ⟨ qPC , qPW ⟩ ⟩ , zeroF ⟩ ⟩
          ww   = two mulF w″ (two addF w″ (two addF sQ sQ))
          vals = if hasWX then w″ ∷ ww ∷ wx″ ∷ [] else w″ ∷ ww ∷ []
          body = ⟨ ⟨ qCar , put NC (counter₀ o) (cnt′ +ᵢ 1) qCnt ⟩
                 , ⟨ addAt NO 0 (times K i′ +ᵢ b) vals qOut
                   , ⟨ gen (set NP index) ∘ ⟨ qPC , ⟨ pos , i′ ⟩ ⟩
                     , gen (set NP f64)   ∘ ⟨ qPW , ⟨ pos , w″ ⟩ ⟩ ⟩ ⟩ ⟩
      in provided c ⟨ cellₖ (cells W) y , ⟨ w′ , wx′ ⟩ ⟩ body s

    -- Shared proof for both `paired1` (`hasWX = false`) and `paired2` (`hasWX = true`).
    pairBody-ok : ∀ {I s₁ more₁} (o : Slot) (c : I ⇒ I1) (w : I ⇒ F64) (y : I ⇒ TupObj (fields o))
                    (s : I ⇒ St) (x : ⟦ I ⟧ₒ) (rs : List Record) (r : Record)
                → o ∈ live → how o ≡ paired → (ps : sums (what o) ≡ s₁ ∷ more₁) → ⟪ c ⟫ x ≡ true
                → keptBy o r ≡ (⟪ w ⟫ x , tupVal (fields o) (⟪ y ⟫ x)) ∷ []
                → (∀ {o′} → o′ ∈ live → o′ ≢ o → keptBy o′ r ≡ [])
                → length (slotVec o (rs ++ [ r ])) ≤ capOf a₀ o
                → (∀ {o′} → o′ ∈ live → budget o′ rs)
                → StateOK (⟪ s ⟫ x) rs
                → (hasWX : Bool) (w′ wx′ : I ⇒ F64)
                → (w′Eq : ⟪ w′ ⟫ x ≡ headSum′ o ps (⟪ w ⟫ x , tupVal (fields o) (⟪ y ⟫ x)))
                → (lenEq : (if hasWX then 3 else 2) ≡ length (keeps (what o)))
                → (updEq : ∀ (j : Fin (length (keeps (what o)))) →
                     let W = what o ; w₀ = ⟪ w ⟫ x ; y₀ = tupVal (fields o) (⟪ y ⟫ x)
                         c₀ = cellOf (cells W) y₀ ; xs = slotVec o rs
                         sv = vec-head ps (sumsOf W (θOf o) xs c₀)
                         vv = headSum′ o ps (w₀ , y₀)
                         wv = vv *ℚ (vv +ℚ (sv +ℚ sv))
                     in lookupV (of (output W (θOf o)) xs c₀) j
                        +ℚ lookupList (if hasWX then vv ∷ wv ∷ ⟪ wx′ ⟫ x ∷ [] else vv ∷ wv ∷ [])
                                      (subst Fin (trans (sym lenEq) (len-vals-ℚ hasWX vv wv (⟪ wx′ ⟫ x))) j)
                        ≡ lookupV (of (output W (θOf o)) (xs ++ [ (w₀ , y₀) ]) c₀) j)
                → StateOK (⟪ pairBody o c y s hasWX w′ wx′ ⟫ x) (rs ++ [ r ])
    pairBody-ok {I} o c w y s x rs r m hp ps hc match mis capLe budAll S hasWX w′ wx′ w′Eq lenEq updEq =
      subst (λ t → StateOK t (rs ++ [ r ])) (sym st′-eq) body-ok
      where
        W = what o ; K = length (keeps W) ; b = baseAt v o
        w₀ = ⟪ w ⟫ x ; y₀ = tupVal (fields o) (⟪ y ⟫ x) ; c₀ = cellOf (cells W) y₀
        xs = slotVec o rs ; c₀< = cellOf-< (cells W) (binned (sub m)) y₀ ; st₀ = ⟪ s ⟫ x
        xs-eq : slotVec o (rs ++ [ r ]) ≡ xs ++ [ (w₀ , y₀) ]
        xs-eq = trans (LP.concatMap-++ (keptBy o) rs [ r ])
                      (cong (xs ++_) (trans (concatMap-single (keptBy o) r) match))
        cnt-lt : counter₀ o < NC
        cnt-lt = counterBound pPl (sub m) hp
        len-lt-cap : length xs < capOf a₀ o
        len-lt-cap = subst (_≤ capOf a₀ o)
                       (trans (cong length xs-eq) (trans (LP.length-++ xs) (ℕP.+-comm (length xs) 1)))
                       capLe
        pos-lt-NP : pairs₀ o + length xs < NP
        pos-lt-NP = ℕP.<-≤-trans (ℕP.+-monoʳ-< (pairs₀ o) len-lt-cap) (pairBound pPl (sub m) hp)
        cnt-eq : at-tup (stCnt st₀) (counter₀ o) cnt-lt ≡ length xs
        cnt-eq = proj₁ (proj₂ (proj₂ (slotsOK S m)) hp) cnt-lt
        cEq : ⟪ cellₖ (cells W) y ⟫ x ≡ c₀
        cEq = cellₖ-correct env θ (cells W) y x
        qArg : ⟦ (IDX ×ₒ (F64 ×ₒ F64)) ×ₒ St ⟧ₒ
        qArg = (c₀ , (⟪ w′ ⟫ x , ⟪ wx′ ⟫ x)) , st₀
        sQTerm : ((IDX ×ₒ (F64 ×ₒ F64)) ×ₒ St) ⇒ F64
        sQTerm =
          let qPC = π₁ ∘ π₂ ∘ π₂ ∘ π₂ ; qPW = π₂ ∘ π₂ ∘ π₂ ∘ π₂
              cnt′ = nth NC (counter₀ o) (idx 0) (π₂ ∘ π₁ ∘ π₂)
              idxQ = (π₂ ∘ π₁) +ᵢ pairs₀ o
              cQ   = gen (get NP index) ∘ ⟨ π₁ ∘ π₂ ∘ π₁ ∘ π₁ , idxQ ⟩
              wQ   = gen (get NP f64)   ∘ ⟨ π₂ ∘ π₂ ∘ π₁ ∘ π₁ , idxQ ⟩
              same = gen eqI ∘ ⟨ cQ , π₁ ∘ π₁ ∘ π₁ ⟩
              pairSum = two addF π₂ (gen (old selectF) ∘ ⟨ same , ⟨ wQ , zeroF ⟩ ⟩)
          in gen (loop pairSum) ∘ ⟨ ⟨ idx 0 , cnt′ ⟩ , ⟨ ⟨ π₁ ∘ π₁ , ⟨ qPC , qPW ⟩ ⟩ , zeroF ⟩ ⟩
        valsTerm : List (((IDX ×ₒ (F64 ×ₒ F64)) ×ₒ St) ⇒ F64)
        valsTerm =
          let w″ = π₁ ∘ π₂ ∘ π₁ ; wx″ = π₂ ∘ π₂ ∘ π₁
              ww = two mulF w″ (two addF w″ (two addF sQTerm sQTerm))
          in if hasWX then w″ ∷ ww ∷ wx″ ∷ [] else w″ ∷ ww ∷ []
        bodyTerm : ((IDX ×ₒ (F64 ×ₒ F64)) ×ₒ St) ⇒ St
        bodyTerm =
          let qPC = π₁ ∘ π₂ ∘ π₂ ∘ π₂ ; qPW = π₂ ∘ π₂ ∘ π₂ ∘ π₂
              qOut = π₁ ∘ π₂ ∘ π₂ ; qCar = π₁ ∘ π₁ ∘ π₂ ; qCnt = π₂ ∘ π₁ ∘ π₂
              i′ = π₁ ∘ π₁ ; w″ = π₁ ∘ π₂ ∘ π₁
              cnt′ = nth NC (counter₀ o) (idx 0) qCnt
              pos  = cnt′ +ᵢ pairs₀ o
          in ⟨ ⟨ qCar , put NC (counter₀ o) (cnt′ +ᵢ 1) qCnt ⟩
             , ⟨ addAt NO 0 (times K i′ +ᵢ b) valsTerm qOut
               , ⟨ gen (set NP index) ∘ ⟨ qPC , ⟨ pos , i′ ⟩ ⟩
                 , gen (set NP f64)   ∘ ⟨ qPW , ⟨ pos , w″ ⟩ ⟩ ⟩ ⟩ ⟩
        st′ : ⟦ St ⟧ₒ
        st′ = ⟪ bodyTerm ⟫ qArg
        st′-eq : ⟪ pairBody o c y s hasWX w′ wx′ ⟫ x ≡ st′
        st′-eq = trans (MP.sem-provided-true env θ c ⟨ cellₖ (cells W) y , ⟨ w′ , wx′ ⟩ ⟩ bodyTerm s x hc)
                       (cong (λ ci → ⟪ bodyTerm ⟫ ((ci , (⟪ w′ ⟫ x , ⟪ wx′ ⟫ x)) , st₀)) cEq)
        cntVal = ⟪ nth NC (counter₀ o) (idx 0) (π₂ ∘ π₁ ∘ π₂) ⟫ qArg
        cntValEq : cntVal ≡ length xs
        cntValEq = trans (nth-is-at (π₂ ∘ π₁ ∘ π₂) qArg (counter₀ o) (idx 0) cnt-lt) cnt-eq
        posArgEq : ⟪ nth NC (counter₀ o) (idx 0) (π₂ ∘ π₁ ∘ π₂) +ᵢ pairs₀ o ⟫ qArg ≡ pairs₀ o + length xs
        posArgEq = trans (+ᵢ-correct env θ _ (pairs₀ o) qArg)
                         (trans (cong (_+ pairs₀ o) cntValEq) (ℕP.+-comm (length xs) (pairs₀ o)))
        idxEq : ⟪ times K (π₁ ∘ π₁) +ᵢ b ⟫ qArg ≡ b + c₀ * K
        idxEq = trans (+ᵢ-correct env θ (times K (π₁ ∘ π₁)) b qArg) (ℕP.+-comm (c₀ * K) b)
        sv0 = vec-head ps (sumsOf W (θOf o) xs c₀)
        vv  = headSum′ o ps (w₀ , y₀)
        sQEq : ⟪ sQTerm ⟫ qArg ≡ sv0
        sQEq =
          trans (foldl-idx (rangeʳ 0 cntVal) 0ℚ)
            (trans (cong (foldl f₂ 0ℚ) (cong (rangeʳ 0) cntValEq))
              (trans (foldl-add-zero (stPC st₀) (stPW st₀) c₀ (pairs₀ o) (length xs))
                (trans (pairSum-loop (cells W) (headSum′ o ps) c₀ (stPC st₀) (stPW st₀) (pairs₀ o) xs 0ℚ
                          (λ q lt → proj₂ (proj₂ (proj₂ (proj₂ (slotsOK S m)) hp)) ps q lt))
                  (trans (ℚP.+-identityˡ _) (sym (sumSame-sumsOf W (θOf o) ps c₀ xs))))))
          where
            LoopRead : Obj
            LoopRead = IDX ×ₒ (Array NP index ×ₒ Array NP f64)
            qIdx : ((LoopRead ×ₒ IDX) ×ₒ F64) ⇒ IDX
            qIdx = π₂ ∘ π₁
            f₁ f₂ : ℚ → ℕ → ℚ
            f₁ s₁ j₁ = s₁ +ℚ (if cell {NP} {index} (stPC st₀) (⟪ qIdx +ᵢ pairs₀ o ⟫ (((c₀ , (stPC st₀ , stPW st₀)) , j₁) , s₁)) ≡ᵇ c₀
                              then cell {NP} {f64} (stPW st₀) (⟪ qIdx +ᵢ pairs₀ o ⟫ (((c₀ , (stPC st₀ , stPW st₀)) , j₁) , s₁)) else 0ℚ)
            f₂ s₁ j₁ = s₁ +ℚ (if cell {NP} {index} (stPC st₀) (j₁ + pairs₀ o) ≡ᵇ c₀
                              then cell {NP} {f64} (stPW st₀) (j₁ + pairs₀ o) else 0ℚ)
            foldl-idx : ∀ ks acc → foldl f₁ acc ks ≡ foldl f₂ acc ks
            foldl-idx []        acc = refl
            foldl-idx (j₁ ∷ ks) acc =
              let iq = +ᵢ-correct env θ qIdx (pairs₀ o) (((c₀ , (stPC st₀ , stPW st₀)) , j₁) , acc)
                  st1 = cong (λ k → acc +ℚ (if cell {NP} {index} (stPC st₀) k ≡ᵇ c₀ then cell {NP} {f64} (stPW st₀) k else 0ℚ)) iq
              in trans (cong (λ a → foldl f₁ a ks) st1) (foldl-idx ks (f₂ acc j₁))
        lenVals : length valsTerm ≡ K
        lenVals = aux hasWX lenEq
          where
            w″ = π₁ ∘ π₂ ∘ π₁ ; wx″ = π₂ ∘ π₂ ∘ π₁
            ww = two mulF w″ (two addF w″ (two addF sQTerm sQTerm))
            aux : ∀ bw → (if bw then 3 else 2) ≡ K
                → length (if bw then w″ ∷ ww ∷ wx″ ∷ [] else w″ ∷ ww ∷ []) ≡ K
            aux true  q = q
            aux false q = q
        hOut : ∀ k → (k < b ⊎ b + slotOutSize o ≤ k) → cell {NO} {f64} (stOut st′) k ≡ cell {NO} {f64} (stOut st₀) k
        hOut k out =
          MP.at-addAt-out env θ NO 0 (times K (π₁ ∘ π₁) +ᵢ b) valsTerm (π₁ ∘ π₂ ∘ π₂) qArg k
            (subst (λ iv → k < iv + 0 ⊎ iv + 0 + length valsTerm ≤ k) (sym idxEq)
              (subst (λ ln → k < b + c₀ * K + 0 ⊎ b + c₀ * K + 0 + ln ≤ k) (sym lenVals)
                (subst₂ _⊎_ (cong (k <_) (sym (ℕP.+-identityʳ _)))
                            (cong (λ zz → zz + K ≤ k) (sym (ℕP.+-identityʳ _)))
                            (step out))))
          where
            step : k < b ⊎ b + slotOutSize o ≤ k → k < b + c₀ * K ⊎ b + c₀ * K + K ≤ k
            step (inj₁ lt) = inj₁ (ℕP.<-≤-trans lt (ℕP.m≤m+n b (c₀ * K)))
            step (inj₂ le) = inj₂ (ℕP.≤-trans
              (subst (_≤ b + size (cells W) * K) (sym (ℕP.+-assoc b (c₀ * K) K))
                (ℕP.+-monoʳ-≤ b (subst (_≤ size (cells W) * K) (ℕP.+-comm K (c₀ * K)) (ℕP.*-monoˡ-≤ K c₀<)))) le)
        evalVal : ∀ (j : Fin K)
                → ⟪ lookupList valsTerm (subst Fin (sym lenVals) j) ⟫ qArg
                  ≡ lookupList (if hasWX then vv ∷ (vv *ℚ (vv +ℚ (sv0 +ℚ sv0))) ∷ ⟪ wx′ ⟫ x ∷ []
                                else vv ∷ (vv *ℚ (vv +ℚ (sv0 +ℚ sv0))) ∷ [])
                               (subst Fin (trans (sym lenEq) (len-vals-ℚ hasWX vv (vv *ℚ (vv +ℚ (sv0 +ℚ sv0))) (⟪ wx′ ⟫ x))) j)
        evalVal j = aux hasWX lenEq lenVals
          where
            w″ = π₁ ∘ π₂ ∘ π₁ ; wx″ = π₂ ∘ π₂ ∘ π₁
            ww = two mulF w″ (two addF w″ (two addF sQTerm sQTerm))
            aux : ∀ bw (q₁ : (if bw then 3 else 2) ≡ K)
                       (q₂ : length (if bw then w″ ∷ ww ∷ wx″ ∷ [] else w″ ∷ ww ∷ []) ≡ K)
                → ⟪ lookupList (if bw then w″ ∷ ww ∷ wx″ ∷ [] else w″ ∷ ww ∷ []) (subst Fin (sym q₂) j) ⟫ qArg
                  ≡ lookupList (if bw then vv ∷ (vv *ℚ (vv +ℚ (sv0 +ℚ sv0))) ∷ ⟪ wx′ ⟫ x ∷ []
                                else vv ∷ (vv *ℚ (vv +ℚ (sv0 +ℚ sv0))) ∷ [])
                               (subst Fin (trans (sym q₁) (len-vals-ℚ bw vv (vv *ℚ (vv +ℚ (sv0 +ℚ sv0))) (⟪ wx′ ⟫ x))) j)
            aux false q₁ q₂ = go2 (subst Fin (trans (sym q₁) refl) j) (subst Fin (sym q₂) j)
                                  (trans (toℕ-subst (trans (sym q₁) refl) j) (sym (toℕ-subst (sym q₂) j)))
              where
                go2 : ∀ (a b′ : Fin 2) → toℕ a ≡ toℕ b′
                    → ⟪ lookupList (w″ ∷ ww ∷ []) b′ ⟫ qArg ≡ lookupList (vv ∷ (vv *ℚ (vv +ℚ (sv0 +ℚ sv0))) ∷ []) a
                go2 zero       zero       _  = w′Eq
                go2 (suc zero) (suc zero) _  = cong₂ _*ℚ_ w′Eq (cong₂ _+ℚ_ w′Eq (cong₂ _+ℚ_ sQEq sQEq))
                go2 zero       (suc zero) ()
                go2 (suc zero) zero       ()
            aux true  q₁ q₂ = go3 (subst Fin (trans (sym q₁) refl) j) (subst Fin (sym q₂) j)
                                  (trans (toℕ-subst (trans (sym q₁) refl) j) (sym (toℕ-subst (sym q₂) j)))
              where
                go3 : ∀ (a b′ : Fin 3) → toℕ a ≡ toℕ b′
                    → ⟪ lookupList (w″ ∷ ww ∷ wx″ ∷ []) b′ ⟫ qArg ≡ lookupList (vv ∷ (vv *ℚ (vv +ℚ (sv0 +ℚ sv0))) ∷ ⟪ wx′ ⟫ x ∷ []) a
                go3 zero             zero             _  = w′Eq
                go3 (suc zero)       (suc zero)       _  = cong₂ _*ℚ_ w′Eq (cong₂ _+ℚ_ w′Eq (cong₂ _+ℚ_ sQEq sQEq))
                go3 (suc (suc zero)) (suc (suc zero)) _  = refl
                go3 zero             (suc _)          ()
                go3 (suc _)          zero             ()
                go3 (suc zero)       (suc (suc zero)) ()
                go3 (suc (suc zero)) (suc zero)       ()
        goOut : ∀ c′ → c′ < size (cells W) → ∀ (j : Fin K)
              → cell {NO} {f64} (stOut st′) (b + c′ * K + toℕ j)
                ≡ cell {NO} {f64} out₀ (b + c′ * K + toℕ j)
                  +ℚ lookupV (of (output W (θOf o)) (slotVec o (rs ++ [ r ])) c′) j
        goOut c′ c′< j = goCmp (c′ ℕP.≟ c₀)
          where
            goCmp : Dec (c′ ≡ c₀) → cell {NO} {f64} (stOut st′) (b + c′ * K + toℕ j)
                                  ≡ cell {NO} {f64} out₀ (b + c′ * K + toℕ j)
                                    +ℚ lookupV (of (output W (θOf o)) (slotVec o (rs ++ [ r ])) c′) j
            goCmp (yes refl) =
              let m′ = subst Fin (sym lenVals) j
                  ltNO = ℕP.<-≤-trans (proj₂ (slot-idx-in {v} {o} c₀< j)) (inOuts (sub m) v<V)
                  idxK = trans (cong (λ iv → iv + 0 + toℕ m′) idxEq)
                           (trans (cong (_+ toℕ m′) (ℕP.+-identityʳ _))
                                  (cong (b + c₀ * K +_) (toℕ-subst (sym lenVals) j)))
                  inAt = MP.at-addAt-in env θ NO 0 (times K (π₁ ∘ π₁) +ᵢ b) valsTerm (π₁ ∘ π₂ ∘ π₂) qArg m′ (subst (_< NO) (sym idxK) ltNO)
                  oldV = proj₁ (proj₂ (proj₂ (proj₂ (slotsOK S m)) hp)) c₀ c₀< j
              in trans (subst (λ k → cell {NO} {f64} (stOut st′) k ≡ cell {NO} {f64} (stOut st₀) k +ℚ ⟪ lookupList valsTerm m′ ⟫ qArg) idxK inAt)
                   (trans (cong₂ _+ℚ_ oldV (evalVal j))
                     (trans (ℚP.+-assoc (cell {NO} {f64} out₀ (b + c₀ * K + toℕ j)) _ _)
                       (cong (cell {NO} {f64} out₀ (b + c₀ * K + toℕ j) +ℚ_)
                         (trans (updEq j) (cong (λ l → lookupV (of (output W (θOf o)) l c₀) j) (sym xs-eq))))))
            goCmp (no ne) =
              let outC = MP.at-addAt-out env θ NO 0 (times K (π₁ ∘ π₁) +ᵢ b) valsTerm (π₁ ∘ π₂ ∘ π₂) qArg (b + c′ * K + toℕ j)
                           (subst (λ iv → b + c′ * K + toℕ j < iv + 0 ⊎ iv + 0 + length valsTerm ≤ b + c′ * K + toℕ j)
                                  (sym idxEq)
                                  (subst (λ ln → b + c′ * K + toℕ j < b + c₀ * K + 0 ⊎ b + c₀ * K + 0 + ln ≤ b + c′ * K + toℕ j)
                                         (sym lenVals)
                                         (subst₂ _⊎_ (cong (b + c′ * K + toℕ j <_) (sym (ℕP.+-identityʳ _)))
                                                     (cong (λ zz → zz + K ≤ b + c′ * K + toℕ j) (sym (ℕP.+-identityʳ _)))
                                                     (cell-slice-out j ne))))
                  oldV = proj₁ (proj₂ (proj₂ (proj₂ (slotsOK S m)) hp)) c′ c′< j
                  eqS = cong (λ v′ → lookupV (endOf W (θOf o) v′) j)
                             (sumsOf-snoc-≢ W (θOf o) xs (w₀ , y₀) c′ (λ p → ne (sym p)))
              in trans outC (trans oldV (cong (cell {NO} {f64} out₀ (b + c′ * K + toℕ j) +ℚ_)
                                              (trans (sym eqS) (cong (λ l → lookupV (of (output W (θOf o)) l c′) j) (sym xs-eq)))))
        byCnt : ∀ (lt : counter₀ o < NC) → at-tup (stCnt st′) (counter₀ o) lt ≡ length (slotVec o (rs ++ [ r ]))
        byCnt lt =
          trans (at-put-≡ (nth NC (counter₀ o) (idx 0) (π₂ ∘ π₁ ∘ π₂) +ᵢ 1) (π₂ ∘ π₁ ∘ π₂) qArg (counter₀ o) lt)
            (trans (+ᵢ-correct env θ (nth NC (counter₀ o) (idx 0) (π₂ ∘ π₁ ∘ π₂)) 1 qArg)
              (trans (cong (_+ 1) (trans (nth-is-at (π₂ ∘ π₁ ∘ π₂) qArg (counter₀ o) (idx 0) lt)
                                         (proj₁ (proj₂ (proj₂ (slotsOK S m)) hp) lt)))
                     (sym (trans (cong length xs-eq) (LP.length-++ xs)))))
        byPair : ∀ {s₂ more₂} (ps′ : sums W ≡ s₂ ∷ more₂) q (lt : q < length (slotVec o (rs ++ [ r ])))
               → cell {NP} {index} (stPC st′) (pairs₀ o + q) ≡ cellOf (cells W) (proj₂ (nthL (slotVec o (rs ++ [ r ])) q lt))
               × cell {NP} {f64}   (stPW st′) (pairs₀ o + q) ≡ headSum′ o ps′ (nthL (slotVec o (rs ++ [ r ])) q lt)
        byPair ps′ q lt =
          let ltLen : q < length (xs ++ [ (w₀ , y₀) ])
              ltLen = subst (q <_) (cong length xs-eq) lt
          in goQ (ℕP.<-cmp q (length xs)) ltLen (nthL-cong xs-eq q lt ltLen)
          where
            goQ : _ → (ltLen : q < length (xs ++ [ (w₀ , y₀) ]))
                → nthL (slotVec o (rs ++ [ r ])) q lt ≡ nthL (xs ++ [ (w₀ , y₀) ]) q ltLen
                → cell {NP} {index} (stPC st′) (pairs₀ o + q) ≡ cellOf (cells W) (proj₂ (nthL (slotVec o (rs ++ [ r ])) q lt))
                × cell {NP} {f64}   (stPW st′) (pairs₀ o + q) ≡ headSum′ o ps′ (nthL (slotVec o (rs ++ [ r ])) q lt)
            goQ (tri< q< _ _) ltLen nthEq =
              let ne : pairs₀ o + q ≢ pairs₀ o + length xs
                  ne p = ℕP.<-irrefl (ℕP.+-cancelˡ-≡ (pairs₀ o) q (length xs) p) q<
                  oldV = proj₂ (proj₂ (proj₂ (proj₂ (slotsOK S m)) hp)) ps′ q q<
              in  trans (subst (λ idx → cell {NP} {index} (λ j → if toℕ j ≡ᵇ idx then c₀ else stPC st₀ j) (pairs₀ o + q) ≡ cell {NP} {index} (stPC st₀) (pairs₀ o + q))
                               (sym posArgEq) (at-set-≢ (stPC st₀) (pairs₀ o + length xs) (pairs₀ o + q) c₀ ne))
                        (trans (proj₁ oldV) (cong (λ e → cellOf (cells W) (proj₂ e)) (sym (trans nthEq (nthL-snoc-old xs (w₀ , y₀) q q< ltLen)))))
                , trans (subst (λ idx → cell {NP} {f64} (λ j → if toℕ j ≡ᵇ idx then ⟪ w′ ⟫ x else stPW st₀ j) (pairs₀ o + q) ≡ cell {NP} {f64} (stPW st₀) (pairs₀ o + q))
                               (sym posArgEq) (at-set-≢ (stPW st₀) (pairs₀ o + length xs) (pairs₀ o + q) (⟪ w′ ⟫ x) ne))
                        (trans (proj₂ oldV) (cong (headSum′ o ps′) (sym (trans nthEq (nthL-snoc-old xs (w₀ , y₀) q q< ltLen)))))
            goQ (tri≈ _ refl _) ltLen nthEq =
              let hEq : ⟪ w′ ⟫ x ≡ headSum′ o ps′ (w₀ , y₀)
                  hEq = trans w′Eq (headSum-irr ps ps′ (eachOf W (θOf o) (w₀ , y₀)))
              in  trans (subst (λ idx → cell {NP} {index} (λ j → if toℕ j ≡ᵇ idx then c₀ else stPC st₀ j) (pairs₀ o + length xs) ≡ c₀)
                               (sym posArgEq) (at-set-≡ (stPC st₀) (pairs₀ o + length xs) c₀ pos-lt-NP))
                        (cong (λ e → cellOf (cells W) (proj₂ e)) (sym (trans nthEq (nthL-snoc-last xs (w₀ , y₀) ltLen))))
                , trans (subst (λ idx → cell {NP} {f64} (λ j → if toℕ j ≡ᵇ idx then ⟪ w′ ⟫ x else stPW st₀ j) (pairs₀ o + length xs) ≡ ⟪ w′ ⟫ x)
                               (sym posArgEq) (at-set-≡ (stPW st₀) (pairs₀ o + length xs) (⟪ w′ ⟫ x) pos-lt-NP))
                        (trans hEq (cong (headSum′ o ps′) (sym (trans nthEq (nthL-snoc-last xs (w₀ , y₀) ltLen)))))
            goQ (tri> _ _ q>) ltLen _ =
              ⊥-elim (ℕP.<-irrefl refl (ℕP.≤-trans (s≤s q>) (subst (suc q ≤_) (trans (LP.length-++ xs) (ℕP.+-comm (length xs) 1)) ltLen)))
        newOk : SlotOK v out₀ st′ (rs ++ [ r ]) o
        newOk =
            (λ hd′ → ⊥-elim (contradiction (trans (sym hp) hd′) (λ ())))
          , (λ hc′ → ⊥-elim (contradiction (trans (sym hp) hc′) (λ ())))
          , (λ _ → byCnt , goOut , byPair)
        goSlot : ∀ o′ → o′ ∈ live → o′ ≡ o ⊎ o′ ≢ o → SlotOK v out₀ st′ (rs ++ [ r ]) o′
        goSlot o′ _  (inj₁ refl) = newOk
        goSlot o′ m′ (inj₂ ne)   =
          let eqV = sym (same-vec-mis {o = o} {rs = rs} {r = r} mis m′ ne) ; ok′ = slotsOK S m′
              keepO = λ c′ c′< j → hOut _ (slot-out-≢ v<V sub m′ m ne c′ c′< j)
              ok″ : SlotOK v out₀ st′ rs o′
              ok″ = (λ hd′ → proj₁ (proj₁ ok′ hd′) , λ c′ c′< j → trans (keepO c′ c′< j) (proj₂ (proj₁ ok′ hd′) c′ c′< j))
                  , (λ hc′ → (λ c′ c′< j → trans (keepO c′ c′< j) (proj₁ (proj₁ (proj₂ ok′) hc′) c′ c′< j))
                           , proj₂ (proj₁ (proj₂ ok′) hc′))
                  , (λ hp′ → (λ lt → let neC = counterDisj pPl (sub m′) (sub m) hp′ hp ne
                                     in trans (at-put-≢ _ (π₂ ∘ π₁ ∘ π₂) qArg (counter₀ o) (counter₀ o′) lt neC)
                                              (proj₁ (proj₂ (proj₂ ok′) hp′) lt))
                           , (λ c′ c′< j → trans (keepO c′ c′< j) (proj₁ (proj₂ (proj₂ (proj₂ ok′) hp′)) c′ c′< j))
                           , λ ps′ q lt →
                               let cap′ = ℕP.<-≤-trans lt (proj₂ (budAll m′) hp′)
                                   djP = pairDisj pPl (sub m′) (sub m) hp′ hp ne
                                   neP : pairs₀ o′ + q ≢ pairs₀ o + length xs
                                   neP p = disjoint-≢ djP (ℕP.m≤m+n (pairs₀ o′) q) (ℕP.+-monoʳ-< (pairs₀ o′) cap′)
                                                          (subst (pairs₀ o ≤_) (sym p) (ℕP.m≤m+n (pairs₀ o) (length xs)))
                                                          (subst (_< pairs₀ o + capOf a₀ o) (sym p) (ℕP.+-monoʳ-< (pairs₀ o) len-lt-cap))
                                   oldV = proj₂ (proj₂ (proj₂ (proj₂ (slotsOK S m′)) hp′)) ps′ q lt
                               in  trans (subst (λ idx → cell {NP} {index} (λ j → if toℕ j ≡ᵇ idx then c₀ else stPC st₀ j) (pairs₀ o′ + q) ≡ cell {NP} {index} (stPC st₀) (pairs₀ o′ + q))
                                                (sym posArgEq) (at-set-≢ (stPC st₀) (pairs₀ o + length xs) (pairs₀ o′ + q) c₀ neP)) (proj₁ oldV)
                                 , trans (subst (λ idx → cell {NP} {f64} (λ j → if toℕ j ≡ᵇ idx then ⟪ w′ ⟫ x else stPW st₀ j) (pairs₀ o′ + q) ≡ cell {NP} {f64} (stPW st₀) (pairs₀ o′ + q))
                                                (sym posArgEq) (at-set-≢ (stPW st₀) (pairs₀ o + length xs) (pairs₀ o′ + q) (⟪ w′ ⟫ x) neP)) (proj₂ oldV))
          in subst (λ xs′ →
               let W′ = what o′ ; K′ = length (keeps W′) ; b′ = baseAt v o′
               in (how o′ ≡ direct → length xs′ ≤ 1 × (∀ c′ → c′ < size (cells W′) → ∀ (j : Fin K′) → cell {NO} {f64} (stOut st′) (b′ + c′ * K′ + toℕ j) ≡ cell {NO} {f64} out₀ (b′ + c′ * K′ + toℕ j) +ℚ lookupV (of (output W′ (θOf o′)) xs′ c′) j))
                × (how o′ ≡ carried → (∀ c′ → c′ < size (cells W′) → ∀ (j : Fin K′) → cell {NO} {f64} (stOut st′) (b′ + c′ * K′ + toℕ j) ≡ cell {NO} {f64} out₀ (b′ + c′ * K′ + toℕ j))
                                    × (∀ (j : Fin (length (sums W′))) (lt : sums₀ o′ + toℕ j < N) → at-tup (stCar st′) (sums₀ o′ + toℕ j) lt ≡ lookupV (sumsOf W′ (θOf o′) xs′ 0) j))
                × (how o′ ≡ paired → (∀ (lt : counter₀ o′ < NC) → at-tup (stCnt st′) (counter₀ o′) lt ≡ length xs′)
                                   × (∀ c′ → c′ < size (cells W′) → ∀ (j : Fin K′) → cell {NO} {f64} (stOut st′) (b′ + c′ * K′ + toℕ j) ≡ cell {NO} {f64} out₀ (b′ + c′ * K′ + toℕ j) +ℚ lookupV (of (output W′ (θOf o′)) xs′ c′) j)
                                   × (∀ {s more} (ps : sums W′ ≡ s ∷ more) q (lt : q < length xs′) → cell {NP} {index} (stPC st′) (pairs₀ o′ + q) ≡ cellOf (cells W′) (proj₂ (nthL xs′ q lt)) × cell {NP} {f64} (stPW st′) (pairs₀ o′ + q) ≡ headSum′ o′ ps (nthL xs′ q lt))))
               eqV ok″
        body-ok : StateOK st′ (rs ++ [ r ])
        body-ok = record
          { outside = λ k outAll → trans (hOut k (outAll m)) (outside S k outAll)
          ; slotsOK = λ {o′} m′ → goSlot o′ m′ (dec-slot-eq dj m′ m) }

    -- Dispatch `paired-ok` on `PairedForm`, matching `refl` on `how`, `sums`, and `keeps`.
    paired-ok : ∀ {I} (o : Slot) (c : I ⇒ I1) (w : I ⇒ F64) (y : I ⇒ TupObj (fields o))
                  (s : I ⇒ St) (x : ⟦ I ⟧ₒ) (rs : List Record) (r : Record)
              → o ∈ live → how o ≡ paired → ⟪ c ⟫ x ≡ true
              → keptBy o r ≡ (⟪ w ⟫ x , tupVal (fields o) (⟪ y ⟫ x)) ∷ []
              → (∀ {o′} → o′ ∈ live → o′ ≢ o → keptBy o′ r ≡ [])
              → length (slotVec o (rs ++ [ r ])) ≤ capOf a₀ o
              → (∀ {o′} → o′ ∈ live → budget o′ rs)
              → StateOK (⟪ s ⟫ x) rs
              → StateOK (⟪ AtPoint.keep z u v live (what o) o c w y s ⟫ x) (rs ++ [ r ])
    paired-ok (record { how = direct })  _ _ _ _ _ _ _ _ () _ _ _ _ _ _
    paired-ok (record { how = carried }) _ _ _ _ _ _ _ _ () _ _ _ _ _ _
    paired-ok o@(record { how = paired ; what = W@(written {sums = ss} {keeps = ks} cs ea en) })
              c w y s x rs r m hp hc match mis capLe budAll S =
      goForm (pairedOk (sub m) hp)
      where
        goForm : PairedForm W → StateOK (⟪ AtPoint.keep z u v live W o c w y s ⟫ x) (rs ++ [ r ])
        goForm (paired1 {s₁} {k₁} {k₂} refl refl endEq) =
          pairBody-ok o c w y s x rs r m refl refl hc match mis capLe budAll S
            false (π₁ ∘ eachₖ W (θ₀ o) w y) zeroF
            (cong (λ vv → lookupV vv zero) (MP.sem-eachₖ env θ W (θ₀ o) w y x))
            refl
            upd1
          where
            w₀ = ⟪ w ⟫ x ; y₀ = tupVal (fields o) (⟪ y ⟫ x) ; c₀ = cellOf (cells W) y₀ ; xs = slotVec o rs
            sv = vec-head {x = s₁} {more = []} refl (sumsOf W (θOf o) xs c₀)
            vv = headSum′ o refl (w₀ , y₀)
            upd1 : ∀ (j : Fin 2)
                 → lookupV (of (output W (θOf o)) xs c₀) j
                   +ℚ lookupList (vv ∷ (vv *ℚ (vv +ℚ (sv +ℚ sv))) ∷ []) j
                   ≡ lookupV (of (output W (θOf o)) (xs ++ [ (w₀ , y₀) ]) c₀) j
            upd1 j =
              trans (cong (_+ℚ lookupList (vv ∷ (vv *ℚ (vv +ℚ (sv +ℚ sv))) ∷ []) j) (of-paired1 W (θOf o) {s₁} refl refl endEq xs c₀ j))
                (trans (paired1-upd sv vv j)
                  (trans (cong (λ sv′ → if toℕ j ≡ᵇ 0 then sv′ else sv′ *ℚ sv′)
                               (sym (trans (cong (vec-head {x = s₁} {more = []} refl) (sumsOf-snoc-≡ W (θOf o) xs (w₀ , y₀) c₀ refl))
                                           (vec-head-snoc {x = s₁} {more = []} refl (sumsOf W (θOf o) xs c₀) (eachOf W (θOf o) (w₀ , y₀))))))
                         (sym (of-paired1 W (θOf o) {s₁} refl refl endEq (xs ++ [ (w₀ , y₀) ]) c₀ j))))
        goForm (paired2 {s₁} {s₂} {k₁} {k₂} {k₃} refl refl endEq) =
          pairBody-ok o c w y s x rs r m refl refl hc match mis capLe budAll S
            true (π₁ ∘ eachₖ W (θ₀ o) w y) (π₁ ∘ π₂ ∘ eachₖ W (θ₀ o) w y)
            (cong (λ vv → lookupV vv zero) (MP.sem-eachₖ env θ W (θ₀ o) w y x))
            refl
            upd2
          where
            w₀ = ⟪ w ⟫ x ; y₀ = tupVal (fields o) (⟪ y ⟫ x) ; c₀ = cellOf (cells W) y₀ ; xs = slotVec o rs
            sv = lookupV (sumsOf W (θOf o) xs c₀) zero
            mv = lookupV (sumsOf W (θOf o) xs c₀) (suc zero)
            vv = lookupV (eachOf W (θOf o) (w₀ , y₀)) zero
            m′ = lookupV (eachOf W (θOf o) (w₀ , y₀)) (suc zero)
            wxEq : ⟪ π₁ ∘ π₂ ∘ eachₖ W (θ₀ o) w y ⟫ x ≡ m′
            wxEq = cong (λ vv′ → lookupV vv′ (suc zero)) (MP.sem-eachₖ env θ W (θ₀ o) w y x)
            sSnoc = sumsOf-snoc-≡ W (θOf o) xs (w₀ , y₀) c₀ refl
            sv′Eq : lookupV (sumsOf W (θOf o) (xs ++ [ (w₀ , y₀) ]) c₀) zero ≡ sv +ℚ vv
            sv′Eq = trans (cong (λ u′ → lookupV u′ zero) sSnoc) (vec-head-snoc {x = s₁} {more = s₂ ∷ []} refl (sumsOf W (θOf o) xs c₀) (eachOf W (θOf o) (w₀ , y₀)))
            mv′Eq : lookupV (sumsOf W (θOf o) (xs ++ [ (w₀ , y₀) ]) c₀) (suc zero) ≡ mv +ℚ m′
            mv′Eq = trans (cong (λ u′ → lookupV u′ (suc zero)) sSnoc) (vec-second-snoc {x = s₁} {y = s₂} {more = []} refl (sumsOf W (θOf o) xs c₀) (eachOf W (θOf o) (w₀ , y₀)))
            upd2 : ∀ (j : Fin 3)
                 → lookupV (of (output W (θOf o)) xs c₀) j
                   +ℚ lookupList (vv ∷ (vv *ℚ (vv +ℚ (sv +ℚ sv))) ∷ ⟪ π₁ ∘ π₂ ∘ eachₖ W (θ₀ o) w y ⟫ x ∷ []) j
                   ≡ lookupV (of (output W (θOf o)) (xs ++ [ (w₀ , y₀) ]) c₀) j
            upd2 j =
              trans (cong₂ _+ℚ_ (of-paired2 W (θOf o) {s₁} {s₂} refl refl endEq xs c₀ j)
                                (cong (λ m″ → lookupList (vv ∷ (vv *ℚ (vv +ℚ (sv +ℚ sv))) ∷ m″ ∷ []) j) wxEq))
                (trans (paired2-upd sv mv vv m′ j)
                  (trans (cong₂ (λ s′ m″ → if toℕ j ≡ᵇ 0 then s′ else (if toℕ j ≡ᵇ 1 then s′ *ℚ s′ else m″))
                                (sym sv′Eq) (sym mv′Eq))
                         (sym (of-paired2 W (θOf o) {s₁} {s₂} refl refl endEq (xs ++ [ (w₀ , y₀) ]) c₀ j))))

    -- Unified 3-way `keep` correctness, eliminating `eYs : ys ≡ fields o` and
    -- `eW : subst Written eYs (asWritten o′) ≡ what o` by matching `refl`.
    keep-ok : ∀ {I ys} (o′ : Outputˢ ys) (o : Slot)
                (eYs : ys ≡ fields o) (eW : subst Written eYs (asWritten o′) ≡ what o)
                (c : I ⇒ I1) (w : I ⇒ F64) (y : I ⇒ TupObj ys) (s : I ⇒ St)
                (x : ⟦ I ⟧ₒ) (rs : List Record) (r : Record)
            → o ∈ live → ⟪ c ⟫ x ≡ true
            → keptBy o r ≡ (⟪ w ⟫ x , subst ORow eYs (tupVal ys (⟪ y ⟫ x))) ∷ []
            → (∀ {o″} → o″ ∈ live → o″ ≢ o → keptBy o″ r ≡ [])
            → budget o (rs ++ [ r ])
            → (∀ {o″} → o″ ∈ live → budget o″ rs)
            → StateOK (⟪ s ⟫ x) rs
            → StateOK (⟪ AtPoint.keep z u v live (asWritten o′) o c w y s ⟫ x) (rs ++ [ r ])
    keep-ok o′ o@(record { fields = fs ; what = W }) refl refl c w y s x rs r m hc match mis bud budAll S =
      goWay (how o) refl
      where
        goWay : ∀ wy → how o ≡ wy → StateOK (⟪ AtPoint.keep z u v live W o c w y s ⟫ x) (rs ++ [ r ])
        goWay direct  hd = direct-ok  o c w y s x rs r m hd hc match mis (proj₁ bud hd) S
        goWay carried hq = carried-ok o c w y s x rs r m hq hc match mis S
        goWay paired  hp = paired-ok  o c w y s x rs r m hp hc match mis (proj₂ bud hp) budAll S

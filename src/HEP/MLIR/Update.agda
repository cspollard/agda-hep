{-# OPTIONS --without-K --safe #-}

-- Lowers a core program to masked, branchless updates of the output tensors.
-- It is generic in the domain `I` of the values a term reads, in how an
-- expression is lowered there and in what `each` becomes, so that the kernel
-- body and the body of a per-object loop are lowered by one function.
module HEP.MLIR.Update where

open import Data.Bool.Base using (Bool; if_then_else_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_)
open import Data.String.Base using (String)

open import Syntax.Ty using (Obj) renaming (_×_ to _×ₒ_)

open import HEP.DSL.Types
open import HEP.DSL.Analysis using (Expr; Exprs)
open import Data.List.Base using () renaming (_++_ to _++ˡ_)
open import HEP.DSL.Variations using (Universe)
open import HEP.Backend.Plan
open import HEP.Core.Program
  using (Summary; moments; counts; Site; Program; skip; _&_; guard; scale; put; each)
open import HEP.MLIR.Sig
open import Syntax.Free ΣHEP using (_⇒_; _∘_; gen; !; π₁; π₂; ⟨_,_⟩)

record KernelCtx (w : Width) (I : Obj) : Set where
  constructor mkKCtx
  field
    kUniverse : Universe
    kMask     : I ⇒ MaskObj w
    kWeight   : I ⇒ NumObj w

open KernelCtx

-- A lowered fragment transforms the outputs, reading `I`.
KernelFn : Plan → ℕ → Obj → Set
KernelFn p n I = (I ×ₒ OutObj p n) ⇒ OutObj p n

HistFn : Plan → Obj → Set
HistFn p I = (I ×ₒ HistObj p) ⇒ HistObj p

private
  idxC : ∀ {A} → ℕ → A ⇒ IDX
  idxC n = gen (constIdx n) ∘ !

-- Accumulate one fill (or one batch of fills) into slot `(v, h)`.
-- An axis with no bins has no cells.
accum : ∀ {I} (w : Width) (p : Plan) (v h : ℕ) → Axis
      → I ⇒ MaskObj w → I ⇒ NumObj w → I ⇒ NumObj w → HistFn p I
accum w p v h (mkAxis zero    _  _)  _    _   _   = π₂
accum {I} w p v h x@(mkAxis (suc _) _ _) mask wgt obs = go w mask wgt obs
  where
    go : (w : Width)
       → I ⇒ MaskObj w → I ⇒ NumObj w → I ⇒ NumObj w → HistFn p I
    go one mask wgt obs =
      gen (histAccum (nVarSlots p) (nHistSlots p) (nBinSlots p))
        ∘ ⟨ π₂ , ⟨ idxC v , ⟨ idxC h , ⟨ gen (binIndex x) ∘ (obs ∘ π₁)
            , ⟨ mask ∘ π₁ , ⟨ wgt ∘ π₁ , obs ∘ π₁ ⟩ ⟩ ⟩ ⟩ ⟩ ⟩
    go (batch B) mask wgt obs =
      gen (histAccumBatch B (nVarSlots p) (nHistSlots p) (nBinSlots p) x)
        ∘ ⟨ π₂ , ⟨ idxC v , ⟨ idxC h , ⟨ mask ∘ π₁ , ⟨ wgt ∘ π₁ , obs ∘ π₁ ⟩ ⟩ ⟩ ⟩ ⟩

-- Accumulate into one of the two outputs, leaving the other alone.
putHist : ∀ {I} (w : Width) (p : Plan) (n : ℕ) → String → Axis → I ⇒ NumObj w
        → KernelCtx w I → KernelFn p n I
putHist w p n path x obs ctx =
  ⟨ accum w p (findVarIdx (kUniverse ctx) (planVars p)) (findHistIdx path (planHists p))
          x (kMask ctx) (kWeight ctx) obs
      ∘ ⟨ π₁ , π₁ ∘ π₂ ⟩
  , π₂ ∘ π₂ ⟩

putCut : ∀ {I} (w : Width) (p : Plan) (n row : ℕ) → I ⇒ MaskObj w
       → KernelCtx w I → KernelFn p n I
putCut w p n k passes ctx =
  ⟨ π₁ ∘ π₂
  , gen (cutAccum w (nVarSlots p) n)
      ∘ ⟨ π₂ ∘ π₂ , ⟨ idxC (findVarIdx (kUniverse ctx) (planVars p)) , ⟨ idxC k
          , ⟨ kMask ctx ∘ π₁ , ⟨ passes ∘ π₁ , kWeight ctx ∘ π₁ ⟩ ⟩ ⟩ ⟩ ⟩ ⟩

-- `needed s site`: must this output be filled in the current universe?
-- Each summary has its own accumulation primitive; everything else about a
-- program is masks, weights and loops.
module _ {Γ : Schema} (w : Width) (p : Plan) (n : ℕ)
         (needed : (s : Summary) → Site s → Universe → Bool) {I : Obj}
         (lower : Universe → ∀ {τ} → Expr Γ τ → I ⇒ ValObj w τ)
         (loop : ∀ {fs vs} → Ref Γ (objs fs) → Exprs Γ vs
               → Program (inner fs (vars vs ++ˡ Γ))
               → KernelCtx w I → KernelFn p n I) where

  lowerIn : Program Γ → KernelCtx w I → KernelFn p n I
  lowerIn skip        ctx = π₂
  lowerIn (a & b)     ctx = lowerIn b ctx ∘ ⟨ π₁ , lowerIn a ctx ⟩
  lowerIn (guard c a) ctx =
    lowerIn a (record ctx { kMask = gen (andI w) ∘ ⟨ kMask ctx , lower (kUniverse ctx) c ⟩ })
  lowerIn (scale v a) ctx =
    lowerIn a (record ctx { kWeight = gen (mulF w) ∘ ⟨ kWeight ctx , lower (kUniverse ctx) v ⟩ })
  lowerIn (put moments (path , x) e) ctx =
    if needed moments (path , x) (kUniverse ctx)
    then putHist w p n path x (lower (kUniverse ctx) e) ctx else π₂
  lowerIn (put counts k c) ctx =
    if needed counts k (kUniverse ctx)
    then putCut w p n k (lower (kUniverse ctx) c) ctx else π₂
  lowerIn (each c es a) ctx = loop c es a ctx

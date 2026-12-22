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

-- A lowered fragment transforms the outputs and the scratch, reading `I` and
-- which totals of the scratch are the current event's.
KernelFn : Plan → ℕ → Scratch → Obj → Set
KernelFn p n s I = ((I ×ₒ Here) ×ₒ StateObj p n s) ⇒ StateObj p n s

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

-- The histogram tensor and the scratch.
EventObj : Plan → ℕ → Obj
EventObj p L = HistObj p ×ₒ (TotalTensor L (nVarSlots p) (nHistSlots p) (nBinSlots p)
                             ×ₒ StampTensor L (nVarSlots p) (nHistSlots p) (nBinSlots p))

-- The same through the scratch, for a histogram summed per event.
accumEvent : ∀ {I} (w : Width) (p : Plan) (L v h : ℕ) → Axis
           → I ⇒ MaskObj w → I ⇒ NumObj w → I ⇒ NumObj w
           → ((I ×ₒ Here) ×ₒ EventObj p L) ⇒ EventObj p L
accumEvent w p L v h (mkAxis zero    _  _)  _    _   _   = π₂
accumEvent {I} w p L v h x@(mkAxis (suc _) _ _) mask wgt obs = go w mask wgt obs
  where
    go : (w : Width) → I ⇒ MaskObj w → I ⇒ NumObj w → I ⇒ NumObj w
       → ((I ×ₒ Here) ×ₒ EventObj p L) ⇒ EventObj p L
    go one mask wgt obs =
      gen (eventAccum L (nVarSlots p) (nHistSlots p) (nBinSlots p))
        ∘ ⟨ π₂ , ⟨ π₂ ∘ π₁ , ⟨ idxC v , ⟨ idxC h , ⟨ gen (binIndex x) ∘ (obs ∘ π₁ ∘ π₁)
            , ⟨ mask ∘ π₁ ∘ π₁ , ⟨ wgt ∘ π₁ ∘ π₁ , obs ∘ π₁ ∘ π₁ ⟩ ⟩ ⟩ ⟩ ⟩ ⟩ ⟩
    go (batch B) mask wgt obs =
      gen (eventAccumBatch B L (nVarSlots p) (nHistSlots p) (nBinSlots p) x)
        ∘ ⟨ π₂ , ⟨ π₂ ∘ π₁ , ⟨ idxC v , ⟨ idxC h
            , ⟨ mask ∘ π₁ ∘ π₁ , ⟨ wgt ∘ π₁ ∘ π₁ , obs ∘ π₁ ∘ π₁ ⟩ ⟩ ⟩ ⟩ ⟩ ⟩

-- Accumulate into one of the two outputs, leaving the other alone.
putFills putEvents putHist
  : ∀ {I} (w : Width) (p : Plan) (n : ℕ) (s : Scratch) → String → Axis → I ⇒ NumObj w
  → KernelCtx w I → KernelFn p n s I

-- Squares each fill.
putFills w p n s path x obs ctx =
  ⟨ ⟨ accum w p (findVarIdx (kUniverse ctx) (planVars p)) (findHistIdx path (planHists p))
            x (kMask ctx) (kWeight ctx) obs
        ∘ ⟨ π₁ ∘ π₁ , π₁ ∘ π₁ ∘ π₂ ⟩
    , π₂ ∘ π₁ ∘ π₂ ⟩
  , π₂ ∘ π₂ ⟩

-- Squares the event's total.
putEvents w p n none           path x obs ctx = π₂
putEvents w p n (perEvent L f) path x obs ctx =
  ⟨ ⟨ π₁ ∘ π₁ , π₂ ⟩ , π₂ ∘ π₁ ⟩
    ∘ ⟨ accumEvent w p L (findVarIdx (kUniverse ctx) (planVars p))
                   (findHistIdx path (planHists p)) x (kMask ctx) (kWeight ctx) obs
          ∘ ⟨ π₁ , ⟨ π₁ ∘ π₁ ∘ π₂ , π₂ ∘ π₂ ⟩ ⟩
      , π₂ ∘ π₁ ∘ π₂ ⟩

putHist w p n s path x obs ctx =
  if marks s path then putEvents w p n s path x obs ctx else putFills w p n s path x obs ctx

putCut : ∀ {I} (w : Width) (p : Plan) (n : ℕ) (s : Scratch) (row : ℕ) → I ⇒ MaskObj w
       → KernelCtx w I → KernelFn p n s I
putCut w p n s k passes ctx =
  ⟨ ⟨ π₁ ∘ π₁ ∘ π₂
    , gen (cutAccum w (nVarSlots p) n)
        ∘ ⟨ π₂ ∘ π₁ ∘ π₂ , ⟨ idxC (findVarIdx (kUniverse ctx) (planVars p)) , ⟨ idxC k
            , ⟨ kMask ctx ∘ π₁ ∘ π₁ , ⟨ passes ∘ π₁ ∘ π₁ , kWeight ctx ∘ π₁ ∘ π₁ ⟩ ⟩ ⟩ ⟩ ⟩ ⟩
  , π₂ ∘ π₂ ⟩

-- `needed s site`: must this output be filled in the current universe?
-- Each summary has its own accumulation primitive; everything else about a
-- program is masks, weights and loops.
module _ {Γ : Schema} (w : Width) (p : Plan) (n : ℕ) (s : Scratch)
         (needed : (s : Summary) → Site s → Universe → Bool) {I : Obj}
         (lower : Universe → ∀ {τ} → Expr Γ τ → I ⇒ ValObj w τ)
         (loop : ∀ {fs vs} → Ref Γ (objs fs) → Exprs Γ vs
               → Program (inner fs (vars vs ++ˡ Γ))
               → KernelCtx w I → KernelFn p n s I) where

  lowerIn : Program Γ → KernelCtx w I → KernelFn p n s I
  lowerIn skip        ctx = π₂
  lowerIn (a & b)     ctx = lowerIn b ctx ∘ ⟨ π₁ , lowerIn a ctx ⟩
  lowerIn (guard c a) ctx =
    lowerIn a (record ctx { kMask = gen (andI w) ∘ ⟨ kMask ctx , lower (kUniverse ctx) c ⟩ })
  lowerIn (scale v a) ctx =
    lowerIn a (record ctx { kWeight = gen (mulF w) ∘ ⟨ kWeight ctx , lower (kUniverse ctx) v ⟩ })
  lowerIn (put moments (path , x) e) ctx =
    if needed moments (path , x) (kUniverse ctx)
    then putHist w p n s path x (lower (kUniverse ctx) e) ctx else π₂
  lowerIn (put counts k c) ctx =
    if needed counts k (kUniverse ctx)
    then putCut w p n s k (lower (kUniverse ctx) c) ctx else π₂
  lowerIn (each c es a) ctx = loop c es a ctx

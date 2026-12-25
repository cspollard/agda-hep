{-# OPTIONS --without-K --safe #-}

-- Lowers a core program to masked, branchless updates of the output tensors.
-- It is generic in a `Scope`: how a schema's columns are read from the domain of
-- a term, and what `each` becomes there. So the kernel body and the body of a
-- per-object loop are lowered by one function. `bind` computes its values once,
-- into a wider domain, and lowers the body in the scope extended by them.
module HEP.MLIR.Update where

open import Data.Bool.Base using (Bool; if_then_else_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_)
open import Data.String.Base using (String)

open import Syntax.Ty using (Obj) renaming (_×_ to _×ₒ_)

open import HEP.DSL.Types
open import HEP.DSL.Analysis using (Expr; Exprs; done; _≔_⨾_)
open import Data.List.Base using () renaming (_++_ to _++ˡ_)
open import HEP.DSL.Point using (Point)
open import HEP.Backend.Plan
open import HEP.Core.Program
  using (Summary; moments; counts; Site; Program; skip; _&_; onlyIf; scale; put; forObjects; define)
open import HEP.MLIR.Sig
open import Syntax.Free ΣHEP using (_⇒_; _∘_; gen; !; π₁; π₂; ⟨_,_⟩)

record KernelCtx (I : Obj) : Set where
  constructor mkKCtx
  field
    kUniverse : Point
    kMask     : I ⇒ I1
    kWeight   : I ⇒ F64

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

-- Accumulate one fill into slot `(v, h)`. An axis with no bins has no cells.
accum : ∀ {I} (p : Plan) (v h : ℕ) → Axis → I ⇒ I1 → I ⇒ F64 → I ⇒ F64 → HistFn p I
accum p v h (mkAxis zero    _  _)  _    _   _   = π₂
accum p v h x@(mkAxis (suc _) _ _) mask wgt obs =
  gen (histAccum (nVarSlots p) (nHistSlots p) (nBinSlots p))
    ∘ ⟨ π₂ , ⟨ idxC v , ⟨ idxC h , ⟨ gen (binIndex x) ∘ (obs ∘ π₁)
        , ⟨ mask ∘ π₁ , ⟨ wgt ∘ π₁ , obs ∘ π₁ ⟩ ⟩ ⟩ ⟩ ⟩ ⟩

-- The histogram tensor and the scratch.
EventObj : Plan → Obj
EventObj p = HistObj p ×ₒ (TotalTensor (nVarSlots p) (nHistSlots p) (nBinSlots p)
                           ×ₒ StampTensor (nVarSlots p) (nHistSlots p) (nBinSlots p))

-- The same through the scratch, for a histogram summed per event.
accumEvent : ∀ {I} (p : Plan) (v h : ℕ) → Axis → I ⇒ I1 → I ⇒ F64 → I ⇒ F64
           → ((I ×ₒ Here) ×ₒ EventObj p) ⇒ EventObj p
accumEvent p v h (mkAxis zero    _  _)  _    _   _   = π₂
accumEvent p v h x@(mkAxis (suc _) _ _) mask wgt obs =
  gen (eventAccum (nVarSlots p) (nHistSlots p) (nBinSlots p))
    ∘ ⟨ π₂ , ⟨ π₂ ∘ π₁ , ⟨ idxC v , ⟨ idxC h , ⟨ gen (binIndex x) ∘ (obs ∘ π₁ ∘ π₁)
        , ⟨ mask ∘ π₁ ∘ π₁ , ⟨ wgt ∘ π₁ ∘ π₁ , obs ∘ π₁ ∘ π₁ ⟩ ⟩ ⟩ ⟩ ⟩ ⟩ ⟩

-- Accumulate into one of the two outputs, leaving the other alone.
putFills putEvents putHist
  : ∀ {I} (p : Plan) (n : ℕ) (s : Scratch) → String → Axis → I ⇒ F64
  → KernelCtx I → KernelFn p n s I

-- Squares each fill.
putFills p n s path x obs ctx =
  ⟨ ⟨ accum p (findVarIdx (kUniverse ctx) (planVars p)) (findHistIdx path (planHists p))
            x (kMask ctx) (kWeight ctx) obs
        ∘ ⟨ π₁ ∘ π₁ , π₁ ∘ π₁ ∘ π₂ ⟩
    , π₂ ∘ π₁ ∘ π₂ ⟩
  , π₂ ∘ π₂ ⟩

-- Squares the event's total.
putEvents p n none         path x obs ctx = π₂
putEvents p n (perEvent f) path x obs ctx =
  ⟨ ⟨ π₁ ∘ π₁ , π₂ ⟩ , π₂ ∘ π₁ ⟩
    ∘ ⟨ accumEvent p (findVarIdx (kUniverse ctx) (planVars p))
                   (findHistIdx path (planHists p)) x (kMask ctx) (kWeight ctx) obs
          ∘ ⟨ π₁ , ⟨ π₁ ∘ π₁ ∘ π₂ , π₂ ∘ π₂ ⟩ ⟩
      , π₂ ∘ π₁ ∘ π₂ ⟩

putHist p n s path x obs ctx =
  if marks s path then putEvents p n s path x obs ctx else putFills p n s path x obs ctx

putCut : ∀ {I} (p : Plan) (n : ℕ) (s : Scratch) (row : ℕ) → I ⇒ I1
       → KernelCtx I → KernelFn p n s I
putCut p n s k passes ctx =
  ⟨ ⟨ π₁ ∘ π₁ ∘ π₂
    , gen (cutAccum (nVarSlots p) n)
        ∘ ⟨ π₂ ∘ π₁ ∘ π₂ , ⟨ idxC (findVarIdx (kUniverse ctx) (planVars p)) , ⟨ idxC k
            , ⟨ kMask ctx ∘ π₁ ∘ π₁ , ⟨ passes ∘ π₁ ∘ π₁ , kWeight ctx ∘ π₁ ∘ π₁ ⟩ ⟩ ⟩ ⟩ ⟩ ⟩
  , π₂ ∘ π₂ ⟩

-- A tuple of values, computed where the program is bound.
lowerAll : ∀ {Γ I vs} → (Point → ∀ {τ} → Expr Γ τ → I ⇒ ValObj τ)
         → Point → Exprs Γ vs → I ⇒ TupObj vs
lowerAll lower u done         = !
lowerAll lower u (_ ≔ e ⨾ es) = ⟨ lower u e , lowerAll lower u es ⟩

-- The same mask and weight, read from a domain with more in it.
weaken : ∀ {I X} → KernelCtx I → KernelCtx (I ×ₒ X)
weaken ctx = mkKCtx (kUniverse ctx) (kMask ctx ∘ π₁) (kWeight ctx ∘ π₁)

-- How programs on each schema are lowered: `Cols Γ I` says how the columns of
-- `Γ` are read from `I`.
record Scope (p : Plan) (n : ℕ) (s : Scratch) : Set₁ where
  field
    Cols   : Schema → Obj → Set
    lower  : ∀ {Γ I} → Cols Γ I → Point → ∀ {τ} → Expr Γ τ → I ⇒ ValObj τ
    loop   : ∀ {Γ I fs vs m} → Cols Γ I → Ref Γ (objs m fs) → Exprs Γ vs
           → Program (inner fs (vars vs ++ˡ Γ))
           → KernelCtx I → KernelFn p n s I
    extend : ∀ {Γ I} vs → Cols Γ I → Cols (vars vs ++ˡ Γ) (I ×ₒ TupObj vs)

-- `needed s site`: must this output be filled at the current point?
-- Each summary has its own accumulation primitive; everything else about a
-- program is masks, weights, bindings and loops.
module _ {p : Plan} {n : ℕ} {s : Scratch}
         (needed : (s : Summary) → Site s → Point → Bool) (S : Scope p n s) where
  open Scope S

  lowerIn : ∀ {Γ I} → Cols Γ I → Program Γ → KernelCtx I → KernelFn p n s I
  lowerIn σ skip        ctx = π₂
  lowerIn σ (a & b)     ctx = lowerIn σ b ctx ∘ ⟨ π₁ , lowerIn σ a ctx ⟩
  lowerIn σ (onlyIf c a) ctx =
    lowerIn σ a
      (record ctx { kMask = gen andI ∘ ⟨ kMask ctx , lower σ (kUniverse ctx) c ⟩ })
  lowerIn σ (scale v a) ctx =
    lowerIn σ a
      (record ctx { kWeight = gen mulF ∘ ⟨ kWeight ctx , lower σ (kUniverse ctx) v ⟩ })
  lowerIn σ (put moments (path , x) e) ctx =
    if needed moments (path , x) (kUniverse ctx)
    then putHist p n s path x (lower σ (kUniverse ctx) e) ctx else π₂
  lowerIn σ (put counts k c) ctx =
    if needed counts k (kUniverse ctx)
    then putCut p n s k (lower σ (kUniverse ctx) c) ctx else π₂
  lowerIn σ (forObjects c es a) ctx = loop σ c es a ctx
  lowerIn σ (define {vs = vs} es a) ctx =
    lowerIn (extend vs σ) a (weaken ctx)
      ∘ ⟨ ⟨ ⟨ π₁ ∘ π₁ , lowerAll (lower σ) (kUniverse ctx) es ∘ π₁ ∘ π₁ ⟩ , π₂ ∘ π₁ ⟩ , π₂ ⟩

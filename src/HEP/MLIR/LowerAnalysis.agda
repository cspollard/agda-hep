{-# OPTIONS --without-K --safe #-}

-- Lowers `HEP.DSL.Analysis` expressions directly into `agda-mlir`'s
-- `Syntax.Free ΣHEP` and emits real SSA-named MLIR functions via `Codegen.Emit`.
module HEP.MLIR.LowerAnalysis where

open import Data.Bool.Base using (true; false)
open import Data.List.Base using ([]; _∷_)
open import Data.String.Base using (String)

open import Syntax.Ty using (Obj; _×_)
open import Codegen.Emit using (module Emit)

open import HEP.DSL.Analysis using (Expr)
open import HEP.DSL.Algebra using (ExprAlg; foldExpr)
open import HEP.MLIR.Sig
  using (ΣHEP; F64; I1; printHEP; constF64; constI1;
         addF64; mulF64; selectF64; cmpGeF64; andI1; notI1)
open import Syntax.Free ΣHEP using (_⇒_; id; _∘_; gen; !; π₁; π₂; ⟨_,_⟩)

open Emit printHEP using (func; render)

-- Event input object for lowering `HEP.DSL.Analysis.Expr`:
--   (pt, njets, passTrig, isBarrel) : F64 × F64 × I1 × I1
EventObj : Obj
EventObj = F64 × F64 × I1 × I1

-- Compile any `Expr` to a real `agda-mlir` `Free ΣHEP` morphism!
lowerExprAlg : ExprAlg (EventObj ⇒ F64)
lowerExprAlg = record
  { onLitN   = λ n → gen (constF64 n) ∘ !
  ; onPt     = π₁
  ; onNJets  = π₁ ∘ π₂
  ; onAdd    = λ a b → gen addF64 ∘ ⟨ a , b ⟩
  ; onMul    = λ a b → gen mulF64 ∘ ⟨ a , b ⟩
  ; onLitB   = λ { true  → gen (constF64 1) ∘ !
                 ; false → gen (constF64 0) ∘ ! }
  ; onTrig   = gen selectF64 ∘ ⟨ π₁ ∘ π₂ ∘ π₂ , ⟨ gen (constF64 1) ∘ ! , gen (constF64 0) ∘ ! ⟩ ⟩
  ; onBarrel = gen selectF64 ∘ ⟨ π₂ ∘ π₂ ∘ π₂ , ⟨ gen (constF64 1) ∘ ! , gen (constF64 0) ∘ ! ⟩ ⟩
  ; onGe     = λ a b →
                 let cmp = gen cmpGeF64 ∘ ⟨ a , b ⟩
                 in gen selectF64 ∘ ⟨ cmp , ⟨ gen (constF64 1) ∘ ! , gen (constF64 0) ∘ ! ⟩ ⟩
  ; onEqN    = λ a b →
                 let ge1 = gen cmpGeF64 ∘ ⟨ a , b ⟩
                     ge2 = gen cmpGeF64 ∘ ⟨ b , a ⟩
                     eq  = gen andI1 ∘ ⟨ ge1 , ge2 ⟩
                 in gen selectF64 ∘ ⟨ eq , ⟨ gen (constF64 1) ∘ ! , gen (constF64 0) ∘ ! ⟩ ⟩
  ; onAnd    = λ a b → gen mulF64 ∘ ⟨ a , b ⟩
  ; onNot    = λ a →
                 let isZ = gen cmpGeF64 ∘ ⟨ gen (constF64 0) ∘ ! , a ⟩
                 in gen selectF64 ∘ ⟨ isZ , ⟨ gen (constF64 1) ∘ ! , gen (constF64 0) ∘ ! ⟩ ⟩
  ; onIte    = λ c t f →
                 let cNZ = gen notI1 ∘ (gen cmpGeF64 ∘ ⟨ gen (constF64 0) ∘ ! , c ⟩)
                 in gen selectF64 ∘ ⟨ cNZ , ⟨ t , f ⟩ ⟩
  }

lowerExpr : Expr → (EventObj ⇒ F64)
lowerExpr = foldExpr lowerExprAlg

emitExprMLIR : String → Expr → String
emitExprMLIR name e = render (func name EventObj F64 (lowerExpr e) ∷ [])

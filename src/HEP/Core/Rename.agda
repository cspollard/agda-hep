{-# OPTIONS --without-K --safe #-}

-- Renamings act on core programs as they do on analyses (`HEP.DSL.Rename`).
-- What that means is `HEP.Semantics.Rename.run-rename`.
module HEP.Core.Rename where

open import HEP.DSL.Types
open import HEP.DSL.Rename
open import HEP.Core.Program

private variable
  Γ Δ : Schema

renameᵖ : Ren Γ Δ → Program Δ → Program Γ
renameᵖ ρ skip        = skip
renameᵖ ρ (a & b)     = renameᵖ ρ a & renameᵖ ρ b
renameᵖ ρ (onlyIf c a) = onlyIf (rename ρ c) (renameᵖ ρ a)
renameᵖ ρ (scale v a) = scale (rename ρ v) (renameᵖ ρ a)
renameᵖ ρ (put moments site e) = put moments site (rename ρ e)
renameᵖ ρ (put counts k e)     = put counts k (rename ρ e)
renameᵖ ρ (forObjects {fs} {vs} c es a) =
  forObjects (source (ren ρ c)) (renames ρ es) (renameᵖ (innerʳ fs (underʳ vs ρ)) a)
renameᵖ ρ (define {vs} es a) = define (renames ρ es) (renameᵖ (underʳ vs ρ) a)

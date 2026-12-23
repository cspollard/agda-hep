{-# OPTIONS --without-K --safe #-}

-- What a systematic variation can change, read off the syntax.
--
-- A variation that no expression of an analysis depends on leaves every
-- well-behaved fold over it unchanged, and one that no cut or scale factor
-- depends on leaves unchanged every fold that ignores observables
-- (`HEP.Semantics.Dependence`). Backends need not compute such copies again.
--
-- A variation `v` reaches the histogram at path `h` if the part of the analysis
-- that fills `h` (`slice`) depends on `v`.
module HEP.DSL.Dependence where

open import Data.Bool.Base using (Bool; false; _∨_; if_then_else_)
open import Data.List.Base using (List; []; _∷_; map; filterᵇ)
open import Data.Nat.Base using (ℕ; _≡ᵇ_)
open import Data.Product.Base using (_×_; _,_; proj₁)
open import Data.String.Base using (String)
import Data.String.Properties as StrP
open import Relation.Nullary.Decidable.Core using (does)

open import HEP.DSL.Types using (Schema; joinPath)
open import HEP.DSL.Analysis
open import HEP.DSL.Arrow using (valuesOf)

-- Can the value of `e` differ from nominal when `v` is active? The shifted
-- side of a `varied` for another variation is never evaluated, so it does not
-- count.
uses    : ∀ {Γ τ} → ℕ → Expr Γ τ → Bool
usesAll : ∀ {Γ fs} → ℕ → Exprs Γ fs → Bool
uses v (col _)        = false
uses v (lit _)        = false
uses v (litB _)       = false
uses v (add a b)      = uses v a ∨ uses v b
uses v (mul a b)      = uses v a ∨ uses v b
uses v (ge a b)       = uses v a ∨ uses v b
uses v (eqN a b)      = uses v a ∨ uses v b
uses v (andB a b)     = uses v a ∨ uses v b
uses v (orB a b)      = uses v a ∨ uses v b
uses v (notB a)       = uses v a
uses v (ite c t f)    = uses v c ∨ uses v t ∨ uses v f
uses v (varied u a b) = (v ≡ᵇ u) ∨ uses v a
uses v (fold _ items start step result) =
  usesAll v items ∨ usesAll v start ∨ usesAll v step ∨ uses v result

usesAll v done         = false
usesAll v (n ≔ e ⨾ es) = uses v e ∨ usesAll v es

sameHist : String → String → Bool
sameHist p h = does (p StrP.≟ h)

-- Does `a`, placed at channel path `p`, fill the histogram `h` anywhere?
fills : ∀ {Γ} → String → String → Analysis Γ → Bool
fills h p empty          = false
fills h p (a ∥ b)        = fills h p a ∨ fills h p b
fills h p (channel s a)  = fills h (joinPath p s) a
fills h p (guard c a)    = fills h p a
fills h p (tally n c)    = false
fills h p (withSF k w a) = fills h p a
fills h p (hist1D n x e) = sameHist (joinPath p n) h
fills h p (each c es a)  = fills h p a
fills h p (bind es a)    = fills h p a
fills h p (along f a)    = fills h p a

-- Does a cut or scale factor anywhere in `a` depend on `v`? These decide which
-- events are kept and with what weight.
selects : ∀ {Γ} → ℕ → Analysis Γ → Bool
selects v empty          = false
selects v (a ∥ b)        = selects v a ∨ selects v b
selects v (channel s a)  = selects v a
selects v (guard c a)    = uses v c ∨ selects v a
selects v (tally n c)    = uses v c
selects v (withSF k w a) = uses v w ∨ selects v a
selects v (hist1D n x e) = false
-- A cut in the body may read a bound value, so those count as cuts.
selects v (each c es a)  = usesAll v es ∨ selects v a
selects v (bind es a)    = usesAll v es ∨ selects v a
selects v (along f a)    = usesAll v (valuesOf f) ∨ selects v a

-- Does an observable anywhere in `a` depend on `v`?
observes : ∀ {Γ} → ℕ → Analysis Γ → Bool
observes v empty          = false
observes v (a ∥ b)        = observes v a ∨ observes v b
observes v (channel s a)  = observes v a
observes v (guard c a)    = observes v a
observes v (tally n c)    = false
observes v (withSF k w a) = observes v a
observes v (hist1D n x e) = uses v e
observes v (each c es a)  = observes v a
observes v (bind es a)    = observes v a
observes v (along f a)    = observes v a

-- Does any expression of `a` depend on `v`?
mentions : ∀ {Γ} → ℕ → Analysis Γ → Bool
mentions v a = selects v a ∨ observes v a

-- The part of `a` that fills the histogram `h`: the other fills are removed,
-- with the cuts and scale factors that guard only them.
slice : ∀ {Γ} → String → String → Analysis Γ → Analysis Γ
slice h p empty          = empty
slice h p (a ∥ b)        = slice h p a ∥ slice h p b
slice h p (channel s a)  = channel s (slice h (joinPath p s) a)
slice h p (guard c a)    = if fills h p a then guard c (slice h p a) else empty
slice h p (tally n c)    = empty
slice h p (withSF k w a) = if fills h p a then withSF k w (slice h p a) else empty
slice h p (hist1D n x e) =
  if sameHist (joinPath p n) h then hist1D n x e else empty
slice h p (each c es a)  = if fills h p a then each c es (slice h p a) else empty
slice h p (bind es a)    = if fills h p a then bind es (slice h p a) else empty
slice h p (along f a)    = if fills h p a then along f (slice h p a) else empty

-- Can variation `v` change histogram `h` of `a`?
reaches : ∀ {Γ} → Analysis Γ → ℕ → String → Bool
reaches a v h = mentions v (slice h "" a)

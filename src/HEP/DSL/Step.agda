{-# OPTIONS --without-K --safe #-}

-- Flows: what reads a row, records things, and may pass rows on
-- (`docs/Language.md`). `Flow Γ nothing` is `Analysis Γ`: it only records.
-- `Flow Γ (just Δ)`, also called `Step Γ Δ`, may pass on rows of `Δ` as well:
-- `pass` passes on the row it reads. Both are terms of the free presheaf
-- (`HEP.Category.FreePresheaf`) over the generators of `HEP.DSL.Generators`;
-- only the leaves differ. So the notation of `HEP.DSL.Analysis` (`guard`,
-- `withSF`, `each`, `∥`, …) builds both.
--
-- `k ⨾ l` puts `l` wherever `k` passes a row on. Its laws are equalities of
-- syntax. The `do`-notation of `HEP.DSL.Surface` builds steps with it.
--
-- `HEP.Semantics.Step` has what flows mean, and the laws that need it.
module HEP.DSL.Step where

open import Data.Empty using (⊥; ⊥-elim-irr)
open import Data.Bool.Base using (T)
open import Data.List.Base using (_∷_)
open import Data.Maybe.Base using (Maybe; just; nothing; is-just)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.String.Base using (String)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂)

open import HEP.Category.FreePresheaf using (module Free)
open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Analysis public using (along)
open import HEP.DSL.Generators
open import HEP.DSL.Show using (showExpr)
open import HEP.DSL.Arrow
open FreeAnalyses using (_⇒ˢ_; actˢ)

private
  open module Generic {L : Schema → Set} = Free Gens L using (leaf; act)
  variable
    Γ Δ Θ Λ : Schema
    o       : Maybe Schema
    τ       : BTy

------------------------------------------------------------------------
-- The type
------------------------------------------------------------------------

-- What a flow may end in: a record and, if it has an output, the row passed on.
End : Maybe Schema → Schema → Set
End nothing  X = Leaf X
End (just Δ) X = Leaf X ⊎ (X ≡ Δ)

Flow : Schema → Maybe Schema → Set
Flow Γ o = Free.Term Gens (End o) Γ

Step : Schema → Schema → Set
Step Γ Δ = Flow Γ (just Δ)

pattern pass = leaf (inj₂ refl)

-- An analysis beside what follows: it passes nothing on.
aside : Analysis Γ → Step Γ Δ
aside empty     = empty
aside (a ∥ b)   = aside a ∥ aside b
aside (leaf l)  = leaf (inj₁ l)
aside (act g a) = act g (aside a)

------------------------------------------------------------------------
-- Composition
------------------------------------------------------------------------

private
  emit : ∀ o → Leaf Γ → Flow Γ o
  emit nothing  l = leaf l
  emit (just _) l = leaf (inj₁ l)

infixr 5 _⨾_

-- `l` wherever `k` passes a row on.
_⨾_ : Step Γ Δ → Flow Δ o → Flow Γ o
empty             ⨾ l = empty
(a ∥ b)           ⨾ l = (a ⨾ l) ∥ (b ⨾ l)
_⨾_ {o = o} (leaf (inj₁ x)) l = emit o x
pass              ⨾ l = l
act g k           ⨾ l = act g (k ⨾ l)

⨾-identityˡ : (l : Flow Γ o) → pass ⨾ l ≡ l
⨾-identityˡ l = refl

⨾-identityʳ : (k : Step Γ Δ) → k ⨾ pass ≡ k
⨾-identityʳ empty           = refl
⨾-identityʳ (a ∥ b)         = cong₂ _∥_ (⨾-identityʳ a) (⨾-identityʳ b)
⨾-identityʳ (leaf (inj₁ x)) = refl
⨾-identityʳ pass            = refl
⨾-identityʳ (act g k)       = cong (act g) (⨾-identityʳ k)

⨾-assoc : (k : Step Γ Δ) (l : Step Δ Θ) (m : Flow Θ o) → (k ⨾ l) ⨾ m ≡ k ⨾ (l ⨾ m)
⨾-assoc empty           l m = refl
⨾-assoc (a ∥ b)         l m = cong₂ _∥_ (⨾-assoc a l m) (⨾-assoc b l m)
⨾-assoc (leaf (inj₁ x)) l m = refl
⨾-assoc pass            l m = refl
⨾-assoc (act g k)       l m = cong (act g) (⨾-assoc k l m)

-- What follows an analysis that is beside the way is dropped.
aside-⨾ : (a : Analysis Γ) (b : Analysis Δ) → aside a ⨾ b ≡ a
aside-⨾ empty     b = refl
aside-⨾ (a ∥ c)   b = cong₂ _∥_ (aside-⨾ a b) (aside-⨾ c b)
aside-⨾ (leaf l)  b = refl
aside-⨾ (act g a) b = cong (act g) (aside-⨾ a b)

------------------------------------------------------------------------
-- The usual steps
------------------------------------------------------------------------

-- The cut, the weight and the arrow, to compose with `⨾`.
whereˢ : Expr Γ bool → Step Γ Γ
whereˢ c = guard c pass

weighˢ : String → Expr Γ num → Step Γ Γ
weighˢ s w = withSF s w pass

arrˢ : Γ ⇒ Δ → Step Γ Δ
arrˢ f = along f pass

-- One more scalar column, under a name that may hide an old one.
letˢ : (n : String) → Expr Γ τ → Step Γ (n ∶ τ ∷ Γ)
letˢ n e = arrˢ (e ∷ᵉ idᵃ)

-- One cutflow row, named or printed. It selects nothing by itself.
countAs : String → Expr Γ bool → Step Γ Γ
countAs n c = aside (tally n c) ∥ pass

count : Expr Γ bool → Step Γ Γ
count c = countAs (showExpr c) c

-- A cut that is counted: the step form of `when`.
cutAs : String → Expr Γ bool → Step Γ Γ
cutAs n c = aside (tally n c) ∥ whereˢ c

cut : Expr Γ bool → Step Γ Γ
cut c = cutAs (showExpr c) c

-- A chain of generators, of the category of `HEP.Category.FreePresheaf`, as a
-- flow. It acts on analyses as `actˢ` does.
chain : Γ ⇒ˢ Δ → Step Γ Δ
chain ε       = pass
chain (g ◅ k) = act g (chain k)

chain-actˢ : (k : Γ ⇒ˢ Δ) (a : Analysis Δ) → chain k ⨾ a ≡ actˢ k a
chain-actˢ ε       a = refl
chain-actˢ (g ◅ k) a = cong (act g) (chain-actˢ k a)

------------------------------------------------------------------------
-- Plain steps, and silent ones
------------------------------------------------------------------------

-- One path of cuts, weights and arrows. For a concrete step the proof computes
-- to `tt`s, and is found by itself.
PlainGen : Gen Γ Δ → Set
PlainGen g = T (is-just (plain? g))

-- What a plain generator is: a cut, a weight or an arrow (`plain?`).
plainly : (g : Gen Γ Δ) → .(PlainGen g) → Plainly g
plainly g p with plain? g
... | just v  = v
... | nothing = ⊥-elim-irr p

Plain : Step Γ Δ → Set
Plain empty           = ⊥
Plain (_ ∥ _)         = ⊥
Plain (leaf (inj₁ _)) = ⊥
Plain pass            = ⊤
Plain (act g k)       = PlainGen g × Plain k

Plain-⨾ : (k : Step Γ Δ) (l : Step Δ Θ) → Plain k → Plain l → Plain (k ⨾ l)
Plain-⨾ empty           l () q
Plain-⨾ (_ ∥ _)         l () q
Plain-⨾ (leaf (inj₁ _)) l () q
Plain-⨾ pass            l p       q = q
Plain-⨾ (act g k)       l (x , p) q = x , Plain-⨾ k l p q

-- A step that records nothing. It may branch and rejoin. For a concrete step
-- the proof is found by itself, as for `Plain`.
Silent : Step Γ Δ → Set
Silent empty           = ⊤
Silent (a ∥ b)         = Silent a × Silent b
Silent (leaf (inj₁ _)) = ⊥
Silent pass            = ⊤
Silent (act _ k)       = Silent k

Silent-⨾ : (k : Step Γ Δ) (l : Step Δ Θ) → Silent k → Silent l → Silent (k ⨾ l)
Silent-⨾ empty           l p       q = tt
Silent-⨾ (a ∥ b)         l (x , p) q = Silent-⨾ a l x q , Silent-⨾ b l p q
Silent-⨾ (leaf (inj₁ _)) l ()      q
Silent-⨾ pass            l p       q = q
Silent-⨾ (act g k)       l p       q = Silent-⨾ k l p q

plain⇒silent : (k : Step Γ Δ) → .(Plain k) → Silent k
plain⇒silent empty           p = tt
plain⇒silent (a ∥ b)         p = ⊥-elim-irr p
plain⇒silent (leaf (inj₁ _)) p = ⊥-elim-irr p
plain⇒silent pass            p = tt
plain⇒silent (act g k)       p = plain⇒silent k (proj₂ p)

------------------------------------------------------------------------
-- The notation of analyses, as steps
------------------------------------------------------------------------

guard-⨾ : (c : Expr Γ bool) (a : Analysis Γ) → guard c a ≡ whereˢ c ⨾ a
guard-⨾ c a = refl

withSF-⨾ : ∀ s (w : Expr Γ num) (a : Analysis Γ) → withSF s w a ≡ weighˢ s w ⨾ a
withSF-⨾ s w a = refl

along-⨾ : (f : Γ ⇒ Δ) (a : Analysis Δ) → along f a ≡ arrˢ f ⨾ a
along-⨾ f a = refl

when-⨾ : (c : Expr Γ bool) (a : Analysis Γ) → when c a ≡ cut c ⨾ a
when-⨾ c a = refl

branch-⨾ : (c : Expr Γ bool) (t f : Analysis Γ)
         → branch c t f ≡ count c ⨾ (whereˢ c ⨾ t ∥ whereˢ (notB c) ⨾ f)
branch-⨾ c t f = refl

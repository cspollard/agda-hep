{-# OPTIONS --without-K --safe #-}

-- The bridge (`docs/Categories.md` §8 item 4): a translation of `Analysis` into
-- the design of §2, built only from its combinators.
--
--   * A step is a Kleisli arrow of `P X = V → ℚ × (1 + X)` (`Sim` of
--     `HEP.Category.Effect`): `where′`, `weigh′`, and the pure `let′` (`bind`)
--     and `arrow′` (`arr`).
--   * An observation is a function of one event, `P (Row Γ) → V → Y`, into any
--     commutative monoid `Y`. The two leaves (what a histogram and a cutflow row
--     do) are parameters.
--   * `translate-local`: the observation at `u` depends only on the input at `u`
--     (law A, so it respects `≈`).
--   * `meaningᶜ`, `meaningᶜ-⨾`, `meaningᶜ-via`: a counted step of `HEP.DSL.Step`
--     means a pair of what it records and an arrow (§2.6). For arrows between
--     schemas the step is `arrow′`, and translating `along f a` is precomposition
--     with it by definition. `translate-rename`, in `Transport`, says that a
--     renaming is precomposition with `pull`, for leaves that do not see it.
--   * `translate-hom`: a monoid homomorphism may be applied to the leaves.
--
-- That the instances agree with the reference evaluator, the reference cutflow
-- and the core's `Σw²` over fills is in `HEP.Semantics.Bridge.Instances`.
module HEP.Semantics.Bridge where

open import Algebra.Bundles using (CommutativeMonoid)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; foldr; length)
  renaming (_++_ to _++ˡ_)
open import Data.List.Properties using (length-++)
open import Data.Maybe.Base as Maybe using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; _+_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 1ℚ; _*_)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
open import Level using (0ℓ)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (_◅_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)

open import HEP.DSL.Types
open import HEP.DSL.Analysis renaming (bind to letᵃ)
open import HEP.DSL.Rename
open import HEP.DSL.Arrow
open import HEP.DSL.Algebra using (AnalysisAlg; foldAnalysis)
open import HEP.DSL.Step
open import HEP.DSL.Generators using (keepᵍ; weighᵍ; arrᵍ)
open import HEP.DSL.Variations using (Universe)
open import HEP.Backend.Eval using (evalExpr; evalExprs)
open import HEP.Backend.Cutflow using (cutSites)
open import HEP.Category.Effect using (Effect; Sim; module Steps)
open import HEP.Semantics.Arrow using (⟦_⟧⇒; arrow-rename)
open import HEP.Semantics.Reads
  using (pull; pull-reads; reads-pull; rename-eval; renames-eval; inner-reads; under-reads)

private variable
  Γ Δ Θ : Schema

------------------------------------------------------------------------
-- Effects, steps
------------------------------------------------------------------------

-- Variations and weights: `V = Universe`, `K = ℚ` under multiplication.
SimE : Effect
SimE = Sim Universe ℚ 1ℚ _*_ ℚP.*-identityˡ ℚP.*-identityʳ ℚP.*-assoc

open Steps SimE public using (P; η; ext; bind; η-bind; bind-η; bind-bind)

-- A step is a Kleisli arrow of `P`.
Arrow : Schema → Schema → Set
Arrow Γ Δ = Row Γ → P (Row Δ)

where′ : Expr Γ bool → Arrow Γ Γ
where′ c r u = 1ℚ , (if evalExpr u r c then just r else nothing)

weigh′ : Expr Γ num → Arrow Γ Γ
weigh′ w r u = evalExpr u r w , just r

-- Binding scalar values, and an arrow between schemas: both pure.
let′ : ∀ {vs} → Exprs Γ vs → Arrow Γ (vars vs ++ˡ Γ)
let′ es r u = 1ℚ , just (bindRow (evalExprs u r es) r)

arrow′ : Γ ⇒ Δ → Arrow Γ Δ
arrow′ f r u = 1ℚ , just (⟦ f ⟧⇒ u r)

-- Reading a row through a renaming.
pulled : Ren Γ Δ → Arrow Γ Δ
pulled ρ r u = 1ℚ , just (pull ρ r)

-- The input with weight `w` and the same content in every universe.
point : {X : Set} → ℚ → Maybe X → P X
point w x _ = w , x

bind-local : ∀ {X Y : Set} (f : X → P Y) {m m′ : P X} u → m u ≡ m′ u → bind f m u ≡ bind f m′ u
bind-local f u =
  cong (λ z → proj₁ z * proj₁ (ext f (proj₂ z) u) , proj₂ (ext f (proj₂ z) u))

bind-arrow : ∀ {X Y : Set} {f g : X → P Y} (m : P X) u → (∀ x → f x u ≡ g x u)
           → bind f m u ≡ bind g m u
bind-arrow {X} {Y} {f} {g} m u p =
  cong (λ z → proj₁ (m u) * proj₁ z , proj₂ z) (go (proj₂ (m u)))
  where
    go : ∀ x → ext f x u ≡ ext g x u
    go nothing  = refl
    go (just x) = p x

-- What the two generators do to an event that has not failed.
where-at : (c : Expr Γ bool) {m : P (Row Γ)} → ∀ u {w r} → m u ≡ (w , just r)
         → bind (where′ c) m u ≡ (w , (if evalExpr u r c then just r else nothing))
where-at c {m} u {w} {r} q =
  trans (bind-local (where′ c) {m = m} {m′ = point w (just r)} u q)
        (cong (_, (if evalExpr u r c then just r else nothing)) (ℚP.*-identityʳ w))

let-at : ∀ {vs} (es : Exprs Γ vs) {m : P (Row Γ)} → ∀ u {w r} → m u ≡ (w , just r)
       → bind (let′ es) m u ≡ (w , just (bindRow (evalExprs u r es) r))
let-at es {m} u {w} {r} q =
  trans (bind-local (let′ es) {m = m} {m′ = point w (just r)} u q)
        (cong (_, just (bindRow (evalExprs u r es) r)) (ℚP.*-identityʳ w))

arrow-at : (f : Γ ⇒ Δ) {m : P (Row Γ)} → ∀ u {w r} → m u ≡ (w , just r)
         → bind (arrow′ f) m u ≡ (w , just (⟦ f ⟧⇒ u r))
arrow-at f {m} u {w} {r} q =
  trans (bind-local (arrow′ f) {m = m} {m′ = point w (just r)} u q)
        (cong (_, just (⟦ f ⟧⇒ u r)) (ℚP.*-identityʳ w))

weigh-at : (v : Expr Γ num) {m : P (Row Γ)} → ∀ u {w r} → m u ≡ (w , just r)
         → bind (weigh′ v) m u ≡ (w * evalExpr u r v , just r)
weigh-at v {m} u {w} {r} q = bind-local (weigh′ v) {m = m} {m′ = point w (just r)} u q

bind-pulled : (ρ : Ren Γ Δ) (m : P (Row Γ)) → ∀ u
            → bind (pulled ρ) m u ≡ (proj₁ (m u) , Maybe.map (pull ρ) (proj₂ (m u)))
bind-pulled ρ m u = go (proj₁ (m u)) (proj₂ (m u))
  where
    go : ∀ w x → (w * proj₁ (ext (pulled ρ) x u) , proj₂ (ext (pulled ρ) x u))
                 ≡ (w , Maybe.map (pull ρ) x)
    go w nothing  = cong (_, nothing) (ℚP.*-identityʳ w)
    go w (just r) = cong (_, just (pull ρ r)) (ℚP.*-identityʳ w)

-- An arrow that commutes with reading through renamings does so on inputs.
pulled-natural
  : ∀ {Γ′ Δ′} (φ : Ren Γ Δ) (ψ : Ren Γ′ Δ′) (f : Arrow Γ Γ′) (g : Arrow Δ Δ′)
  → (∀ r u → bind (pulled ψ) (f r) u ≡ bind g (pulled φ r) u)
  → ∀ m u → bind (pulled ψ) (bind f m) u ≡ bind g (bind (pulled φ) m) u
pulled-natural φ ψ f g q m u =
  trans (bind-bind f (pulled ψ) m u)
    (trans (bind-arrow m u (λ r → q r u)) (sym (bind-bind (pulled φ) g m u)))

where-natural : (ρ : Ren Γ Δ) (c : Expr Δ bool) → ∀ r u
              → bind (pulled ρ) (where′ (rename ρ c) r) u ≡ bind (where′ c) (pulled ρ r) u
where-natural ρ c r u =
  trans (bind-pulled ρ (where′ (rename ρ c) r) u)
    (trans (cong (1ℚ ,_) (go _ _ (rename-eval u ρ r (pull ρ r) (pull-reads ρ r) c)))
           (sym (where-at c {pulled ρ r} u refl)))
  where
    go : ∀ b b′ → b ≡ b′ → Maybe.map (pull ρ) (if b then just r else nothing)
                           ≡ (if b′ then just (pull ρ r) else nothing)
    go true  _ refl = refl
    go false _ refl = refl

weigh-natural : (ρ : Ren Γ Δ) (v : Expr Δ num) → ∀ r u
              → bind (pulled ρ) (weigh′ (rename ρ v) r) u ≡ bind (weigh′ v) (pulled ρ r) u
weigh-natural ρ v r u =
  trans (bind-pulled ρ (weigh′ (rename ρ v) r) u)
    (trans (cong (_, just (pull ρ r))
             (trans (rename-eval u ρ r (pull ρ r) (pull-reads ρ r) v)
                    (sym (ℚP.*-identityˡ _))))
           (sym (weigh-at v {pulled ρ r} u refl)))

let-natural : ∀ {vs} (ρ : Ren Γ Δ) (es : Exprs Δ vs) → ∀ r u
            → bind (pulled (underʳ vs ρ)) (let′ (renames ρ es) r) u
              ≡ bind (let′ es) (pulled ρ r) u
let-natural {vs = vs} ρ es r u =
  cong (λ x → 1ℚ , just x)
    (trans (cong (λ v → pull (underʳ vs ρ) (bindRow v r))
                 (renames-eval u ρ r (pull ρ r) (pull-reads ρ r) es))
           (reads-pull (underʳ vs ρ) _ _
              (under-reads vs ρ r (pull ρ r) (pull-reads ρ r) _)))

------------------------------------------------------------------------
-- Observations of one event, and the translation
------------------------------------------------------------------------

module Translate
  (M : CommutativeMonoid 0ℓ 0ℓ)
  -- A histogram leaf: path, axis, observable, universe, weight, row.
  (histL : ∀ {Γ} → String → Axis → Expr Γ num → Universe → ℚ → Row Γ
         → CommutativeMonoid.Carrier M)
  -- A cutflow leaf: position, path, condition, universe, weight, row.
  (tallyL : ∀ {Γ} → ℕ → String → Expr Γ bool → Universe → ℚ → Row Γ
          → CommutativeMonoid.Carrier M)
  where

  open CommutativeMonoid M
    using (_≈_; _∙_; ε; setoid; ∙-cong; ∙-congˡ; identityˡ; assoc; reflexive)
    renaming (Carrier to Y; refl to ≈-refl; sym to ≈-sym; trans to ≈-trans)

  -- `see p n m u`: at channel path `p`, with cutflow rows numbered from `n`,
  -- what the event `m` contributes in universe `u`. `sites` is the number of
  -- cutflow rows.
  record Obs (Γ : Schema) : Set where
    no-eta-equality   -- so that implicit observations are inferred
    constructor obs
    field
      sites : ℕ
      see   : String → ℕ → P (Row Γ) → Universe → Y
      local : ∀ p n {m m′} u → m u ≡ m′ u → see p n m u ≡ see p n m′ u

    respects : ∀ p n {m m′} → (∀ v → m v ≡ m′ v) → ∀ u → see p n m u ≡ see p n m′ u
    respects p n q u = local p n u (q u)

  open Obs public

  -- A leaf: a failed event contributes nothing.
  private
    at : (ℚ → Row Γ → Y) → ℚ × Maybe (Row Γ) → Y
    at f (w , just r)  = f w r
    at f (w , nothing) = ε

  emptyᵒ : Obs Γ
  emptyᵒ = obs 0 (λ _ _ _ _ → ε) (λ _ _ _ _ → refl)

  infixr 4 _∥ᵒ_

  _∥ᵒ_ : Obs Γ → Obs Γ → Obs Γ
  a ∥ᵒ b = obs (sites a + sites b)
    (λ p n m u → see a p n m u ∙ see b p (n + sites a) m u)
    (λ p n u q → cong₂ _∙_ (local a p n u q) (local b p _ u q))

  channelᵒ : String → Obs Γ → Obs Γ
  channelᵒ s a = obs (sites a) (λ p → see a (joinPath p s)) (λ p → local a (joinPath p s))

  -- Precomposition with a step.
  viaᵒ : Arrow Γ Δ → Obs Δ → Obs Γ
  viaᵒ f a = obs (sites a) (λ p n m → see a p n (bind f m))
    (λ p n {m} {m′} u q → local a p n u (bind-local f {m = m} {m′ = m′} u q))

  tallyᵒ : Expr Γ bool → Obs Γ
  tallyᵒ c = obs 1 (λ p n m u → at (tallyL n p c u) (m u))
                   (λ p n u q → cong (at (tallyL n p c u)) q)

  histᵒ : String → Axis → Expr Γ num → Obs Γ
  histᵒ s x e = obs 0 (λ p _ m u → at (histL (joinPath p s) x e u) (m u))
                      (λ p _ u q → cong (at (histL (joinPath p s) x e u)) q)

  -- Once per object: add up the body over the objects, under the event's weight.
  eachᵒ : ∀ {fs vs} → Ref Γ (objs fs) → Exprs Γ vs
        → Obs (inner fs (vars vs ++ˡ Γ)) → Obs Γ
  eachᵒ {Γ = Γ} {fs = fs} c es a = obs (sites a)
    (λ p n m u → at (loop p n u) (m u))
    (λ p n u q → cong (at (loop p n u)) q)
    where
      loop : String → ℕ → Universe → ℚ → Row Γ → Y
      loop p n u w r =
        foldr (λ o s → see a p n
                          (point w (just (innerRow {fs} o (bindRow (evalExprs u r es) r)))) u ∙ s)
              ε (lookupRow r c)

  guardᵒ : Expr Γ bool → Obs Γ → Obs Γ
  guardᵒ c = viaᵒ (where′ c)

  withSFᵒ : Expr Γ num → Obs Γ → Obs Γ
  withSFᵒ w = viaᵒ (weigh′ w)

  obsAlg : AnalysisAlg Obs
  obsAlg = record
    { onEmpty  = emptyᵒ
    ; onPar    = _∥ᵒ_
    ; onChan   = channelᵒ
    ; onGuard  = guardᵒ
    ; onTally  = λ _ → tallyᵒ
    ; onSF     = λ _ → withSFᵒ
    ; onHist1D = histᵒ
    ; onEach   = eachᵒ
    ; onLet    = λ es → viaᵒ (let′ es)
    ; onArr    = λ f → viaᵒ (arrow′ f)
    }

  translate : Analysis Γ → Obs Γ
  translate = foldAnalysis obsAlg

  -- A: the value at `u` depends only on the input at `u`.
  translate-local : (a : Analysis Γ) → ∀ p n {m m′} u → m u ≡ m′ u
                  → see (translate a) p n m u ≡ see (translate a) p n m′ u
  translate-local a = local (translate a)

  translate-respects : (a : Analysis Γ) → ∀ p n {m m′} → (∀ v → m v ≡ m′ v) → ∀ u
                     → see (translate a) p n m u ≡ see (translate a) p n m′ u
  translate-respects a = respects (translate a)

  sites-cutSites : (a : Analysis Γ) → ∀ p → sites (translate a) ≡ length (cutSites p a)
  sites-cutSites empty          p = refl
  sites-cutSites (a ∥ b)        p =
    trans (cong₂ _+_ (sites-cutSites a p) (sites-cutSites b p))
          (sym (length-++ (cutSites p a)))
  sites-cutSites (channel s a)  p = sites-cutSites a (joinPath p s)
  sites-cutSites (guard c a)    p = sites-cutSites a p
  sites-cutSites (tally _ c)    p = refl
  sites-cutSites (withSF k w a) p = sites-cutSites a p
  sites-cutSites (hist1D s x e) p = refl
  sites-cutSites (each c es a)  p = sites-cutSites a p
  sites-cutSites (letᵃ es a)    p = sites-cutSites a p
  sites-cutSites (along f a)    p = sites-cutSites a p

  -- A failed event contributes nothing.
  failed : (a : Analysis Γ) → ∀ p n m u w → m u ≡ (w , nothing)
         → see (translate a) p n m u ≈ ε
  failed empty p n m u w q = ≈-refl
  failed (a ∥ b) p n m u w q =
    ≈-trans (∙-cong (failed a p n m u w q) (failed b p _ m u w q)) (identityˡ ε)
  failed (channel s a) p n m u w q = failed a (joinPath p s) n m u w q
  failed (guard c a) p n m u w q =
    failed a p n (bind (where′ c) m) u (w * 1ℚ) (bind-local (where′ c) {m = m} {m′ = point w nothing} u q)
  failed (tally _ c) p n m u w q = reflexive (cong (at (tallyL n p c u)) q)
  failed (withSF k v a) p n m u w q =
    failed a p n (bind (weigh′ v) m) u (w * 1ℚ) (bind-local (weigh′ v) {m = m} {m′ = point w nothing} u q)
  failed (hist1D s x e) p n m u w q =
    reflexive (cong (at (histL (joinPath p s) x e u)) q)
  failed (letᵃ es a) p n m u w q =
    failed a p n (bind (let′ es) m) u (w * 1ℚ) (bind-local (let′ es) {m = m} {m′ = point w nothing} u q)
  failed (along f a) p n m u w q =
    failed a p n (bind (arrow′ f) m) u (w * 1ℚ) (bind-local (arrow′ f) {m = m} {m′ = point w nothing} u q)
  failed (each c es a) p n m u w q = reflexive (local (eachᵒ c es (translate a)) p n {m = m} {m′ = point w nothing} u q)

  ----------------------------------------------------------------------
  -- Equivalence of observations, and its laws
  ----------------------------------------------------------------------

  infix 3 _≋ᵒ_

  record _≋ᵒ_ (a b : Obs Γ) : Set where
    constructor mk≋ᵒ
    field
      same-sites : sites a ≡ sites b
      same-see   : ∀ p n m u → see a p n m u ≈ see b p n m u

  open _≋ᵒ_ public

  ≋ᵒ-refl : {a : Obs Γ} → a ≋ᵒ a
  ≋ᵒ-refl = mk≋ᵒ refl λ _ _ _ _ → ≈-refl

  ≋ᵒ-sym : {a b : Obs Γ} → a ≋ᵒ b → b ≋ᵒ a
  ≋ᵒ-sym q = mk≋ᵒ (sym (same-sites q)) λ p n m u → ≈-sym (same-see q p n m u)

  ≋ᵒ-trans : {a b c : Obs Γ} → a ≋ᵒ b → b ≋ᵒ c → a ≋ᵒ c
  ≋ᵒ-trans q q′ = mk≋ᵒ (trans (same-sites q) (same-sites q′))
    λ p n m u → ≈-trans (same-see q p n m u) (same-see q′ p n m u)

  ∥ᵒ-cong : {a a′ b b′ : Obs Γ} → a ≋ᵒ a′ → b ≋ᵒ b′ → a ∥ᵒ b ≋ᵒ a′ ∥ᵒ b′
  ∥ᵒ-cong {a = a} {a′} {b} {b′} q q′ = mk≋ᵒ (cong₂ _+_ (same-sites q) (same-sites q′))
    λ p n m u → ∙-cong (same-see q p n m u)
      (≈-trans (same-see q′ p _ m u)
        (reflexive (cong (λ s → see b′ p (n + s) m u) (same-sites q))))

  ∥ᵒ-congʳ : (a : Obs Γ) {b b′ : Obs Γ} → b ≋ᵒ b′ → a ∥ᵒ b ≋ᵒ a ∥ᵒ b′
  ∥ᵒ-congʳ a = ∥ᵒ-cong {a = a} {a′ = a} ≋ᵒ-refl

  viaᵒ-cong : {f g : Arrow Γ Δ} {a b : Obs Δ} → (∀ r u → f r u ≡ g r u) → a ≋ᵒ b
            → viaᵒ f a ≋ᵒ viaᵒ g b
  viaᵒ-cong {g = g} {a = a} e q = mk≋ᵒ (same-sites q) λ p n m u →
    ≈-trans (reflexive (local a p n u (bind-arrow m u (λ r → e r u))))
            (same-see q p n (bind g m) u)

  viaᵒ-∥ : (f : Arrow Γ Δ) (a b : Obs Δ) → viaᵒ f (a ∥ᵒ b) ≋ᵒ viaᵒ f a ∥ᵒ viaᵒ f b
  viaᵒ-∥ f a b = mk≋ᵒ refl λ _ _ _ _ → ≈-refl

  viaᵒ-η : (a : Obs Γ) → viaᵒ η a ≋ᵒ a
  viaᵒ-η a = mk≋ᵒ refl λ p n m u → reflexive (local a p n u (bind-η m u))

  viaᵒ-⨾ : (k : Arrow Γ Δ) (l : Arrow Δ Θ) (a : Obs Θ)
         → viaᵒ (λ r → bind l (k r)) a ≋ᵒ viaᵒ k (viaᵒ l a)
  viaᵒ-⨾ k l a = mk≋ᵒ refl λ p n m u →
    reflexive (local a p n u (sym (bind-bind k l m u)))

  ∥ᵒ-identityˡ : (a : Obs Γ) → emptyᵒ ∥ᵒ a ≋ᵒ a
  ∥ᵒ-identityˡ a = mk≋ᵒ refl λ p n m u →
    ≈-trans (identityˡ _) (reflexive (cong (λ z → see a p z m u) (ℕP.+-identityʳ n)))

  ∥ᵒ-assoc : (a b c : Obs Γ) → (a ∥ᵒ b) ∥ᵒ c ≋ᵒ a ∥ᵒ (b ∥ᵒ c)
  ∥ᵒ-assoc a b c = mk≋ᵒ (ℕP.+-assoc (sites a) _ _) λ p n m u →
    ≈-trans (assoc _ _ _)
      (∙-congˡ (∙-congˡ (reflexive
        (cong (λ z → see c p z m u) (sym (ℕP.+-assoc n (sites a) (sites b)))))))

  ----------------------------------------------------------------------
  -- D. Counted steps (§2.6)
  ----------------------------------------------------------------------

  -- What is recorded, and the step.
  CStep : Schema → Schema → Set
  CStep Γ Δ = Obs Γ × Arrow Γ Δ

  infixr 5 _⊙_

  _⊙_ : CStep Γ Δ → CStep Δ Θ → CStep Γ Θ
  (o , k) ⊙ (o′ , l) = (o ∥ᵒ viaᵒ k o′) , λ r → bind l (k r)

  apply : CStep Γ Δ → Obs Δ → Obs Γ
  apply (o , k) a = o ∥ᵒ viaᵒ k a

  infix 3 _≋ᶜ_

  record _≋ᶜ_ (s t : CStep Γ Δ) : Set where
    constructor mk≋ᶜ
    field
      same-record : proj₁ s ≋ᵒ proj₁ t
      same-step   : ∀ r u → proj₂ s r u ≡ proj₂ t r u

  open _≋ᶜ_ public

  ≋ᶜ-sym : {s t : CStep Γ Δ} → s ≋ᶜ t → t ≋ᶜ s
  ≋ᶜ-sym q = mk≋ᶜ (≋ᵒ-sym (same-record q)) λ r u → sym (same-step q r u)

  ≋ᶜ-trans : {s t v : CStep Γ Δ} → s ≋ᶜ t → t ≋ᶜ v → s ≋ᶜ v
  ≋ᶜ-trans q q′ = mk≋ᶜ (≋ᵒ-trans (same-record q) (same-record q′))
    λ r u → trans (same-step q r u) (same-step q′ r u)

  apply-cong : (s : CStep Γ Δ) {a b : Obs Δ} → a ≋ᵒ b → apply s a ≋ᵒ apply s b
  apply-cong (o , k) q = ∥ᵒ-congʳ o (viaᵒ-cong {f = k} {g = k} (λ _ _ → refl) q)

  apply-⊙ : (s : CStep Γ Δ) (t : CStep Δ Θ) (a : Obs Θ)
          → apply (s ⊙ t) a ≋ᵒ apply s (apply t a)
  apply-⊙ (o , k) (o′ , l) a =
    ≋ᵒ-trans (∥ᵒ-assoc o (viaᵒ k o′) (viaᵒ (λ r → bind l (k r)) a))
      (∥ᵒ-congʳ o
        (≋ᵒ-trans (∥ᵒ-congʳ (viaᵒ k o′) (viaᵒ-⨾ k l a)) (≋ᵒ-sym (viaᵒ-∥ k o′ (viaᵒ l a)))))

  ⊙-assoc : ∀ {Λ} (s : CStep Γ Δ) (t : CStep Δ Θ) (v : CStep Θ Λ)
          → (s ⊙ t) ⊙ v ≋ᶜ s ⊙ (t ⊙ v)
  ⊙-assoc (o , k) (o′ , l) (o″ , j) =
    mk≋ᶜ (apply-⊙ (o , k) (o′ , l) o″) λ r u → bind-bind l j (k r) u

  ⊙-congʳ : (s : CStep Γ Δ) {t t′ : CStep Δ Θ} → t ≋ᶜ t′ → s ⊙ t ≋ᶜ s ⊙ t′
  ⊙-congʳ (o , k) q = mk≋ᶜ (apply-cong (o , k) (same-record q))
    λ r u → bind-arrow (k r) u (λ x → same-step q x u)

  ⊙-identityˡ : (s : CStep Γ Δ) → (emptyᵒ , η) ⊙ s ≋ᶜ s
  ⊙-identityˡ (o , k) =
    mk≋ᶜ (≋ᵒ-trans (∥ᵒ-identityˡ _) (viaᵒ-η o)) λ r u → η-bind k r u

  private
    records-nothing : (f : Arrow Γ Δ) {o : Obs Δ} → o ≋ᵒ emptyᵒ
                    → emptyᵒ ∥ᵒ viaᵒ f o ≋ᵒ emptyᵒ
    records-nothing f {o} q =
      ≋ᵒ-trans (∥ᵒ-identityˡ _)
        (≋ᵒ-trans (viaᵒ-cong {f = f} {g = f} (λ _ _ → refl) q)
          (mk≋ᵒ refl λ _ _ _ _ → ≈-refl))

  -- The meaning of a counted step of the DSL.
  meaningᶜ : Counted Γ Δ → CStep Γ Δ
  meaningᶜ idᶜ            = emptyᵒ , η
  meaningᶜ (keepᶜ c k)    = (emptyᵒ , where′ c) ⊙ meaningᶜ k
  meaningᶜ (countᶜ _ c k) = (tallyᵒ c , η) ⊙ meaningᶜ k
  meaningᶜ (weighᶜ _ w k) = (emptyᵒ , weigh′ w) ⊙ meaningᶜ k
  meaningᶜ (arrᶜ f k)     = (emptyᵒ , arrow′ f) ⊙ meaningᶜ k

  -- Composition of counted steps goes to composition of their meanings.
  meaningᶜ-⨾ : (k : Counted Γ Δ) (l : Counted Δ Θ)
            → meaningᶜ (k ⨾ᶜ l) ≋ᶜ meaningᶜ k ⊙ meaningᶜ l
  meaningᶜ-⨾ idᶜ l = ≋ᶜ-sym (⊙-identityˡ (meaningᶜ l))
  meaningᶜ-⨾ (keepᶜ c k) l =
    ≋ᶜ-trans (⊙-congʳ (emptyᵒ , where′ c) (meaningᶜ-⨾ k l))
             (≋ᶜ-sym (⊙-assoc (emptyᵒ , where′ c) (meaningᶜ k) (meaningᶜ l)))
  meaningᶜ-⨾ (countᶜ _ c k) l =
    ≋ᶜ-trans (⊙-congʳ (tallyᵒ c , η) (meaningᶜ-⨾ k l))
             (≋ᶜ-sym (⊙-assoc (tallyᵒ c , η) (meaningᶜ k) (meaningᶜ l)))
  meaningᶜ-⨾ (weighᶜ _ w k) l =
    ≋ᶜ-trans (⊙-congʳ (emptyᵒ , weigh′ w) (meaningᶜ-⨾ k l))
             (≋ᶜ-sym (⊙-assoc (emptyᵒ , weigh′ w) (meaningᶜ k) (meaningᶜ l)))
  meaningᶜ-⨾ (arrᶜ f k) l =
    ≋ᶜ-trans (⊙-congʳ (emptyᵒ , arrow′ f) (meaningᶜ-⨾ k l))
             (≋ᶜ-sym (⊙-assoc (emptyᵒ , arrow′ f) (meaningᶜ k) (meaningᶜ l)))

  private
    -- A plain generator acts by precomposition.
    precompose : (f : Arrow Γ Δ) (t : CStep Δ Θ) {b : Obs Δ} (a : Obs Θ)
               → b ≋ᵒ apply t a → viaᵒ f b ≋ᵒ apply ((emptyᵒ , f) ⊙ t) a
    precompose f t a ih =
      ≋ᵒ-trans (viaᵒ-cong {f = f} {g = f} (λ _ _ → refl) ih)
        (≋ᵒ-trans (≋ᵒ-sym (∥ᵒ-identityˡ _)) (≋ᵒ-sym (apply-⊙ (emptyᵒ , f) t a)))

  -- `countᶜ` goes to what is recorded, and leaves the step alone.
  count-record : ∀ name (c : Expr Γ bool) (k : Counted Γ Δ)
               → proj₁ (meaningᶜ (countᶜ name c k)) ≋ᵒ tallyᵒ c ∥ᵒ proj₁ (meaningᶜ k)
  count-record _ c k = ∥ᵒ-congʳ (tallyᵒ c) (viaᵒ-η (proj₁ (meaningᶜ k)))

  count-step : ∀ name (c : Expr Γ bool) (k : Counted Γ Δ)
             → ∀ r u → proj₂ (meaningᶜ (countᶜ name c k)) r u ≡ proj₂ (meaningᶜ k) r u
  count-step _ c k r u = η-bind (proj₂ (meaningᶜ k)) r u

  -- A plain step records nothing.
  plain-record : (k : Step Γ Δ) (p : Plain k) → proj₁ (meaningᶜ (plain k {p})) ≋ᵒ emptyᵒ
  plain-record idˢ              p       = ≋ᵒ-refl
  plain-record (keepᵍ c ◅ k)    (_ , p) = records-nothing (where′ c) (plain-record k p)
  plain-record (weighᵍ _ w ◅ k) (_ , p) = records-nothing (weigh′ w) (plain-record k p)
  plain-record (arrᵍ f ◅ k)     (_ , p) = records-nothing (arrow′ f) (plain-record k p)

  ----------------------------------------------------------------------
  -- Transport: leaves that do not see a renaming
  ----------------------------------------------------------------------

  module Transport
    (h-hist : ∀ {Γ Δ} (ρ : Ren Γ Δ) s x (e : Expr Δ num) u w r
            → histL s x (rename ρ e) u w r ≈ histL s x e u w (pull ρ r))
    (h-tally : ∀ {Γ Δ} (ρ : Ren Γ Δ) n p (c : Expr Δ bool) u w r
             → tallyL n p (rename ρ c) u w r ≈ tallyL n p c u w (pull ρ r))
    where

    sites-rename : (ρ : Ren Γ Δ) (a : Analysis Δ)
                 → sites (translate (renameᵃ ρ a)) ≡ sites (translate a)
    sites-rename ρ empty          = refl
    sites-rename ρ (a ∥ b)        = cong₂ _+_ (sites-rename ρ a) (sites-rename ρ b)
    sites-rename ρ (channel s a)  = sites-rename ρ a
    sites-rename ρ (guard c a)    = sites-rename ρ a
    sites-rename ρ (tally _ c)    = refl
    sites-rename ρ (withSF k w a) = sites-rename ρ a
    sites-rename ρ (hist1D s x e) = refl
    sites-rename ρ (each {fs} {vs} c es a) = sites-rename (innerʳ fs (underʳ vs ρ)) a
    sites-rename ρ (letᵃ {vs} es a) = sites-rename (underʳ vs ρ) a
    sites-rename ρ (along f a)    = refl

    private
      -- Two leaves that agree through the renaming.
      at-pulled : (ρ : Ren Γ Δ) (f : ℚ → Row Γ → Y) (g : ℚ → Row Δ → Y)
                → (∀ w r → f w r ≈ g w (pull ρ r))
                → (m : P (Row Γ)) → ∀ u → at f (m u) ≈ at g (bind (pulled ρ) m u)
      at-pulled ρ f g q m u =
        ≈-trans (go (proj₁ (m u)) (proj₂ (m u)))
                (reflexive (cong (at g) (sym (bind-pulled ρ m u))))
        where
          go : ∀ w x → at f (w , x) ≈ at g (w , Maybe.map (pull ρ) x)
          go w nothing  = ≈-refl
          go w (just r) = q w r

      -- A generator that commutes with reading through renamings.
      through : ∀ {Γ′ Δ′} (ρ : Ren Γ Δ) (ρ′ : Ren Γ′ Δ′) (f : Arrow Γ Γ′) (g : Arrow Δ Δ′)
              → (∀ r u → bind (pulled ρ′) (f r) u ≡ bind g (pulled ρ r) u)
              → (b : Obs Γ′) (c : Obs Δ′)
              → (∀ p n m u → see b p n m u ≈ see c p n (bind (pulled ρ′) m) u)
              → ∀ p n m u → see (viaᵒ f b) p n m u
                            ≈ see (viaᵒ g c) p n (bind (pulled ρ) m) u
      through ρ ρ′ f g q b c ih p n m u =
        ≈-trans (ih p n (bind f m) u)
                (reflexive (local c p n u (pulled-natural ρ ρ′ f g q m u)))

    renamed : (ρ : Ren Γ Δ) (a : Analysis Δ) → ∀ p n m u
            → see (translate (renameᵃ ρ a)) p n m u
              ≈ see (translate a) p n (bind (pulled ρ) m) u
    renamed ρ empty p n m u = ≈-refl
    renamed ρ (a ∥ b) p n m u =
      ∙-cong (renamed ρ a p n m u)
        (≈-trans (renamed ρ b p _ m u)
          (reflexive (cong (λ s → see (translate b) p (n + s) (bind (pulled ρ) m) u)
                           (sites-rename ρ a))))
    renamed ρ (channel s a) p n m u = renamed ρ a (joinPath p s) n m u
    renamed ρ (guard c a) p n m u =
      through ρ ρ (where′ (rename ρ c)) (where′ c) (where-natural ρ c)
              (translate (renameᵃ ρ a)) (translate a) (renamed ρ a) p n m u
    renamed ρ (tally _ c) p n m u =
      at-pulled ρ (λ w r → tallyL n p (rename ρ c) u w r) (λ w r → tallyL n p c u w r)
                (λ w r → h-tally ρ n p c u w r) m u
    renamed ρ (withSF k v a) p n m u =
      through ρ ρ (weigh′ (rename ρ v)) (weigh′ v) (weigh-natural ρ v)
              (translate (renameᵃ ρ a)) (translate a) (renamed ρ a) p n m u
    renamed ρ (hist1D s x e) p n m u =
      at-pulled ρ (λ w r → histL (joinPath p s) x (rename ρ e) u w r)
                (λ w r → histL (joinPath p s) x e u w r)
                (λ w r → h-hist ρ (joinPath p s) x e u w r) m u
    renamed {Γ} ρ (each {fs} {vs} c es a) p n m u =
      at-pulled ρ _ _ loop m u
      where
        ρ′ = innerʳ fs (underʳ vs ρ)

        loop : ∀ w r → _
        loop w r =
          ≈-trans (reflexive (cong (foldr _ ε) (pull-reads ρ r c)))
                  (over (lookupRow (pull ρ r) c))
          where
            left = λ o → innerRow {fs} o (bindRow (evalExprs u r (renames ρ es)) r)
            right = λ o → innerRow {fs} o (bindRow (evalExprs u (pull ρ r) es) (pull ρ r))

            read : ∀ o → pull ρ′ (left o) ≡ right o
            read o =
              trans (cong (λ v → pull ρ′ (innerRow o (bindRow v r)))
                          (renames-eval u ρ r (pull ρ r) (pull-reads ρ r) es))
                    (reads-pull ρ′ _ _
                       (inner-reads fs (underʳ vs ρ) _ _
                          (under-reads vs ρ r (pull ρ r) (pull-reads ρ r) _) o))

            body : ∀ o → see (translate (renameᵃ ρ′ a)) p n (point w (just (left o))) u
                         ≈ see (translate a) p n (point w (just (right o))) u
            body o =
              ≈-trans (renamed ρ′ a p n (point w (just (left o))) u)
                (reflexive (local (translate a) p n u
                  (trans (bind-pulled ρ′ (point w (just (left o))) u)
                         (cong (λ x → w , just x) (read o)))))

            over : ∀ os
                 → foldr (λ o s → see (translate (renameᵃ ρ′ a)) p n
                                      (point w (just (left o))) u ∙ s) ε os
                   ≈ foldr (λ o s → see (translate a) p n
                                      (point w (just (right o))) u ∙ s) ε os
            over []       = ≈-refl
            over (o ∷ os) = ∙-cong (body o) (over os)
    renamed ρ (along f a) p n m u =
      reflexive (local (translate a) p n u
        (trans (bind-arrow m u (λ r → cong (λ x → 1ℚ , just x)
                  (arrow-rename ρ r (pull ρ r) (pull-reads ρ r) f u)))
               (sym (bind-bind (pulled ρ) (arrow′ f) m u))))
    renamed ρ (letᵃ {vs} es a) p n m u =
      through ρ (underʳ vs ρ) (let′ (renames ρ es)) (let′ es) (let-natural ρ es)
              (translate (renameᵃ (underʳ vs ρ) a)) (translate a)
              (renamed (underʳ vs ρ) a) p n m u

    translate-rename : (ρ : Ren Γ Δ) (a : Analysis Δ)
                     → translate (renameᵃ ρ a) ≋ᵒ viaᵒ (pulled ρ) (translate a)
    translate-rename ρ a = mk≋ᵒ (sites-rename ρ a) (renamed ρ a)

    -- What an arrow does to an analysis is precomposition with it: the syntax
    -- has the arrow as a generator.
    along-meaning : (f : Γ ⇒ Δ) (a : Analysis Δ)
                  → translate (along f a) ≋ᵒ viaᵒ (arrow′ f) (translate a)
    along-meaning f a = ≋ᵒ-refl

    -- The translation of `applyᶜ k a` is the meaning of `k` applied to that of `a`.
    meaningᶜ-via : (k : Counted Γ Δ) (a : Analysis Δ)
                → translate (applyᶜ k a) ≋ᵒ apply (meaningᶜ k) (translate a)
    meaningᶜ-via idᶜ a =
      ≋ᵒ-sym (≋ᵒ-trans (∥ᵒ-identityˡ _) (viaᵒ-η (translate a)))
    meaningᶜ-via (keepᶜ c k) a = precompose (where′ c) (meaningᶜ k) (translate a) (meaningᶜ-via k a)
    meaningᶜ-via (countᶜ _ c k) a =
      ≋ᵒ-trans (∥ᵒ-congʳ (tallyᵒ c)
                 (≋ᵒ-trans (meaningᶜ-via k a)
                           (≋ᵒ-sym (viaᵒ-η (apply (meaningᶜ k) (translate a))))))
               (≋ᵒ-sym (apply-⊙ (tallyᵒ c , η) (meaningᶜ k) (translate a)))
    meaningᶜ-via (weighᶜ _ w k) a =
      precompose (weigh′ w) (meaningᶜ k) (translate a) (meaningᶜ-via k a)
    meaningᶜ-via (arrᶜ f k) a =
      precompose (arrow′ f) (meaningᶜ k) (translate a) (meaningᶜ-via k a)

------------------------------------------------------------------------
-- A monoid homomorphism may be applied at the leaves
------------------------------------------------------------------------

module _
  (M M′ : CommutativeMonoid 0ℓ 0ℓ)
  (h : CommutativeMonoid.Carrier M → CommutativeMonoid.Carrier M′)
  where

  private
    module M  = CommutativeMonoid M
    module M′ = CommutativeMonoid M′

  module _
    (h-ε : M′._≈_ (h M.ε) M′.ε)
    (h-∙ : ∀ a b → M′._≈_ (h (M._∙_ a b)) (M′._∙_ (h a) (h b)))
    (histL : ∀ {Γ} → String → Axis → Expr Γ num → Universe → ℚ → Row Γ → M.Carrier)
    (tallyL : ∀ {Γ} → ℕ → String → Expr Γ bool → Universe → ℚ → Row Γ → M.Carrier)
    (histL′ : ∀ {Γ} → String → Axis → Expr Γ num → Universe → ℚ → Row Γ → M′.Carrier)
    (tallyL′ : ∀ {Γ} → ℕ → String → Expr Γ bool → Universe → ℚ → Row Γ → M′.Carrier)
    (h-hist : ∀ {Γ} s x (e : Expr Γ num) u w r
            → M′._≈_ (h (histL s x e u w r)) (histL′ s x e u w r))
    (h-tally : ∀ {Γ} n p (c : Expr Γ bool) u w r
             → M′._≈_ (h (tallyL n p c u w r)) (tallyL′ n p c u w r))
    where

    private
      module T  = Translate M histL tallyL
      module T′ = Translate M′ histL′ tallyL′

    translate-hom : (a : Analysis Γ) → ∀ p n m u
                  → M′._≈_ (h (T.see (T.translate a) p n m u)) (T′.see (T′.translate a) p n m u)
    translate-hom empty p n m u = h-ε
    translate-hom (a ∥ b) p n m u =
      M′.trans (h-∙ _ _)
        (M′.∙-cong (translate-hom a p n m u)
          (M′.trans (translate-hom b p _ m u)
            (M′.reflexive (cong (λ s → T′.see (T′.translate b) p (n + s) m u) same))))
      where
        same : T.sites (T.translate a) ≡ T′.sites (T′.translate a)
        same = trans (T.sites-cutSites a "") (sym (T′.sites-cutSites a ""))
    translate-hom (channel s a) p n m u = translate-hom a (joinPath p s) n m u
    translate-hom (guard c a) p n m u = translate-hom a p n (bind (where′ c) m) u
    translate-hom (tally _ c) p n m u with m u
    ... | w , just r  = h-tally n p c u w r
    ... | w , nothing = h-ε
    translate-hom (withSF k v a) p n m u = translate-hom a p n (bind (weigh′ v) m) u
    translate-hom (hist1D s x e) p n m u with m u
    ... | w , just r  = h-hist (joinPath p s) x e u w r
    ... | w , nothing = h-ε
    translate-hom (letᵃ es a) p n m u = translate-hom a p n (bind (let′ es) m) u
    translate-hom (along f a) p n m u = translate-hom a p n (bind (arrow′ f) m) u
    translate-hom (each {fs} c es a) p n m u with m u
    ... | w , nothing = h-ε
    ... | w , just r  = over (lookupRow r c)
      where
        input = λ o → point w (just (innerRow {fs} o (bindRow (evalExprs u r es) r)))

        over : ∀ os
             → M′._≈_ (h (foldr (λ o s → M._∙_ (T.see (T.translate a) p n (input o) u) s) M.ε os))
                      (foldr (λ o s → M′._∙_ (T′.see (T′.translate a) p n (input o) u) s) M′.ε os)
        over []       = h-ε
        over (o ∷ os) =
          M′.trans (h-∙ _ _) (M′.∙-cong (translate-hom a p n (input o) u) (over os))

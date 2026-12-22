{-# OPTIONS --without-K --safe #-}

-- The bridge (`docs/Categories.md` §8 item 4): a translation of `Analysis` into
-- the design of §2, built only from its combinators.
--
--   * A step is a Kleisli arrow of `P X = V → ℚ × (1 + X)` (`Sim` of
--     `HEP.Category.Effect`): `where′` and `weigh′`.
--   * An observation is a function of one event, `P (Row Γ) → V → Y`, into any
--     commutative monoid `Y`. The two leaves (what a histogram and a cutflow row
--     do) are parameters.
--   * `translate-local`: the observation at `u` depends only on the input at `u`
--     (law A, so it respects `≈`).
--   * `apply-⊙`, `meaning-⨾`, `meaning-via`, `enter-each`: steps (§2.6).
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
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; _+_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 1ℚ; _*_)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
open import Level using (0ℓ)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Algebra using (AnalysisAlg; foldAnalysis)
open import HEP.DSL.Step
open import HEP.DSL.Variations using (Universe)
open import HEP.Backend.Eval using (evalExpr; evalExprs)
open import HEP.Backend.Cutflow using (cutSites)
open import HEP.Category.Effect using (Effect; Sim; module Steps)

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

weigh-at : (v : Expr Γ num) {m : P (Row Γ)} → ∀ u {w r} → m u ≡ (w , just r)
         → bind (weigh′ v) m u ≡ (w * evalExpr u r v , just r)
weigh-at v {m} u {w} {r} q = bind-local (weigh′ v) {m = m} {m′ = point w (just r)} u q

-- Steps that stay with one result per event: no `enter`.
data NoEnter : ∀ {Γ Δ} → Step Γ Δ → Set where
  nil   : NoEnter (idˢ {Γ})
  keep  : ∀ {Γ Δ} {c : Expr Γ bool} {k : Step Γ Δ} → NoEnter k → NoEnter (keep c k)
  count : ∀ {Γ Δ} {c : Expr Γ bool} {k : Step Γ Δ} → NoEnter k → NoEnter (count c k)
  weigh : ∀ {Γ Δ s} {w : Expr Γ num} {k : Step Γ Δ} → NoEnter k → NoEnter (weigh s w k)

noEnter-⨾ : {k : Step Γ Δ} {l : Step Δ Θ} → NoEnter k → NoEnter l → NoEnter (k ⨾ l)
noEnter-⨾ nil       nl = nl
noEnter-⨾ (keep n)  nl = keep (noEnter-⨾ n nl)
noEnter-⨾ (count n) nl = count (noEnter-⨾ n nl)
noEnter-⨾ (weigh n) nl = weigh (noEnter-⨾ n nl)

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
    ; onTally  = tallyᵒ
    ; onSF     = λ _ → withSFᵒ
    ; onHist1D = histᵒ
    ; onEach   = eachᵒ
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
  sites-cutSites (tally c)      p = refl
  sites-cutSites (withSF k w a) p = sites-cutSites a p
  sites-cutSites (hist1D s x e) p = refl
  sites-cutSites (each c es a)  p = sites-cutSites a p

  -- A failed event contributes nothing.
  failed : (a : Analysis Γ) → ∀ p n m u w → m u ≡ (w , nothing)
         → see (translate a) p n m u ≈ ε
  failed empty p n m u w q = ≈-refl
  failed (a ∥ b) p n m u w q =
    ≈-trans (∙-cong (failed a p n m u w q) (failed b p _ m u w q)) (identityˡ ε)
  failed (channel s a) p n m u w q = failed a (joinPath p s) n m u w q
  failed (guard c a) p n m u w q =
    failed a p n (bind (where′ c) m) u (w * 1ℚ) (bind-local (where′ c) {m = m} {m′ = point w nothing} u q)
  failed (tally c) p n m u w q = reflexive (cong (at (tallyL n p c u)) q)
  failed (withSF k v a) p n m u w q =
    failed a p n (bind (weigh′ v) m) u (w * 1ℚ) (bind-local (weigh′ v) {m = m} {m′ = point w nothing} u q)
  failed (hist1D s x e) p n m u w q =
    reflexive (cong (at (histL (joinPath p s) x e u)) q)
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

  -- The counted meaning of a step.
  meaning : (k : Step Γ Δ) → NoEnter k → CStep Γ Δ
  meaning idˢ           nil       = emptyᵒ , η
  meaning (keep c k)    (keep n)  = (emptyᵒ , where′ c) ⊙ meaning k n
  meaning (count c k)   (count n) = (tallyᵒ c , η) ⊙ meaning k n
  meaning (weigh s w k) (weigh n) = (emptyᵒ , weigh′ w) ⊙ meaning k n

  -- Composition of steps goes to composition of counted steps.
  meaning-⨾ : (k : Step Γ Δ) (l : Step Δ Θ) (nk : NoEnter k) (nl : NoEnter l)
            → meaning (k ⨾ l) (noEnter-⨾ nk nl) ≋ᶜ meaning k nk ⊙ meaning l nl
  meaning-⨾ idˢ l nil nl = ≋ᶜ-sym (⊙-identityˡ (meaning l nl))
  meaning-⨾ (keep c k) l (keep n) nl =
    ≋ᶜ-trans (⊙-congʳ (emptyᵒ , where′ c) (meaning-⨾ k l n nl))
             (≋ᶜ-sym (⊙-assoc (emptyᵒ , where′ c) (meaning k n) (meaning l nl)))
  meaning-⨾ (count c k) l (count n) nl =
    ≋ᶜ-trans (⊙-congʳ (tallyᵒ c , η) (meaning-⨾ k l n nl))
             (≋ᶜ-sym (⊙-assoc (tallyᵒ c , η) (meaning k n) (meaning l nl)))
  meaning-⨾ (weigh s w k) l (weigh n) nl =
    ≋ᶜ-trans (⊙-congʳ (emptyᵒ , weigh′ w) (meaning-⨾ k l n nl))
             (≋ᶜ-sym (⊙-assoc (emptyᵒ , weigh′ w) (meaning k n) (meaning l nl)))

  private
    -- A plain step acts by precomposition.
    plain : (f : Arrow Γ Δ) (t : CStep Δ Θ) {b : Obs Δ} (a : Obs Θ)
          → b ≋ᵒ apply t a → viaᵒ f b ≋ᵒ apply ((emptyᵒ , f) ⊙ t) a
    plain f t a ih =
      ≋ᵒ-trans (viaᵒ-cong {f = f} {g = f} (λ _ _ → refl) ih)
        (≋ᵒ-trans (≋ᵒ-sym (∥ᵒ-identityˡ _)) (≋ᵒ-sym (apply-⊙ (emptyᵒ , f) t a)))

  -- The translation of `via k a` is the counted step applied to that of `a`.
  meaning-via : (k : Step Γ Δ) (nk : NoEnter k) (a : Analysis Δ)
              → translate (via k a) ≋ᵒ apply (meaning k nk) (translate a)
  meaning-via idˢ nil a =
    ≋ᵒ-sym (≋ᵒ-trans (∥ᵒ-identityˡ _) (viaᵒ-η (translate a)))
  meaning-via (keep c k) (keep n) a = plain (where′ c) (meaning k n) (translate a) (meaning-via k n a)
  meaning-via (count c k) (count n) a =
    ≋ᵒ-trans (∥ᵒ-congʳ (tallyᵒ c)
               (≋ᵒ-trans (meaning-via k n a)
                         (≋ᵒ-sym (viaᵒ-η (apply (meaning k n) (translate a))))))
             (≋ᵒ-sym (apply-⊙ (tallyᵒ c , η) (meaning k n) (translate a)))
  meaning-via (weigh s w k) (weigh n) a =
    plain (weigh′ w) (meaning k n) (translate a) (meaning-via k n a)

  -- `count` goes to what is recorded, and leaves the step alone.
  count-record : (c : Expr Γ bool) (k : Step Γ Δ) (n : NoEnter k)
               → proj₁ (meaning (count c k) (count n)) ≋ᵒ tallyᵒ c ∥ᵒ proj₁ (meaning k n)
  count-record c k n = ∥ᵒ-congʳ (tallyᵒ c) (viaᵒ-η (proj₁ (meaning k n)))

  count-step : (c : Expr Γ bool) (k : Step Γ Δ) (n : NoEnter k)
             → ∀ r u → proj₂ (meaning (count c k) (count n)) r u ≡ proj₂ (meaning k n) r u
  count-step c k n r u = η-bind (proj₂ (meaning k n)) r u

  -- `enter` is not a step: it is `each`, on the analysis after it.
  enter-each : ∀ {fs vs} (c : Ref Γ (objs fs)) (es : Exprs Γ vs)
                 (k : Step (inner fs (vars vs ++ˡ Γ)) Δ) (a : Analysis Δ)
             → translate (via (enter c es k) a) ≡ eachᵒ c es (translate (via k a))
  enter-each c es k a = refl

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
    translate-hom (tally c) p n m u with m u
    ... | w , just r  = h-tally n p c u w r
    ... | w , nothing = h-ε
    translate-hom (withSF k v a) p n m u = translate-hom a p n (bind (weigh′ v) m) u
    translate-hom (hist1D s x e) p n m u with m u
    ... | w , just r  = h-hist (joinPath p s) x e u w r
    ... | w , nothing = h-ε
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

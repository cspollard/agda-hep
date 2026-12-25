{-# OPTIONS --without-K --safe #-}

-- The ways to add one event to an output (`HEP.Backend.Accumulation`) agree.
--
-- An event keeps a list of values, each with its cell and what it adds to the
-- sums there: `items : List (ℕ × S)`, `S` a commutative monoid. It should add
--
--     c ↦ end (total items c),     total items c = Σ_{(c′ , s) ∈ items, c′ = c} s,
--
-- to the output `ℕ → N`, `N` another commutative monoid, where `end : S → N`
-- sends 0 to 0 but need not be a homomorphism. For a written output `S` and `N`
-- are vectors of numbers, and this is its `of` (`total-sumsOf`).
--
-- To end a cell is to add `end` of its sums to the output and to set them to
-- zero (`close`). It leaves `out c ∙ end (sums c)` as it was, so to end any list
-- of cells that covers those touched gives the output wanted and leaves the
-- scratch zero (`closeAll-output`, `closeAll-clean`), also if a cell is in the
-- list twice or was not touched. Hence `slotted`, `scanned`, `carried` and
-- `direct`, and `events` for all events of a run.
module HEP.Semantics.Accumulate where

open import Algebra.Bundles using (CommutativeMonoid)
open import Data.Bool.Base using (Bool; true; false; T; not; _∨_; if_then_else_)
open import Data.List.Base using (List; []; _∷_; concatMap; foldl; foldr; length; map; null; upTo)
import Data.List.Properties as LP
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Membership.Propositional.Properties using (∈-upTo⁺)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _<_; s≤s; _≡ᵇ_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ) renaming (_+_ to _+ℚ_)
open import Data.Unit.Base using (tt)
open import Data.Vec.Base using (zipWith)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Negation.Core using (contradiction)

open import HEP.DSL.Types
open import HEP.DSL.Analysis using (Analysis)
open import HEP.DSL.Output using (Written; inputs; sums; keeps; cells)
import HEP.Backend.Accumulation as Accumulation
open import HEP.Semantics.Bounded using (cut; kept-atMost)
open import HEP.Semantics.Specification using (observed; meaningEvent; keptAt)
open import HEP.Semantics.Written

private variable
  Γ : Schema

private
  ≡ᵇ-refl : ∀ i → (i ≡ᵇ i) ≡ true
  ≡ᵇ-refl zero    = refl
  ≡ᵇ-refl (suc i) = ≡ᵇ-refl i

  ≡ᵇ-true : ∀ i j → (i ≡ᵇ j) ≡ true → i ≡ j
  ≡ᵇ-true i j p = ℕP.≡ᵇ⇒≡ i j (subst T (sym p) tt)

------------------------------------------------------------------------
-- One event
------------------------------------------------------------------------

module Accumulate (Sums Values : CommutativeMonoid 0ℓ 0ℓ) where
  private
    module S = CommutativeMonoid Sums
    module N = CommutativeMonoid Values

  module _ (end : S.Carrier → N.Carrier) (end-cong : ∀ {s t} → s S.≈ t → end s N.≈ end t)
           (end-ε : end S.ε N.≈ N.ε) where

    Item : Set
    Item = ℕ × S.Carrier

    -- The output, and the sums of the event so far.
    Output Scratch : Set
    Output  = ℕ → N.Carrier
    Scratch = ℕ → S.Carrier

    single : Item → Scratch
    single (i , s) c = if i ≡ᵇ c then s else S.ε

    total : List Item → Scratch
    total xs c = foldr (λ x t → single x c S.∙ t) S.ε xs

    -- What the event should add.
    wanted : List Item → Output → Output
    wanted xs o c = o c N.∙ end (total xs c)

    ------------------------------------------------------------------
    -- The scratch
    ------------------------------------------------------------------

    keep : Scratch → Item → Scratch
    keep t x c = t c S.∙ single x c

    kept : ∀ xs t c → foldl keep t xs c S.≈ t c S.∙ total xs c
    kept []       t c = S.sym (S.identityʳ (t c))
    kept (x ∷ xs) t c = S.trans (kept xs (keep t x) c) (S.assoc (t c) (single x c) (total xs c))

    close : ℕ → Output × Scratch → Output × Scratch
    close i (o , t) =
        (λ c → o c N.∙ (if i ≡ᵇ c then end (t i) else N.ε))
      , (λ c → if i ≡ᵇ c then S.ε else t c)

    -- What the output will be if the event ends.
    due : Output × Scratch → Output
    due (o , t) c = o c N.∙ end (t c)

    close-due : ∀ i ot c → due (close i ot) c N.≈ due ot c
    close-due i (o , t) c = by (i ≡ᵇ c) refl
      where
        by : ∀ b → (i ≡ᵇ c) ≡ b
           → (o c N.∙ (if b then end (t i) else N.ε)) N.∙ end (if b then S.ε else t c)
             N.≈ o c N.∙ end (t c)
        by true  p =
          N.trans (N.∙-congˡ end-ε)
            (N.trans (N.identityʳ _)
              (N.∙-congˡ (N.reflexive (cong (λ j → end (t j)) (≡ᵇ-true i c p)))))
        by false _ = N.∙-congʳ (N.identityʳ (o c))

    closeAll : List ℕ → Output × Scratch → Output × Scratch
    closeAll is ot = foldl (λ ot i → close i ot) ot is

    -- `is` has every cell that is not zero.
    Covers : List ℕ → Scratch → Set
    Covers is t = ∀ c → c ∉ is → t c S.≈ S.ε

    private
      covers-close : ∀ i is o t → Covers (i ∷ is) t → Covers is (proj₂ (close i (o , t)))
      covers-close i is o t cov c c∉ = by (i ≡ᵇ c) refl
        where
          by : ∀ b → (i ≡ᵇ c) ≡ b → (if b then S.ε else t c) S.≈ S.ε
          by true  _ = S.refl
          by false p = cov c λ
            { (here c≡i) → contradiction (trans (sym (trans (cong (i ≡ᵇ_) c≡i) (≡ᵇ-refl i))) p) λ ()
            ; (there c∈) → c∉ c∈ }

    closeAll-clean : ∀ is o t → Covers is t → ∀ c → proj₂ (closeAll is (o , t)) c S.≈ S.ε
    closeAll-clean []       o t cov c = cov c λ ()
    closeAll-clean (i ∷ is) o t cov   =
      closeAll-clean is _ _ (covers-close i is o t cov)

    closeAll-output : ∀ is o t → Covers is t → ∀ c → proj₁ (closeAll is (o , t)) c N.≈ due (o , t) c
    closeAll-output []       o t cov c =
      N.sym (N.trans (N.∙-congˡ (N.trans (end-cong (cov c λ ())) end-ε)) (N.identityʳ (o c)))
    closeAll-output (i ∷ is) o t cov c =
      N.trans (closeAll-output is _ _ (covers-close i is o t cov) c) (close-due i (o , t) c)

    ------------------------------------------------------------------
    -- The ways
    ------------------------------------------------------------------

    -- Only the cells of the items are not zero.
    total-covers : ∀ xs → Covers (map proj₁ xs) (total xs)
    total-covers []             c c∉ = S.refl
    total-covers ((i , s) ∷ xs) c c∉ =
      S.trans (S.∙-cong (by (i ≡ᵇ c) refl) (total-covers xs c (λ c∈ → c∉ (there c∈))))
              (S.identityˡ S.ε)
      where
        by : ∀ b → (i ≡ᵇ c) ≡ b → (if b then s else S.ε) S.≈ S.ε
        by true  p = contradiction (here (sym (≡ᵇ-true i c p))) c∉
        by false _ = S.refl

    -- An event with a scratch: keep the items in it, then end the cells `is`.
    Clean : Scratch → Set
    Clean t = ∀ c → t c S.≈ S.ε

    through : List ℕ → List Item → Output × Scratch → Output × Scratch
    through is xs (o , t) = closeAll is (o , foldl keep t xs)

    private
      filled : ∀ xs t → Clean t → ∀ c → foldl keep t xs c S.≈ total xs c
      filled xs t clean c = S.trans (kept xs t c) (S.trans (S.∙-congʳ (clean c)) (S.identityˡ _))

    module _ (is : List ℕ) (xs : List Item) (cov : Covers is (total xs))
             (o : Output) (t : Scratch) (clean : Clean t) where
      private
        cov′ : Covers is (foldl keep t xs)
        cov′ c c∉ = S.trans (filled xs t clean c) (cov c c∉)

      through-output : ∀ c → proj₁ (through is xs (o , t)) c N.≈ wanted xs o c
      through-output c =
        N.trans (closeAll-output is o _ cov′ c) (N.∙-congˡ (end-cong (filled xs t clean c)))

      through-clean : Clean (proj₂ (through is xs (o , t)))
      through-clean = closeAll-clean is o _ cov′

    -- `slotted`: each turn of a site has a slot for its cell, whether or not it
    -- keeps a value. The slots are visited up to the last turn that does.
    Turn : Set
    Turn = Bool × Item

    keptOf : List Turn → List Item
    keptOf []                = []
    keptOf ((b , x) ∷ ts) = if b then x ∷ keptOf ts else keptOf ts

    visited : List Turn → List ℕ
    visited []             = []
    visited ((b , x) ∷ ts) = if b ∨ not (null (visited ts)) then proj₁ x ∷ visited ts else []

    slotted : List Turn → Output × Scratch → Output × Scratch
    slotted ts = through (visited ts) (keptOf ts)

    private
      visited-kept : ∀ ts {c} → c ∈ map proj₁ (keptOf ts) → c ∈ visited ts
      visited-kept ((true  , x) ∷ ts) (here p)   = here p
      visited-kept ((true  , x) ∷ ts) (there c∈) = there (visited-kept ts c∈)
      visited-kept ((false , x) ∷ ts) c∈         = by (visited ts) (visited-kept ts c∈)
        where
          by : ∀ vs {c} → c ∈ vs → c ∈ (if not (null vs) then proj₁ x ∷ vs else [])
          by (_ ∷ _) = there

      slots-cover : ∀ ts → Covers (visited ts) (total (keptOf ts))
      slots-cover ts c c∉ = total-covers (keptOf ts) c (λ c∈ → c∉ (visited-kept ts c∈))

    slotted-output : ∀ ts o t → Clean t → ∀ c → proj₁ (slotted ts (o , t)) c N.≈ wanted (keptOf ts) o c
    slotted-output ts = through-output (visited ts) (keptOf ts) (slots-cover ts)

    slotted-clean : ∀ ts o t → Clean t → Clean (proj₂ (slotted ts (o , t)))
    slotted-clean ts = through-clean (visited ts) (keptOf ts) (slots-cover ts)

    -- `scanned`: all cells are ended.
    scanned : ℕ → List Item → Output × Scratch → Output × Scratch
    scanned n = through (upTo n)

    Within : ℕ → List Item → Set
    Within n = All (λ x → proj₁ x < n)

    private
      scan-covers : ∀ n xs → Within n xs → Covers (upTo n) (total xs)
      scan-covers n xs w c c∉ = total-covers xs c (λ c∈ → c∉ (inside xs w c∈))
        where
          inside : ∀ ys → Within n ys → c ∈ map proj₁ ys → c ∈ upTo n
          inside (_ ∷ _)  (p ∷ _) (here refl) = ∈-upTo⁺ p
          inside (_ ∷ ys) (_ ∷ w) (there c∈)  = inside ys w c∈

    scanned-output : ∀ n xs → Within n xs → ∀ o t → Clean t
                   → ∀ c → proj₁ (scanned n xs (o , t)) c N.≈ wanted xs o c
    scanned-output n xs w = through-output (upTo n) xs (scan-covers n xs w)

    scanned-clean : ∀ n xs → Within n xs → ∀ o t → Clean t → Clean (proj₂ (scanned n xs (o , t)))
    scanned-clean n xs w = through-clean (upTo n) xs (scan-covers n xs w)

    -- `carried`: with one cell, the sums are one element.
    carried : List Item → Output → Output
    carried xs o c =
      o c N.∙ (if 0 ≡ᵇ c then end (foldl (λ t x → t S.∙ proj₂ x) S.ε xs) else N.ε)

    carried-output : ∀ xs → Within 1 xs → ∀ o c → carried xs o c N.≈ wanted xs o c
    carried-output xs w o zero = N.∙-congˡ (end-cong (S.trans (added xs w S.ε) (S.identityˡ _)))
      where
        added : ∀ ys → Within 1 ys → ∀ t
             → foldl (λ t x → t S.∙ proj₂ x) t ys S.≈ t S.∙ total ys 0
        added []              []           t = S.sym (S.identityʳ t)
        added ((zero , s) ∷ ys) (_ ∷ w)    t = S.trans (added ys w (t S.∙ s)) (S.assoc t s _)
        added ((suc _ , _) ∷ _) (s≤s () ∷ _)
    carried-output xs w o (suc c) =
      N.∙-congˡ (N.sym (N.trans (end-cong (none xs w)) end-ε))
      where
        none : ∀ ys → Within 1 ys → total ys (suc c) S.≈ S.ε
        none []                []           = S.refl
        none ((zero , s) ∷ ys) (_ ∷ w)      = S.trans (S.identityˡ _) (none ys w)
        none ((suc _ , _) ∷ _) (s≤s () ∷ _)

    -- `direct`: `end` of each item goes to the output. Right for one item, or none.
    direct : List Item → Output → Output
    direct xs o = foldl (λ o x c → o c N.∙ (if proj₁ x ≡ᵇ c then end (proj₂ x) else N.ε)) o xs

    direct-output : ∀ xs → length xs ≤ 1 → ∀ o c → direct xs o c N.≈ wanted xs o c
    direct-output []             _ o c = N.sym (N.trans (N.∙-congˡ end-ε) (N.identityʳ (o c)))
    direct-output ((i , s) ∷ []) _ o c = N.∙-congˡ (by (i ≡ᵇ c))
      where
        by : ∀ b → (if b then end s else N.ε) N.≈ end ((if b then s else S.ε) S.∙ S.ε)
        by true  = end-cong (S.sym (S.identityʳ s))
        by false = N.sym (N.trans (end-cong (S.identityʳ S.ε)) end-ε)
    direct-output (_ ∷ _ ∷ _) (s≤s ())

    ------------------------------------------------------------------
    -- All events
    ------------------------------------------------------------------

    module _ {E : Set} (items : E → List Item) where

      -- What a run should add.
      runs : List E → Output
      runs es c = foldr (λ e n → end (total (items e) c) N.∙ n) N.ε es

      private
        next : ∀ e es o o′ c → o′ N.≈ wanted (items e) o c
             → o′ N.∙ runs es c N.≈ o c N.∙ runs (e ∷ es) c
        next e es o o′ c p = N.trans (N.∙-congʳ p) (N.assoc _ _ _)

      -- With a scratch: a step that adds what is wanted and leaves the scratch
      -- zero, if it was, adds up over events.
      events : (step : E → Output × Scratch → Output × Scratch)
             → (∀ e o t → Clean t → ∀ c → proj₁ (step e (o , t)) c N.≈ wanted (items e) o c)
             → (∀ e o t → Clean t → Clean (proj₂ (step e (o , t))))
             → ∀ es o t → Clean t
             → ∀ c → proj₁ (foldl (λ ot e → step e ot) (o , t) es) c N.≈ o c N.∙ runs es c
      events step out clean []       o t q c = N.sym (N.identityʳ (o c))
      events step out clean (e ∷ es) o t q c =
        N.trans (events step out clean es _ _ (clean e o t q) c)
                (next e es o _ c (out e o t q c))

    slotted-events : ∀ {E : Set} (turns : E → List Turn) → ∀ es o t → Clean t
                   → ∀ c → proj₁ (foldl (λ ot e → slotted (turns e) ot) (o , t) es) c
                           N.≈ o c N.∙ runs (λ e → keptOf (turns e)) es c
    slotted-events turns = events (λ e → keptOf (turns e)) (λ e → slotted (turns e))
                             (λ e → slotted-output (turns e)) (λ e → slotted-clean (turns e))

------------------------------------------------------------------------
-- For a written output
------------------------------------------------------------------------

module _ {ys} (W : Written ys) (θ : ORow (inputs W)) where
  open Accumulate (vecs (length (sums W))) (vecs (length (keeps W)))
  private
    end′ = endOf W θ
    ε′   = end-zero W θ

    item : ℚ × ORow ys → Item end′ (cong end′) ε′
    item e = cellOf (cells W) (proj₂ e) , eachOf W θ e

  total-sumsOf : ∀ bag c → total end′ (cong end′) ε′ (map item bag) c ≡ sumsOf W θ bag c
  total-sumsOf []        c = refl
  total-sumsOf (e ∷ bag) c = cong (zipWith _+ℚ_ (inCell W θ c e)) (total-sumsOf bag c)

  -- With slots, the events of a sample add to the cells of the output what the
  -- specification says, for the first `m` objects of each collection, if the
  -- turns that keep a value keep what the meaning does.
  slotted-observed
    : ∀ m u (a : Analysis Γ) h (turns : Event Γ → List (Turn end′ (cong end′) ε′))
    → (∀ e → keptOf end′ (cong end′) ε′ (turns e)
             ≡ map item (concatMap (keptAt h ys) (meaningEvent u a (cut m e))))
    → ∀ es o t → Clean end′ (cong end′) ε′ t
    → ∀ c → proj₁ (foldl (λ ot e → slotted end′ (cong end′) ε′ (turns e) ot) (o , t) es) c
            ≡ zipWith _+ℚ_ (o c) (observed u a h W θ (map (cut m) es) c)
  slotted-observed m u a h turns keeps-it es o t clean c =
    trans (slotted-events end′ (cong end′) ε′ turns es o t clean c)
          (cong (zipWith _+ℚ_ (o c)) (same es))
    where
      bag : Event _ → List (ℚ × ORow ys)
      bag e = concatMap (keptAt h ys) (meaningEvent u a (cut m e))

      same : ∀ es → runs end′ (cong end′) ε′ (λ e → keptOf end′ (cong end′) ε′ (turns e)) es c
                  ≡ observed u a h W θ (map (cut m) es) c
      same []       = refl
      same (e ∷ es) =
        cong₂ (zipWith _+ℚ_)
          (cong end′ (trans (cong (λ xs → total end′ (cong end′) ε′ xs c) (keeps-it e))
                            (total-sumsOf (bag e) c)))
          (same es)

  -- An event keeps no more values than the syntax has slots.
  slots-suffice : ∀ m u (a : Analysis Γ) h e
    → let open Accumulation m in
      length (map item (concatMap (keptAt h ys) (meaningEvent u a (cut m e))))
        ≤ atMost h "" (counted foldᵏ a)
  slots-suffice m u a h e =
    subst (_≤ _) (sym (LP.length-map item (concatMap (keptAt h ys) (meaningEvent u a (cut m e)))))
          (kept-atMost m h ys u a e)

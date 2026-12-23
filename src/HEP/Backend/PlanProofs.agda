{-# OPTIONS --without-K --safe #-}

-- Facts about the plan that a kernel's correctness rests on: different
-- universes and different histograms get different slots, every histogram a
-- program fills is in the plan, and the slots listed as copies of nominal are
-- exactly the ones that are not filled.
module HEP.Backend.PlanProofs where

open import Data.Bool.Base using (Bool; true; false; not; T; if_then_else_)
open import Data.Bool.ListAction using (any)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; map; concatMap; filterᵇ)
open import Data.List.Membership.Propositional using (_∈_; find; lose)
open import Data.List.Membership.Propositional.Properties
  using (∈-map⁺; ∈-map⁻; ∈-filter⁺; ∈-filter⁻; ∈-concatMap⁺; ∈-concatMap⁻;
         ∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
import Data.List.Relation.Unary.Unique.Propositional.Properties as UniqueP
open import Data.Maybe.Base using (just; nothing)
open import Data.Maybe.Properties using (just-injective)
open import Data.Nat.Base using (ℕ; suc; _≡ᵇ_)
open import Data.Nat.Properties using (_≟_; suc-injective; ≡⇒≡ᵇ)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ)
open import Data.String.Base using (String)
open import Data.Sum.Base using (inj₁; inj₂)
import Data.String.Properties as StrP
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Decidable.Core using (yes; no; T?)

open import HEP.DSL.Types using (Schema; Axis; Row; innerRow; lookupRow; bindRow)
open import HEP.DSL.Analysis
open import HEP.DSL.Arrow using (valuesOf)
open import HEP.DSL.Variations using (Universe; universes; unionℕ; exprVars; exprsVars; variations)
open import HEP.DSL.Dependence using (reaches; selects)
open import HEP.Backend.Eval using (evalExprs; evalExpr)
open import HEP.Core.Program
open import HEP.Backend.Static using (programHists)
open import HEP.Backend.StaticProofs using (MemHist; unionHists-memˡ; unionHists-memʳ)
open import HEP.Backend.Plan

private
  variable
    Γ : Schema

------------------------------------------------------------------------
-- The variations of an analysis are listed once each
------------------------------------------------------------------------

private
  absent : ∀ k zs → any (k ≡ᵇ_) zs ≡ false → All (k ≢_) zs
  absent k []       _ = []
  absent k (z ∷ zs) p with k ≡ᵇ z in eq
  ... | false = differ ∷ absent k zs p
    where
      differ : k ≢ z
      differ k≡z = subst T eq (≡⇒≡ᵇ k z k≡z)

unionℕ-unique : ∀ xs {ys} → Unique ys → Unique (unionℕ xs ys)
unionℕ-unique []       u = u
unionℕ-unique (k ∷ xs) {ys} u
  with any (k ≡ᵇ_) (unionℕ xs ys) in eq
... | true  = unionℕ-unique xs u
... | false = absent k _ eq ∷ unionℕ-unique xs u

exprVars-unique : ∀ {Γ τ} (e : Expr Γ τ) → Unique (exprVars e)
exprsVars-unique : ∀ {Γ fs} (es : Exprs Γ fs) → Unique (exprsVars es)
exprVars-unique (col _)      = []
exprVars-unique (lit _)      = []
exprVars-unique (litB _)     = []
exprVars-unique (fold _ items start step result) =
  unionℕ-unique (exprsVars items)
    (unionℕ-unique (exprsVars start)
      (unionℕ-unique (exprsVars step) (exprVars-unique result)))
exprVars-unique (add a b)    = unionℕ-unique (exprVars a) (exprVars-unique b)
exprVars-unique (mul a b)    = unionℕ-unique (exprVars a) (exprVars-unique b)
exprVars-unique (ge a b)     = unionℕ-unique (exprVars a) (exprVars-unique b)
exprVars-unique (eqN a b)    = unionℕ-unique (exprVars a) (exprVars-unique b)
exprVars-unique (andB a b)   = unionℕ-unique (exprVars a) (exprVars-unique b)
exprVars-unique (orB a b)    = unionℕ-unique (exprVars a) (exprVars-unique b)
exprVars-unique (notB a)     = exprVars-unique a
exprVars-unique (ite c t f)  =
  unionℕ-unique (exprVars c) (unionℕ-unique (exprVars t) (exprVars-unique f))
exprVars-unique (varied v a b) =
  unionℕ-unique (v ∷ []) (unionℕ-unique (exprVars a) (exprVars-unique b))

exprsVars-unique done         = []
exprsVars-unique (n ≔ e ⨾ es) = unionℕ-unique (exprVars e) (exprsVars-unique es)

variations-unique : ∀ (a : Analysis Γ) → Unique (variations a)
variations-unique empty          = []
variations-unique (a ∥ b)        = unionℕ-unique (variations a) (variations-unique b)
variations-unique (channel s a)  = variations-unique a
variations-unique (guard c a)    = unionℕ-unique (exprVars c) (variations-unique a)
variations-unique (tally n c)    = exprVars-unique c
variations-unique (withSF k w a) = unionℕ-unique (exprVars w) (variations-unique a)
variations-unique (hist1D n x e) = exprVars-unique e
variations-unique (each c es a)  =
  unionℕ-unique (exprsVars es) (variations-unique a)
variations-unique (bind es a)    =
  unionℕ-unique (exprsVars es) (variations-unique a)
variations-unique (along f a)    =
  unionℕ-unique (exprsVars (valuesOf f)) (variations-unique a)

universes-unique : ∀ {vs} → Unique vs → Unique (universes vs)
universes-unique {vs} u = fresh vs ∷ UniqueP.map⁺ just-injective u
  where
    fresh : ∀ ws → All (nothing ≢_) (map just ws)
    fresh []       = []
    fresh (w ∷ ws) = (λ ()) ∷ fresh ws

∈-universes : ∀ {x vs} → just x ∈ universes vs → x ∈ vs
∈-universes (there m) with ∈-map⁻ just m
... | y , y∈ , refl = y∈

------------------------------------------------------------------------
-- Slots determine what they are slots of
------------------------------------------------------------------------

private
  -- `findVarIdx (just v) xs` is one more than the position of `v`.
  just-inj : ∀ {v w} xs → v ∈ xs → w ∈ xs
           → findVarIdx (just v) xs ≡ findVarIdx (just w) xs → v ≡ w
  just-inj {v} {w} (x ∷ xs) p q e with v ≟ x | w ≟ x
  ... | yes v≡x | yes w≡x = trans v≡x (sym w≡x)
  just-inj (x ∷ xs) (here v≡x) q e | no v≢x | _ = ⊥-elim (v≢x v≡x)
  just-inj (x ∷ xs) p (here w≡x) e | _ | no w≢x = ⊥-elim (w≢x w≡x)
  just-inj (x ∷ xs) (there p) (there q) e | no _ | no _ =
    just-inj xs p q (cong suc (suc-injective (suc-injective e)))

slot-injective : ∀ {u u′ vs} → u ∈ universes vs → u′ ∈ universes vs
               → findVarIdx u vs ≡ findVarIdx u′ vs → u ≡ u′
slot-injective {nothing} {nothing} _ _ _  = refl
slot-injective {nothing} {just _}  _ _ ()
slot-injective {just _}  {nothing} _ _ ()
slot-injective {just v}  {just w}  {vs} p q e =
  cong just (just-inj vs (∈-universes p) (∈-universes q) e)

histIdx-injective : ∀ {k j xs} → MemHist k xs → MemHist j xs
                  → findHistIdx k xs ≡ findHistIdx j xs → k ≡ j
histIdx-injective {k} {j} {(x , _) ∷ xs} p q e with k StrP.≟ x | j StrP.≟ x
... | yes k≡x | yes j≡x = trans k≡x (sym j≡x)
histIdx-injective (here k≡x) q e | no k≢x | _ = ⊥-elim (k≢x k≡x)
histIdx-injective p (here j≡x) e | _ | no j≢x = ⊥-elim (j≢x j≡x)
histIdx-injective (there p) (there q) e | no _ | no _ =
  histIdx-injective p q (suc-injective e)

------------------------------------------------------------------------
-- Every histogram a program fills is in the plan
------------------------------------------------------------------------

-- A property of the sites of the histogram emissions.
OnFill : (String × Axis → Set) → Emission → Set
OnFill Q (emission moments site _ _) = Q site
OnFill Q (emission counts _ _ _)     = ⊤

private
  weaken : ∀ {Q R : String × Axis → Set} → (∀ s → Q s → R s)
         → ∀ {es} → All (OnFill Q) es → All (OnFill R) es
  weaken f = All.map λ { {emission moments s _ _} q → f s q
                       ; {emission counts _ _ _}  _ → tt }

run-sites : ∀ (prog : Program Γ) u r w
          → All (OnFill (_∈ histSites prog)) (run u r w prog)
run-sites skip u r w = []
run-sites (a & b) u r w =
  AllP.++⁺ (weaken (λ _ → ∈-++⁺ˡ) (run-sites a u r w))
           (weaken (λ _ → ∈-++⁺ʳ (histSites a)) (run-sites b u r w))
run-sites (onlyIf c a) u r w with evalExpr u r c
... | true  = run-sites a u r w
... | false = []
run-sites (scale v a) u r w = run-sites a u r _
run-sites (put moments s e) u r w = here refl ∷ []
run-sites (put counts k e)  u r w = tt ∷ []
run-sites (define es a) u r w = run-sites a u _ w
run-sites (forObjects {fs} c es a) u r w =
  AllP.concat⁺ (AllP.map⁺
    (All.universal (λ o → run-sites a u (innerRow {fs} o (bindRow (evalExprs u r es) r)) w)
                   (lookupRow r c)))

sites-planned : ∀ (prog : Program Γ) {s} → s ∈ histSites prog
              → MemHist (proj₁ s) (programHists prog)
sites-planned (a & b) m with ∈-++⁻ (histSites a) m
... | inj₁ p = unionHists-memˡ (sites-planned a p)
... | inj₂ q = unionHists-memʳ {xs = programHists a} (sites-planned b q)
sites-planned (onlyIf c a) m = sites-planned a m
sites-planned (scale v a) m = sites-planned a m
sites-planned (put moments site e) (here refl) = here refl
sites-planned (forObjects c es a) m = sites-planned a m
sites-planned (define es a) m = sites-planned a m

------------------------------------------------------------------------
-- The slots copied from nominal
------------------------------------------------------------------------

module _ (a : Analysis Γ) where
  private
    p  = planOf a
    vs = planVars p
    hs = planHists p

    slot : ℕ → String × Axis → ℕ × ℕ
    slot v h = findVarIdx (just v) vs , findHistIdx (proj₁ h) hs

    unreached : ℕ → List (String × Axis)
    unreached v = filterᵇ (λ h → not (reaches a v (proj₁ h))) hs

    to-T : ∀ {b} → b ≡ false → T (not b)
    to-T refl = tt

    from-T : ∀ {b} → T (not b) → b ≡ false
    from-T {false} _ = refl

  nominalCopies-complete
    : ∀ {v path ax} → v ∈ vs → (path , ax) ∈ hs → reaches a v path ≡ false
    → (findVarIdx (just v) vs , findHistIdx path hs) ∈ nominalCopies a
  nominalCopies-complete {v} v∈ h∈ q =
    ∈-concatMap⁺ (λ v → map (slot v) (unreached v))
      (lose v∈ (∈-map⁺ (slot v) (∈-filter⁺ (λ h → T? (not (reaches a v (proj₁ h)))) h∈ (to-T q))))

  nominalCopies-sound
    : ∀ {x} → x ∈ nominalCopies a
    → Σ ℕ λ v → Σ (String × Axis) λ h →
        v ∈ vs × h ∈ hs × reaches a v (proj₁ h) ≡ false × x ≡ slot v h
  nominalCopies-sound m
    with find (∈-concatMap⁻ (λ v → map (slot v) (unreached v)) m)
  ... | v , v∈ , m′ with ∈-map⁻ (slot v) m′
  ... | h , h∈ , eq with ∈-filter⁻ (λ h → T? (not (reaches a v (proj₁ h)))) {xs = hs} h∈
  ... | h∈hs , t = v , h , v∈ , h∈hs , from-T t , eq

  private
    unselected : List ℕ
    unselected = filterᵇ (λ v → not (selects v a)) vs

  cutCopies-complete
    : ∀ {v} → v ∈ vs → selects v a ≡ false → findVarIdx (just v) vs ∈ cutCopies a
  cutCopies-complete v∈ q =
    ∈-map⁺ (λ v → findVarIdx (just v) vs)
      (∈-filter⁺ (λ v → T? (not (selects v a))) v∈ (to-T q))

  cutCopies-sound
    : ∀ {x} → x ∈ cutCopies a
    → Σ ℕ λ v → v ∈ vs × selects v a ≡ false × x ≡ findVarIdx (just v) vs
  cutCopies-sound m with ∈-map⁻ (λ v → findVarIdx (just v) vs) m
  ... | v , v∈ , eq with ∈-filter⁻ (λ v → T? (not (selects v a))) {xs = vs} v∈
  ... | v∈vs , t = v , v∈vs , from-T t , eq

{-# OPTIONS --without-K --safe #-}

-- Facts about the plan that a kernel's correctness rests on: different
-- points and different histograms get different slots, every histogram a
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
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Properties using (suc-injective)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ)
open import Data.String.Base using (String)
open import Data.Sum.Base using (inj₁; inj₂)
import Data.String.Properties as StrP
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Decidable.Core using (yes; no; T?; proof; does)
open import Relation.Nullary.Reflects using (Reflects; invert)

open import HEP.DSL.Types using (Schema; Axis; Row; innerRow; lookupRow; bindRow; objects)
open import HEP.DSL.Analysis
open import HEP.DSL.Arrow using (valuesOf)
open import HEP.DSL.Generators using (varsˡ; varsᵍ)
open import HEP.DSL.Point
  using (Shift; Point; nominal; atShift; unionˢ; shiftOf; _≟ˢ_; _≟ᵖᵗ_)
open import HEP.DSL.Point using (Point)
open import HEP.DSL.Variations
  using (universes; exprVars; exprsVars; variations; defaultPoints)
open import HEP.DSL.Dependence using (reaches; selects)
open import HEP.Backend.Eval using (evalExprs; evalExpr)
open import HEP.Core.Program
open import HEP.Backend.Static using (programHists)
open import HEP.Backend.StaticProofs using (MemHist; unionHists-memˡ; unionHists-memʳ)
open import HEP.Backend.Plan

open FreeAnalyses using (leaf; act)

private
  variable
    Γ : Schema

------------------------------------------------------------------------
-- The shifts of an analysis are listed once each, and so are its points
------------------------------------------------------------------------

private
  absent : ∀ (k : Shift) zs → any (λ x → does (k ≟ˢ x)) zs ≡ false → All (k ≢_) zs
  absent k []       _ = []
  absent k (z ∷ zs) p with does (k ≟ˢ z) in eq
  ... | false = invert (subst (Reflects (k ≡ z)) eq (proof (k ≟ˢ z))) ∷ absent k zs p

unionˢ-unique : ∀ xs {ys} → Unique ys → Unique (unionˢ xs ys)
unionˢ-unique []       u = u
unionˢ-unique (k ∷ xs) {ys} u
  with any (λ x → does (k ≟ˢ x)) (unionˢ xs ys) in eq
... | true  = unionˢ-unique xs u
... | false = absent k _ eq ∷ unionˢ-unique xs u

exprVars-unique : ∀ {Γ τ} (e : Expr Γ τ) → Unique (exprVars e)
exprsVars-unique : ∀ {Γ fs} (es : Exprs Γ fs) → Unique (exprsVars es)
exprVars-unique (col _)      = []
exprVars-unique (lit _)      = []
exprVars-unique (litB _)     = []
exprVars-unique (fold _ items start step result) =
  unionˢ-unique (exprsVars items)
    (unionˢ-unique (exprsVars start)
      (unionˢ-unique (exprsVars step) (exprVars-unique result)))
exprVars-unique (add a b)    = unionˢ-unique (exprVars a) (exprVars-unique b)
exprVars-unique (mul a b)    = unionˢ-unique (exprVars a) (exprVars-unique b)
exprVars-unique (ge a b)     = unionˢ-unique (exprVars a) (exprVars-unique b)
exprVars-unique (eqN a b)    = unionˢ-unique (exprVars a) (exprVars-unique b)
exprVars-unique (andB a b)   = unionˢ-unique (exprVars a) (exprVars-unique b)
exprVars-unique (orB a b)    = unionˢ-unique (exprVars a) (exprVars-unique b)
exprVars-unique (notB a)     = exprVars-unique a
exprVars-unique (ite c t f)  =
  unionˢ-unique (exprVars c) (unionˢ-unique (exprVars t) (exprVars-unique f))
exprVars-unique (varied p s a b) =
  unionˢ-unique (shiftOf p s) (unionˢ-unique (exprVars a) (exprVars-unique b))

exprsVars-unique done         = []
exprsVars-unique (n ≔ e ⨾ es) = unionˢ-unique (exprVars e) (exprsVars-unique es)

variations-unique : ∀ (a : Analysis Γ) → Unique (variations a)
variations-unique empty     = []
variations-unique (a ∥ b)   = unionˢ-unique (variations a) (variations-unique b)
variations-unique (leaf l)  = unionˢ-unique (varsˡ l) []
variations-unique (act g a) = unionˢ-unique (varsᵍ g) (variations-unique a)

private
  atShift-injective : ∀ {x y} → atShift x ≡ atShift y → x ≡ y
  atShift-injective refl = refl

  -- A shift alone is never the nominal point.
  atShifts-nominal : ∀ xs → All (nominal ≢_) (map atShift xs)
  atShifts-nominal []       = []
  atShifts-nominal (x ∷ xs) = (λ ()) ∷ atShifts-nominal xs

defaultPoints-unique : ∀ (a : Analysis Γ) → Unique (defaultPoints a)
defaultPoints-unique a = UniqueP.map⁺ atShift-injective (variations-unique a)

nominal∉defaultPoints : ∀ (a : Analysis Γ) → All (nominal ≢_) (defaultPoints a)
nominal∉defaultPoints a = atShifts-nominal (variations a)

universes-unique : ∀ {πs} → All (nominal ≢_) πs → Unique πs → Unique (universes πs)
universes-unique n u = n ∷ u

∈-universes : ∀ {π πs} → π ≢ nominal → π ∈ universes πs → π ∈ πs
∈-universes π≢ (here eq)  = ⊥-elim (π≢ eq)
∈-universes _  (there m)  = m

------------------------------------------------------------------------
-- Slots determine what they are slots of
------------------------------------------------------------------------

private
  -- The slot of a point that is not nominal is one more than its position.
  at-inj : ∀ {x v y w} xs → (x ∷ v) ∈ xs → (y ∷ w) ∈ xs
         → findVarIdx (x ∷ v) xs ≡ findVarIdx (y ∷ w) xs → x ∷ v ≡ y ∷ w
  at-inj {x} {v} {y} {w} (z ∷ zs) p q e with (x ∷ v) ≟ᵖᵗ z | (y ∷ w) ≟ᵖᵗ z
  ... | yes v≡z | yes w≡z = trans v≡z (sym w≡z)
  at-inj (z ∷ zs) (here v≡z) q e | no v≢z | _ = ⊥-elim (v≢z v≡z)
  at-inj (z ∷ zs) p (here w≡z) e | _ | no w≢z = ⊥-elim (w≢z w≡z)
  at-inj (z ∷ zs) (there p) (there q) e | no _ | no _ =
    at-inj zs p q (cong suc (suc-injective (suc-injective e)))

slot-injective : ∀ {π π′ πs} → π ∈ universes πs → π′ ∈ universes πs
               → findVarIdx π πs ≡ findVarIdx π′ πs → π ≡ π′
slot-injective {[]}    {[]}    _ _ _  = refl
slot-injective {[]}    {_ ∷ _} _ _ ()
slot-injective {_ ∷ _} {[]}    _ _ ()
slot-injective {_ ∷ _} {_ ∷ _} {πs} p q e =
  at-inj πs (∈-universes (λ ()) p) (∈-universes (λ ()) q) e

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
                   (objects r c)))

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

    slot : Point → String × Axis → ℕ × ℕ
    slot v h = findVarIdx v vs , findHistIdx (proj₁ h) hs

    unreached : Point → List (String × Axis)
    unreached v = filterᵇ (λ h → not (reaches a v (proj₁ h))) hs

    to-T : ∀ {b} → b ≡ false → T (not b)
    to-T refl = tt

    from-T : ∀ {b} → T (not b) → b ≡ false
    from-T {false} _ = refl

  nominalCopies-complete
    : ∀ {v path ax} → v ∈ vs → (path , ax) ∈ hs → reaches a v path ≡ false
    → (findVarIdx v vs , findHistIdx path hs) ∈ nominalCopies a
  nominalCopies-complete {v} v∈ h∈ q =
    ∈-concatMap⁺ (λ v → map (slot v) (unreached v))
      (lose v∈ (∈-map⁺ (slot v) (∈-filter⁺ (λ h → T? (not (reaches a v (proj₁ h)))) h∈ (to-T q))))

  nominalCopies-sound
    : ∀ {x} → x ∈ nominalCopies a
    → Σ Point λ v → Σ (String × Axis) λ h →
        v ∈ vs × h ∈ hs × reaches a v (proj₁ h) ≡ false × x ≡ slot v h
  nominalCopies-sound m
    with find (∈-concatMap⁻ (λ v → map (slot v) (unreached v)) m)
  ... | v , v∈ , m′ with ∈-map⁻ (slot v) m′
  ... | h , h∈ , eq with ∈-filter⁻ (λ h → T? (not (reaches a v (proj₁ h)))) {xs = hs} h∈
  ... | h∈hs , t = v , h , v∈ , h∈hs , from-T t , eq

  private
    unselected : List Point
    unselected = filterᵇ (λ v → not (selects v a)) vs

  cutCopies-complete
    : ∀ {v} → v ∈ vs → selects v a ≡ false → findVarIdx v vs ∈ cutCopies a
  cutCopies-complete v∈ q =
    ∈-map⁺ (λ v → findVarIdx v vs)
      (∈-filter⁺ (λ v → T? (not (selects v a))) v∈ (to-T q))

  cutCopies-sound
    : ∀ {x} → x ∈ cutCopies a
    → Σ Point λ v → v ∈ vs × selects v a ≡ false × x ≡ findVarIdx v vs
  cutCopies-sound m with ∈-map⁻ (λ v → findVarIdx v vs) m
  ... | v , v∈ , eq with ∈-filter⁻ (λ v → T? (not (selects v a))) {xs = vs} v∈
  ... | v∈vs , t = v , v∈vs , from-T t , eq

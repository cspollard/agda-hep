{-# OPTIONS --without-K --safe #-}

-- Soundness of `HEP.DSL.Dependence`.
--
-- The general statements are about any `ValueAlg`: a fold that learns about an
-- event only from the values of the expressions. A variation reaches the result
-- of such a fold only through the expressions that depend on it. The evaluator
-- (histograms) and the cutflow are shown to be folds of this kind.
module HEP.Semantics.Dependence where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; not; if_then_else_; T)
open import Data.List.Base using (List; []; _∷_; _++_; map; filterᵇ; foldr)
open import Data.List.Properties using (map-++; filter-++; map-∘; map-cong)
open import Data.Maybe.Base using (just; nothing)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _*_; _≤ᵇ_)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
open import Data.Sum.Base as Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary.Decidable.Core using (T?; does)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Algebra using (foldAnalysis; ValueAlg; reading)
open import HEP.DSL.Show using (showExpr)
open import HEP.DSL.Dependence
open import HEP.DSL.Variations using (Universe)
open import HEP.Backend.Eval
open import HEP.Backend.Cutflow
open import HEP.Semantics using (⟦_⟧)
open import HEP.Core.Algebra using (cata-cong)

private
  variable
    Γ : Schema
    τ : BTy
    S : Set

  if-cong : ∀ {A : Set} {b b′ : Bool} {x x′ y y′ : A}
          → b ≡ b′ → x ≡ x′ → y ≡ y′
          → (if b then x else y) ≡ (if b′ then x′ else y′)
  if-cong refl refl refl = refl

  cong₃ : ∀ {A B C D : Set} (f : A → B → C → D) {a a′ b b′ c c′}
        → a ≡ a′ → b ≡ b′ → c ≡ c′ → f a b c ≡ f a′ b′ c′
  cong₃ f refl refl refl = refl

  ∨-false : ∀ x {y} → x ∨ y ≡ false → x ≡ false
  ∨-false false _ = refl

  ∨-falseʳ : ∀ x {y} → x ∨ y ≡ false → y ≡ false
  ∨-falseʳ false p = p

------------------------------------------------------------------------
-- Expressions
------------------------------------------------------------------------

evalExpr-unused : ∀ v (r : Row Γ) (e : Expr Γ τ) → uses v e ≡ false
                → evalExpr (just v) r e ≡ evalExpr nothing r e
evalExprs-unused : ∀ {fs} v (r : Row Γ) (es : Exprs Γ fs) → usesAll v es ≡ false
                 → evalExprs (just v) r es ≡ evalExprs nothing r es
private
  both : ∀ {σ₁ σ₂} {C : Set} (f : ⟦ σ₁ ⟧ᵀ → ⟦ σ₂ ⟧ᵀ → C)
           v (r : Row Γ) (a : Expr Γ σ₁) (b : Expr Γ σ₂)
       → uses v a ∨ uses v b ≡ false
       → f (evalExpr (just v) r a) (evalExpr (just v) r b)
         ≡ f (evalExpr nothing r a) (evalExpr nothing r b)
  both f v r a b p =
    cong₂ f (evalExpr-unused v r a (∨-false (uses v a) p))
            (evalExpr-unused v r b (∨-falseʳ (uses v a) p))

evalExpr-unused v r (col _)     _ = refl
evalExpr-unused v r (fold c items start step result) p =
  trans (evalExpr-unused v _ result (∨-falseʳ (usesAll v step) rest₂))
        (cong (λ s → evalExpr nothing (asRow s) result)
              (cata-cong (evalExprs-unused v [] start (∨-false (usesAll v start) rest₁))
                         (λ s o → trans
                            (cong (λ i → evalExprs (just v) (stepRow s i) step)
                                  (evalExprs-unused v (innerRow o r) items
                                     (∨-false (usesAll v items) p)))
                            (evalExprs-unused v
                               (stepRow s (evalExprs nothing (innerRow o r) items)) step
                               (∨-false (usesAll v step) rest₂)))
                         (lookupRow r c)))
  where
    rest₁ : usesAll v start ∨ usesAll v step ∨ uses v result ≡ false
    rest₁ = ∨-falseʳ (usesAll v items) p
    rest₂ : usesAll v step ∨ uses v result ≡ false
    rest₂ = ∨-falseʳ (usesAll v start) rest₁
evalExpr-unused v r (lit _)     _ = refl
evalExpr-unused v r (litB _)    _ = refl
evalExpr-unused v r (add a b)   p = both _+_ v r a b p
evalExpr-unused v r (mul a b)   p = both _*_ v r a b p
evalExpr-unused v r (ge a b)    p = both (λ x y → y ≤ᵇ x) v r a b p
evalExpr-unused v r (eqN a b)   p = both (λ x y → does (x ℚP.≟ y)) v r a b p
evalExpr-unused v r (andB a b)  p = both _∧_ v r a b p
evalExpr-unused v r (orB a b)   p = both _∨_ v r a b p
evalExpr-unused v r (notB a)    p = cong not (evalExpr-unused v r a p)
evalExpr-unused v r (ite c t f) p =
  if-cong (evalExpr-unused v r c (∨-false (uses v c) p))
          (evalExpr-unused v r t (∨-false (uses v t) (∨-falseʳ (uses v c) p)))
          (evalExpr-unused v r f (∨-falseʳ (uses v t) (∨-falseʳ (uses v c) p)))
evalExpr-unused v r (varied u a b) p
  rewrite ∨-false (active (just v) u) p =
  evalExpr-unused v r a (∨-falseʳ (active (just v) u) p)

evalExprs-unused v r done         _ = refl
evalExprs-unused v r (n ≔ e ⨾ es) p =
  cong₂ _∷_ (evalExpr-unused v r e (∨-false (uses v e) p))
            (evalExprs-unused v r es (∨-falseʳ (uses v e) p))

------------------------------------------------------------------------
-- Any well-behaved fold
------------------------------------------------------------------------

-- Fold `a` over one row under one variation.
run : ValueAlg Γ S → Universe → Row Γ → Analysis Γ → S
run φ u r = foldAnalysis (reading φ (evalExpr u r))

-- A fold that does not look at the values of observables, e.g. a cutflow.
Blind : ValueAlg Γ S → Set
Blind φ = ∀ n x e q q′ → ValueAlg.vHist1D φ n x e q ≡ ValueAlg.vHist1D φ n x e q′

-- The general statement: if no cut or scale factor depends on `v`, and either
-- no observable does or the fold does not look at observables, then folding
-- under `v` gives the nominal result.
run-nominal
  : ∀ (φ : ValueAlg Γ S) v (r : Row Γ) (a : Analysis Γ)
  → selects v a ≡ false → Blind φ ⊎ observes v a ≡ false
  → run φ (just v) r a ≡ run φ nothing r a
run-nominal φ v r empty          _ _ = refl
run-nominal φ v r (a ∥ b)        p o =
  cong₂ (ValueAlg.vPar φ)
    (run-nominal φ v r a (∨-false (selects v a) p)
                         (Sum.map₂ (∨-false (observes v a)) o))
    (run-nominal φ v r b (∨-falseʳ (selects v a) p)
                         (Sum.map₂ (∨-falseʳ (observes v a)) o))
run-nominal φ v r (channel s a)  p o =
  cong (ValueAlg.vChan φ s) (run-nominal φ v r a p o)
run-nominal φ v r (when c a)     p o =
  cong₂ (ValueAlg.vWhen φ c)
    (evalExpr-unused v r c (∨-false (uses v c) p))
    (run-nominal φ v r a (∨-falseʳ (uses v c) p) o)
run-nominal φ v r (branch c t f) p o =
  cong₃ (ValueAlg.vBranch φ c)
    (evalExpr-unused v r c (∨-false (uses v c) p))
    (run-nominal φ v r t (∨-false (selects v t) (∨-falseʳ (uses v c) p))
                         (Sum.map₂ (∨-false (observes v t)) o))
    (run-nominal φ v r f (∨-falseʳ (selects v t) (∨-falseʳ (uses v c) p))
                         (Sum.map₂ (∨-falseʳ (observes v t)) o))
run-nominal φ v r (withSF k w a) p o =
  cong₂ (ValueAlg.vSF φ k w)
    (evalExpr-unused v r w (∨-false (uses v w) p))
    (run-nominal φ v r a (∨-falseʳ (uses v w) p) o)
run-nominal φ v r (hist1D n x e) _ (inj₁ blind) = blind n x e _ _
run-nominal φ v r (hist1D n x e) _ (inj₂ q) =
  cong (ValueAlg.vHist1D φ n x e) (evalExpr-unused v r e q)

run-unmentioned
  : ∀ (φ : ValueAlg Γ S) v (r : Row Γ) a → mentions v a ≡ false
  → run φ (just v) r a ≡ run φ nothing r a
run-unmentioned φ v r a p =
  run-nominal φ v r a (∨-false (selects v a) p) (inj₂ (∨-falseʳ (selects v a) p))

run-unselected
  : ∀ (φ : ValueAlg Γ S) → Blind φ → ∀ v (r : Row Γ) a → selects v a ≡ false
  → run φ (just v) r a ≡ run φ nothing r a
run-unselected φ blind v r a p = run-nominal φ v r a p (inj₁ blind)

------------------------------------------------------------------------
-- Histograms: the evaluator is such a fold
------------------------------------------------------------------------

retag : Universe → FillRecord → FillRecord
retag u f = record f { varId = u }

private
  retag-retag : ∀ u u′ (fs : List FillRecord)
              → map (retag u) (map (retag u′) fs) ≡ map (retag u) fs
  retag-retag u u′ fs = sym (map-∘ fs)

-- The evaluator without the variation tag, which is added afterwards.
fillValue : ValueAlg Γ (String → ℚ → List FillRecord)
fillValue = record
  { vEmpty  = λ _ _ → []
  ; vPar    = λ a b p w → a p w ++ b p w
  ; vChan   = λ s a p w → a (joinPath p s) w
  ; vWhen   = λ _ q a p w → if q then a p w else []
  ; vBranch = λ _ q t f p w → if q then t p w else f p w
  ; vSF     = λ _ _ x a p w → a p (w * x)
  ; vHist1D = λ n x _ q p w → mkFill (joinPath p n) nothing x q w ∷ []
  }

eval-is-fold
  : ∀ (a : Analysis Γ) r p w u
  → ⟦ a ⟧ (mkCtx r p w u) ≡ map (retag u) (run fillValue u r a p w)
eval-is-fold empty r p w u = refl
eval-is-fold (a ∥ b) r p w u =
  trans (cong₂ _++_ (eval-is-fold a r p w u) (eval-is-fold b r p w u))
        (sym (map-++ (retag u) (run fillValue u r a p w) _))
eval-is-fold (channel s a) r p w u = eval-is-fold a r (joinPath p s) w u
eval-is-fold (when c a) r p w u with evalExpr u r c
... | true  = eval-is-fold a r p w u
... | false = refl
eval-is-fold (branch c t f) r p w u with evalExpr u r c
... | true  = eval-is-fold t r p w u
... | false = eval-is-fold f r p w u
eval-is-fold (withSF k x a) r p w u = eval-is-fold a r p (w * evalExpr u r x) u
eval-is-fold (hist1D n x e) r p w u = refl

eval-unmentioned
  : ∀ (a : Analysis Γ) v r p w → mentions v a ≡ false
  → ⟦ a ⟧ (mkCtx r p w (just v))
    ≡ map (retag (just v)) (⟦ a ⟧ (mkCtx r p w nothing))
eval-unmentioned a v r p w q =
  trans (eval-is-fold a r p w (just v))
    (trans (cong (λ s → map (retag (just v)) (s p w))
                 (run-unmentioned fillValue v r a q))
      (trans (sym (retag-retag (just v) nothing (run fillValue nothing r a p w)))
             (cong (map (retag (just v))) (sym (eval-is-fold a r p w nothing)))))

-- The fills of one histogram.
fillsAt : String → List FillRecord → List FillRecord
fillsAt h = filterᵇ (λ f → sameHist (histPath f) h)

private
  split : ∀ h xs ys → fillsAt h (xs ++ ys) ≡ fillsAt h xs ++ fillsAt h ys
  split h = filter-++ (λ f → T? (sameHist (histPath f) h))

  -- Something that does not fill `h` produces no fills of `h`, anywhere.
  none : ∀ h (a : Analysis Γ) ctx → fills h (ctxPath ctx) a ≡ false
       → fillsAt h (⟦ a ⟧ ctx) ≡ []
  none h empty ctx _ = refl
  none h (a ∥ b) ctx p =
    trans (split h (⟦ a ⟧ ctx) (⟦ b ⟧ ctx))
      (cong₂ _++_ (none h a ctx (∨-false (fills h (ctxPath ctx) a) p))
                  (none h b ctx (∨-falseʳ (fills h (ctxPath ctx) a) p)))
  none h (channel s a) ctx p = none h a _ p
  none h (when c a) ctx p with evalIn ctx c
  ... | true  = none h a ctx p
  ... | false = refl
  none h (branch c t f) ctx p with evalIn ctx c
  ... | true  = none h t ctx (∨-false (fills h (ctxPath ctx) t) p)
  ... | false = none h f ctx (∨-falseʳ (fills h (ctxPath ctx) t) p)
  none h (withSF k w a) ctx p = none h a _ p
  none h (hist1D n x e) ctx p rewrite p = refl

-- A histogram is filled by its slice alone, in every universe.
fills-slice : ∀ h (a : Analysis Γ) ctx
            → fillsAt h (⟦ a ⟧ ctx) ≡ ⟦ slice h (ctxPath ctx) a ⟧ ctx
fills-slice h empty ctx = refl
fills-slice h (a ∥ b) ctx =
  trans (split h (⟦ a ⟧ ctx) (⟦ b ⟧ ctx))
        (cong₂ _++_ (fills-slice h a ctx) (fills-slice h b ctx))
fills-slice h (channel s a) ctx = fills-slice h a _
fills-slice h (when c a) ctx with fills h (ctxPath ctx) a in eq
... | false = none h (when c a) ctx eq
... | true with evalIn ctx c
...   | true  = fills-slice h a ctx
...   | false = refl
fills-slice h (branch c t f) ctx
  with fills h (ctxPath ctx) t ∨ fills h (ctxPath ctx) f in eq
... | false = none h (branch c t f) ctx eq
... | true with evalIn ctx c
...   | true  = fills-slice h t ctx
...   | false = fills-slice h f ctx
fills-slice h (withSF k w a) ctx with fills h (ctxPath ctx) a in eq
... | false = none h (withSF k w a) ctx eq
... | true  = fills-slice h a _
fills-slice h (hist1D n x e) ctx with sameHist (joinPath (ctxPath ctx) n) h
... | true  = refl
... | false = refl

-- The statement histogram backends rely on: a variation that does not reach a
-- histogram leaves its fills exactly as they are nominally (same order, values
-- and weights; only the tag differs).
unreached-is-nominal
  : ∀ (a : Analysis Γ) v h → reaches a v h ≡ false → ∀ (e : Event Γ) →
    fillsAt h (⟦ a ⟧ (mkCtx (row e) "" (weight e) (just v)))
    ≡ map (retag (just v)) (fillsAt h (⟦ a ⟧ (mkCtx (row e) "" (weight e) nothing)))
unreached-is-nominal a v h p e =
  trans (fills-slice h a _)
    (trans (eval-unmentioned (slice h "" a) v (row e) "" (weight e) p)
           (cong (map (retag (just v))) (sym (fills-slice h a _))))

------------------------------------------------------------------------
-- Cutflows: another such fold, and one that ignores observables
------------------------------------------------------------------------

retagCut : Universe → CutEntry → CutEntry
retagCut u c = record c { cutVar = u }

private
  retag-entry : ∀ u path name w m q
              → cutEntry u path name w m q
                ≡ retagCut u (cutEntry nothing path name w m q)
  retag-entry _ _ _ _ false _     = refl
  retag-entry _ _ _ _ true  true  = refl
  retag-entry _ _ _ _ true  false = refl

cutValue : ValueAlg Γ (String → ℚ → Bool → List CutEntry)
cutValue = record
  { vEmpty  = λ _ _ _ → []
  ; vPar    = λ a b p w m → a p w m ++ b p w m
  ; vChan   = λ s a p w m → a (joinPath p s) w m
  ; vWhen   = λ c q a p w m → cutEntry nothing p (showExpr c) w m q ∷ a p w (m ∧ q)
  ; vBranch = λ c q t f p w m →
                cutEntry nothing p (showExpr c) w m q ∷ (t p w (m ∧ q) ++ f p w (m ∧ not q))
  ; vSF     = λ _ _ x a p w m → a p (w * x) m
  ; vHist1D = λ _ _ _ _ _ _ _ → []
  }

cutValue-blind : Blind (cutValue {Γ})
cutValue-blind n x e q q′ = refl

private
  cutflow : Analysis Γ → CutCtx Γ → List CutEntry
  cutflow = foldAnalysis cutflowAlg

cutflow-is-fold
  : ∀ (a : Analysis Γ) r p w u m
  → cutflow a (mkCutCtx r p w u m) ≡ map (retagCut u) (run cutValue u r a p w m)
cutflow-is-fold empty r p w u m = refl
cutflow-is-fold (a ∥ b) r p w u m =
  trans (cong₂ _++_ (cutflow-is-fold a r p w u m) (cutflow-is-fold b r p w u m))
        (sym (map-++ (retagCut u) (run cutValue u r a p w m) _))
cutflow-is-fold (channel s a) r p w u m = cutflow-is-fold a r (joinPath p s) w u m
cutflow-is-fold (when c a) r p w u m =
  cong₂ _∷_ (retag-entry u p (showExpr c) w m (evalExpr u r c))
            (cutflow-is-fold a r p w u (m ∧ evalExpr u r c))
cutflow-is-fold (branch c t f) r p w u m =
  cong₂ _∷_ (retag-entry u p (showExpr c) w m (evalExpr u r c))
    (trans (cong₂ _++_ (cutflow-is-fold t r p w u (m ∧ evalExpr u r c))
                       (cutflow-is-fold f r p w u (m ∧ not (evalExpr u r c))))
           (sym (map-++ (retagCut u)
                        (run cutValue u r t p w (m ∧ evalExpr u r c)) _)))
cutflow-is-fold (withSF k x a) r p w u m =
  cutflow-is-fold a r p (w * evalExpr u r x) u m
cutflow-is-fold (hist1D n x e) r p w u m = refl

-- A variation that no cut or scale factor depends on leaves the cutflow as it
-- is nominally, whatever it does to observables.
cutflow-unselected
  : ∀ (a : Analysis Γ) v r p w m → selects v a ≡ false
  → cutflow a (mkCutCtx r p w (just v) m)
    ≡ map (retagCut (just v)) (cutflow a (mkCutCtx r p w nothing m))
cutflow-unselected a v r p w m q =
  trans (cutflow-is-fold a r p w (just v) m)
    (trans (cong (λ s → map (retagCut (just v)) (s p w m))
                 (run-unselected cutValue cutValue-blind v r a q))
      (trans (map-∘ (run cutValue nothing r a p w m))
             (cong (map (retagCut (just v)))
                   (sym (cutflow-is-fold a r p w nothing m)))))

-- Which cut a line of a cutflow is about.
cutKey : CutEntry → String × String
cutKey c = cutPath c , cutName c

-- The cuts a cutflow lists, and their order, are read off the syntax: they do
-- not depend on the event, the weight or the variation.
cutflow-sites
  : ∀ (a : Analysis Γ) r p w u m
  → map cutKey (cutflow a (mkCutCtx r p w u m)) ≡ cutSites p a
cutflow-sites a r p w u m =
  trans (cong (map cutKey) (cutflow-is-fold a r p w u m))
    (trans (sym (map-∘ (run cutValue u r a p w m))) (keys a p w m))
  where
    key : ∀ path name w m q
        → cutKey (cutEntry nothing path name w m q) ≡ (path , name)
    key _ _ _ false _     = refl
    key _ _ _ true  true  = refl
    key _ _ _ true  false = refl

    keys : ∀ (a : Analysis _) p w m
         → map cutKey (run cutValue u r a p w m) ≡ cutSites p a
    keys empty p w m = refl
    keys (a ∥ b) p w m =
      trans (map-++ cutKey (run cutValue u r a p w m) _)
            (cong₂ _++_ (keys a p w m) (keys b p w m))
    keys (channel s a) p w m = keys a (joinPath p s) w m
    keys (when c a) p w m = cong₂ _∷_ (key p _ w m _) (keys a p w _)
    keys (branch c t f) p w m =
      cong₂ _∷_ (key p _ w m _)
        (trans (map-++ cutKey (run cutValue u r t p w (m ∧ evalExpr u r c)) _)
               (cong₂ _++_ (keys t p w _) (keys f p w _)))
    keys (withSF k x a) p w m = keys a p _ m
    keys (hist1D n x e) p w m = refl

-- So cutflows line up, and merging entry by entry (`cutflowStream`, or adding
-- the arrays a kernel fills) is sound.
cutflow-aligned
  : ∀ (a : Analysis Γ) r r′ p w w′ u u′ m m′
  → map cutKey (cutflow a (mkCutCtx r p w u m))
    ≡ map cutKey (cutflow a (mkCutCtx r′ p w′ u′ m′))
cutflow-aligned a r r′ p w w′ u u′ m m′ =
  trans (cutflow-sites a r p w u m) (sym (cutflow-sites a r′ p w′ u′ m′))

{-# OPTIONS --without-K --safe #-}

-- Proof-backed unit tests for `agda-hep`.
module Tests where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; _+_; _*_)
open import Data.Product using (_×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import HEP

------------------------------------------------------------------------
-- 1. Variation tests (pointed finite family + systematic sharing)
------------------------------------------------------------------------

el : Variation 2 ℕ
el = pure 1

mu : Variation 2 ℕ
mu = variation 2 (3 ∷ 4 ∷ [])

el+mu : Variation 2 ℕ
el+mu = zipWith _+_ el mu

_ : nominal el+mu ≡ 3
_ = refl

_ : shifted el+mu zero ≡ 4
_ = refl

_ : shifted el+mu (suc zero) ≡ 5
_ = refl

-- Transpose commutes Variation and Vec with zero Align/These overhead!
vVec : Variation 1 (Vec ℕ 2)
vVec = variation (10 ∷ 20 ∷ []) ((11 ∷ 22 ∷ []) ∷ [])

_ : nominal (lookup (transposeVec vVec) (suc zero)) ≡ 20
_ = refl

_ : shifted (lookup (transposeVec vVec) (suc zero)) zero ≡ 22
_ = refl

------------------------------------------------------------------------
-- 2. ScaleFactor tests (compile-time disjointness!)
------------------------------------------------------------------------

sf0 : SF (singleSlot {2} zero) ℕ
sf0 = singleSF 1 zero 3

sf1 : SF (singleSlot {2} (suc zero)) ℕ
sf1 = singleSF 1 (suc zero) 5

disj-0-1 : Disjoint (singleSlot {2} zero) (singleSlot {2} (suc zero))
disj-0-1 zero       _ ()
disj-0-1 (suc zero) () _

sfCombined : SF (singleSlot {2} zero ∪ₛ singleSlot {2} (suc zero)) ℕ
sfCombined = combineSF _*_ disj-0-1 sf0 sf1

_ : runSF _*_ 1 sfCombined ≡ 15
_ = refl

------------------------------------------------------------------------
-- 3. Dense Histogram & hadd tests
------------------------------------------------------------------------

natOps : NumOps ℕ
natOps = record
  { zero# = 0
  ; one#  = 1
  ; _+W_  = _+_
  ; _*W_  = _*_
  }

h1 : Hist 2 ℕ
h1 = fillBin natOps (emptyHist natOps) (zero , 10 , 2)

h2 : Hist 2 ℕ
h2 = fillBin natOps (emptyHist natOps) (zero , 20 , 3)

hMerged : Hist 2 ℕ
hMerged = mergeHist natOps h1 h2

_ : sumw (lookup hMerged zero) ≡ 5
_ = refl

_ : sumw2 (lookup hMerged zero) ≡ 13
_ = refl

_ : sumwx (lookup hMerged zero) ≡ 80
_ = refl

hScaled : Hist 2 ℕ
hScaled = scaleHist natOps 2 hMerged

_ : sumw (lookup hScaled zero) ≡ 10
_ = refl

_ : sumw2 (lookup hScaled zero) ≡ 52
_ = refl

------------------------------------------------------------------------
-- 4. Example Analysis DSL program
------------------------------------------------------------------------

exampleAnalysis : Analysis
exampleAnalysis =
  channelWithCut "signal" (andB varTrig (ge varPt (litN 25)))
    (condSF varBarrel 0 (litN 2) (litN 3)
      ( hist1D "pt" 30 varPt
      ∥ withVar 1 (hist1D "njets" 10 varNJets)
      ))

-- Static analysis checks:
_ : hasDuplicateSF (analyze exampleAnalysis) ≡ false
_ = refl

_ : sfSlots (analyze exampleAnalysis) ≡ 0 ∷ []
_ = refl

_ : varIds (analyze exampleAnalysis) ≡ 1 ∷ []
_ = refl

-- Two distinct histograms (`signal/pt`, `signal/njets`), deduplicated across both branches of `condSF`.
_ : length (hists (analyze exampleAnalysis)) ≡ 2
_ = refl

-- Fan-out with the same SF slot in sibling analyses is fine: each histogram
-- sees the SF once.
fanOutSF : Analysis
fanOutSF =
  withSF 0 (litN 2) (hist1D "a" 10 varPt)
  ∥ withSF 0 (litN 3) (hist1D "b" 10 varPt)

_ : hasDuplicateSF (analyze fanOutSF) ≡ false
_ = refl

-- Nesting the same slot IS a double count and is caught statically.
badAnalysis : Analysis
badAnalysis =
  withSF 0 (litN 2) (withSF 0 (litN 3) (hist1D "a" 10 varPt))

_ : hasDuplicateSF (analyze badAnalysis) ≡ true
_ = refl

-- A channel body containing an SF, duplicated into channels, is not flagged.
chanSF : Analysis
chanSF = channel "a" (withSF 0 (litN 2) (hist1D "h" 10 varPt))
       ∥ channel "b" (withSF 0 (litN 2) (hist1D "h" 10 varPt))

_ : hasDuplicateSF (analyze chanSF) ≡ false
_ = refl

-- Same histogram path with different bin counts is reported.
clashAnalysis : Analysis
clashAnalysis = hist1D "pt" 10 varPt ∥ hist1D "pt" 20 varPt

_ : hasHistConflict (analyze clashAnalysis) ≡ true
_ = refl

_ : hasHistConflict (analyze exampleAnalysis) ≡ false
_ = refl

-- Nested variation scopes are reported.
nestedVar : Analysis
nestedVar = withVar 1 (withVar 2 (hist1D "pt" 10 varPt))

_ : hasNestedVar (analyze nestedVar) ≡ true
_ = refl

_ : hasNestedVar (analyze exampleAnalysis) ≡ false
_ = refl

------------------------------------------------------------------------
-- 5. Reference evaluation oracle tests
------------------------------------------------------------------------

evtBarrel : Event ℕ
evtBarrel = mkEvent 1 40 0 3 true true

evtEndcap : Event ℕ
evtEndcap = mkEvent 2 50 1 2 true false

evtFailTrig : Event ℕ
evtFailTrig = mkEvent 1 60 0 4 false true

-- Trigger fail → short-circuited, 0 fills.
_ : evalEvent exampleAnalysis evtFailTrig ≡ []
_ = refl

-- Barrel event: weight 1 * SF 2 = 2.
_ : evalEvent exampleAnalysis evtBarrel
  ≡ mkFill "signal/pt" nothing 30 40 2
  ∷ mkFill "signal/njets" (just 1) 10 3 2
  ∷ []
_ = refl

-- Endcap event: weight 2 * SF 3 = 6.
_ : evalEvent exampleAnalysis evtEndcap
  ≡ mkFill "signal/pt" nothing 30 50 6
  ∷ mkFill "signal/njets" (just 1) 10 2 6
  ∷ []
_ = refl

------------------------------------------------------------------------
-- 6. Phase 1 tests: decidable SF disjointness, TypedExpr, Surface DSL,
--    and MLIRBridge tensor plan
------------------------------------------------------------------------

-- Ergonomic auto-checked SF combination (no manual proof needed!):
sfAuto : SF (singleSlot {2} zero ∪ₛ singleSlot {2} (suc zero)) ℕ
sfAuto = combineSF! _*_ {refl} sf0 sf1

_ : runSF _*_ 1 sfAuto ≡ 15
_ = refl

-- TypedExpr with local `letIn` value-passing and `ite` (`arith.select`):
letExpr : TExpr (scalar ∷ index ∷ []) scalar
letExpr =
  letIn (var here)
    (ite (geI (var (there (there here))) (litI 2))
         (addS (var here) (litS 10))
         (var here))

_ : evalTExpr natOps (λ n → n) (25 ∷ 3 ∷ []) letExpr ≡ 35
_ = refl

_ : evalTExpr natOps (λ n → n) (25 ∷ 1 ∷ []) letExpr ≡ 25
_ = refl

-- Ergonomic `do`-notation pipeline using `GStep`:
doPipeline : Analysis
doPipeline = runPipeline
  (do
    inChannel "sr"
    require (trigAndPt 25)
    applySFStep 0 (litN 2)
    returnG tt)
  basicKinH

_ : hasDuplicateSF (analyze doPipeline) ≡ false
_ = refl

_ : evalEvent doPipeline evtBarrel
  ≡ mkFill "sr/pt" nothing 30 40 2
  ∷ mkFill "sr/njets" nothing 10 3 2
  ∷ []
_ = refl

-- MLIRBridge tensor plan derived from StaticReport:
_ : nVariations (tensorPlan (compileToBundle exampleAnalysis)) ≡ 2
_ = refl

_ : nHists (tensorPlan (compileToBundle exampleAnalysis)) ≡ 2
_ = refl

_ : momentsPerBin (tensorPlan (compileToBundle exampleAnalysis)) ≡ 3
_ = refl

------------------------------------------------------------------------
-- 7. Phase 2 tests: Cutflow (inefficiency SFs) & verified Optimize
------------------------------------------------------------------------

-- When trigger fails, the cutflow STILL preserves the SF weight!
sfThenCut : Analysis
sfThenCut = withSF 0 (litN 3) (channelWithCut "sr" varTrig ptH)

_ : evalCutflow sfThenCut evtFailTrig
  ≡ mkCutEntry "sr" 0 1 0 3 ∷ []
_ = refl

_ : evalCutflow sfThenCut evtBarrel
  ≡ mkCutEntry "sr" 1 0 3 0 ∷ []
_ = refl

-- `branch` records its condition too, so the failing arm's weight is kept.
branchCut : Analysis
branchCut = withSF 0 (litN 3) (channel "b" (branch varBarrel ptH ptH))

_ : evalCutflow branchCut evtBarrel ≡ mkCutEntry "b" 1 0 3 0 ∷ []
_ = refl

-- Dead-branch elimination simplifies `when (litB false)` to `empty`
-- and `when (andB (litB true) varTrig)` to `when varTrig`.
messyAnalysis : Analysis
messyAnalysis =
  (when (litB false) ptH)
  ∥ (when (andB (litB true) varTrig) (hist1D "pt" 30 (add (litN 0) varPt)))

_ : deadBranchElim messyAnalysis ≡ when varTrig (hist1D "pt" 30 varPt)
_ = refl

-- Verified soundness holds for every event:
_ : evalEvent (deadBranchElim messyAnalysis) evtBarrel
  ≡ evalEvent messyAnalysis evtBarrel
_ = deadBranchElim-sound messyAnalysis evtBarrel

------------------------------------------------------------------------
-- 8. Phase 3 tests: Lorentz 4-vector kinematics & IRC-safety composition
------------------------------------------------------------------------

open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])

-- Back-to-back massless pair along x-axis with E = 50 GeV:
--   p₁ = (50, +50, 0, 0),  p₂ = (50, -50, 0, 0)
--   m₁² = 0,  m₂² = 0,  m₁₂² = 100² = 10000.
p1 : LVec ℤ
p1 = mkLVec (+ 50) (+ 50) (+ 0) (+ 0)

p2 : LVec ℤ
p2 = mkLVec (+ 50) (-[1+ 49 ]) (+ 0) (+ 0)

_ : mass2 intRing p1 ≡ + 0
_ = refl

_ : mass2 intRing p2 ≡ + 0
_ = refl

_ : pt2 intRing p1 ≡ + 2500
_ = refl

_ : invMass2 intRing p1 p2 ≡ + 10000
_ = refl

-- Trivial discrete IRCRel sanity test demonstrating `composeIRC`:
exactIRC : IRCRel ℤ
exactIRC = record
  { SoftEmit       = _≡_
  ; CollinearSplit = _≡_
  ; _≈jets_        = _≡_
  }

idJetAlg : IRCSafeAlg exactIRC
idJetAlg = record
  { cluster = λ xs → xs
  ; ir-safe = λ p → p
  ; c-safe  = λ p → p
  }

nJetsObs : IRCSafeObs exactIRC _≡_
nJetsObs = record
  { obs    = length
  ; obs-ir = λ { refl → refl }
  }

endToEndNJets : EndToEndIRC exactIRC _≡_
endToEndNJets = composeIRC idJetAlg nJetsObs

_ : EndToEndIRC.evalObs endToEndNJets (p1 ∷ p2 ∷ []) ≡ 2
_ = refl

------------------------------------------------------------------------
-- 9. Phase 4 tests: linear template morphing & profile NLL (`qbs` / AD seam)
------------------------------------------------------------------------

-- 1 systematic variation, 2 bins:
--   nominal = [10, 20],  var0 = [12, 18]
sigTmpl : StatTemplate 1 2 ℤ
sigTmpl = variation ((+ 10) ∷ (+ 20) ∷ []) (((+ 12) ∷ (+ 18) ∷ []) ∷ [])

bkgTmpl : StatTemplate 1 2 ℤ
bkgTmpl = variation ((+ 5) ∷ (+ 5) ∷ []) (((+ 5) ∷ (+ 5) ∷ []) ∷ [])

-- At θ = 0, linearTemplate recovers nominal exactly:
_ : linearTemplate intRing sigTmpl ((+ 0) ∷ []) ≡ (+ 10) ∷ (+ 20) ∷ []
_ = refl

-- At θ = 1, linearTemplate recovers the varied template exactly:
_ : linearTemplate intRing sigTmpl ((+ 1) ∷ []) ≡ (+ 12) ∷ (+ 18) ∷ []
_ = refl

-- Toy integer LikelihoodOps (squared residual + θ²) to check `profileNLL`:
toyLhood : LikelihoodOps ℤ
toyLhood = record
  { ring        = intRing
  ; negLogPois  = λ obs exp → let d = obs ℤ.- exp in d ℤ.* d
  ; negLogGauss = λ θ → θ ℤ.* θ
  }

-- Perfect fit at μ = 1, θ = 0 with data = sig_nom + bkg_nom = [15, 25]:
_ : profileNLL toyLhood ((+ 15) ∷ (+ 25) ∷ []) (+ 1) sigTmpl bkgTmpl ((+ 0) ∷ []) ≡ + 0
_ = refl

-- With θ = 1, sig becomes [12, 18], exp = [17, 23]:
--   (15-17)² + (25-23)² + 1² = 4 + 4 + 1 = 9.
_ : profileNLL toyLhood ((+ 15) ∷ (+ 25) ∷ []) (+ 1) sigTmpl bkgTmpl ((+ 1) ∷ []) ≡ + 9
_ = refl

{-# OPTIONS --without-K --safe #-}

-- Proof-backed unit tests for `agda-hep`.
module Tests where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Maybe.Base using (Maybe)
open import Data.Nat.Base using (ℕ; _+_; _*_)
open import Data.Product using (_×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Data.Rational.Base using (ℚ)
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

_ : nominalᵛ el+mu ≡ 3
_ = refl

_ : shifted el+mu zero ≡ 4
_ = refl

_ : shifted el+mu (suc zero) ≡ 5
_ = refl

-- Transpose commutes Variation and Vec with zero Align/These overhead!
vVec : Variation 1 (Vec ℕ 2)
vVec = variation (10 ∷ 20 ∷ []) ((11 ∷ 22 ∷ []) ∷ [])

_ : nominalᵛ (lookup (transposeVec vVec) (suc zero)) ≡ 20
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
-- 4. Static analysis of the example program (`HEP.Examples.Toy`)
------------------------------------------------------------------------

q : ℕ → ℚ
q = fromℕℚ

_ : hasDuplicateSF (analyze demoAnalysis) ≡ false
_ = refl

_ : sfSlots (analyze demoAnalysis) ≡ "id" ∷ []
_ = refl

_ : varIds (analyze demoAnalysis) ≡ (jes , up) ∷ []
_ = refl

-- Two distinct histograms (`signal/pt`, `signal/njets`), deduplicated across both branches of `condSF`.
_ : length (hists (analyze demoAnalysis)) ≡ 2
_ = refl

-- Fan-out with the same SF slot in sibling analyses is fine: each histogram
-- sees the SF once.
fanOutSF : Analysis Toy
fanOutSF =
  withSF "id" (litN 2) (hist1D "a" ptAxis (# "pt"))
  ∥ withSF "id" (litN 3) (hist1D "b" ptAxis (# "pt"))

_ : hasDuplicateSF (analyze fanOutSF) ≡ false
_ = refl

-- Nesting the same slot IS a double count and is caught statically.
badAnalysis : Analysis Toy
badAnalysis = withSF "id" (litN 2) (withSF "id" (litN 3) ptH)

_ : hasDuplicateSF (analyze badAnalysis) ≡ true
_ = refl

-- A channel body containing an SF, duplicated into channels, is not flagged.
chanSF : Analysis Toy
chanSF = channel "a" (withSF "id" (litN 2) ptH)
       ∥ channel "b" (withSF "id" (litN 2) ptH)

_ : hasDuplicateSF (analyze chanSF) ≡ false
_ = refl

-- Same histogram path with a different bin count or range is reported.
clashAnalysis : Analysis Toy
clashAnalysis = ptH ∥ hist1D "pt" (axis 20 0 300) (# "pt")

_ : hasHistConflict (analyze clashAnalysis) ≡ true
_ = refl

_ : hasHistConflict (analyze (ptH ∥ hist1D "pt" (axis 30 0 500) (# "pt"))) ≡ true
_ = refl

_ : hasHistConflict (analyze demoAnalysis) ≡ false
_ = refl

-- Three more parameters, of a trigger, a weight and an observable.
trg wgt val′ : Param
trg = param "trg"
wgt = param "wgt"
val′ = param "val"

-- Variations are collected from cuts, weights and observables, once each.
variedEverywhere : Analysis Toy
variedEverywhere =
  when (varied trg up (# "pass_trig") (litB true))
    (withSF "id" (varied wgt up (litN 1) (litN 2))
      (hist1D "pt" ptAxis (varied val′ up (# "pt") (varied trg up (litN 0) (litN 1)))))

_ : length (variations variedEverywhere) ≡ 3
_ = refl

_ : nVarSlots (planOf variedEverywhere) ≡ 4
_ = refl

-- By default one shift at a time: under `trg` alone the event passes the cut, the weight
-- and the observable stay nominal, and the inner `varied trg` is not reached.
_ : evalEvent variedEverywhere (toyEvent 1 40 3 false true)
  ≡ mkFill "pt" (trg at up) ptAxis (fromℕℚ 40) (fromℕℚ 1) ∷ []
_ = refl

-- A parameter is its name: two components that both shift "jes" share it, however
-- each defined it, and another name is another parameter.
_ : variations (hist1D "a" ptAxis ptScaled
                ∥ hist1D "b" ptAxis (varied (param "jer") up (# "pt") (litN 0))
                ∥ hist1D "c" ptAxis (varied (param "jes") up (# "pt") (litN 0)))
  ≡ (param "jer" , up) ∷ (jes , up) ∷ []
_ = refl

-- A slot is not a parameter, so one name for both is no clash.
sameName : Analysis Toy
sameName = withSF "jes" (litN 2) (withSF "btag" ptScaled ptH)

_ : sfSlots (analyze sameName) ≡ "jes" ∷ "btag" ∷ []
_ = refl

_ : varIds (analyze sameName) ≡ (jes , up) ∷ []
_ = refl

_ : hasDuplicateSF (analyze sameName) ≡ false
_ = refl

-- The tensor plan shared by the backends.
_ : nVarSlots (planOf demoAnalysis) ≡ 2
_ = refl

_ : nHistSlots (planOf demoAnalysis) ≡ 2
_ = refl

_ : nBinSlots (planOf demoAnalysis) ≡ 30
_ = refl

-- Which variations can change which histograms, read off the syntax.
separate : Analysis Toy
separate =
    channel "a" (hist1D "pt" ptAxis ptScaled)
  ∥ channel "b" (withSF "id" (varied wgt up (litN 2) (litN 3)) ptH)
  ∥ channel "c" (when (varied trg up (# "pass_trig") (# "is_barrel")) nJetsH)

_ : histVariations separate
  ≡ ("c/njets" , (trg at up) ∷ []) ∷ ("b/pt" , (wgt at up) ∷ []) ∷ ("a/pt" , (jes at up) ∷ []) ∷ []
_ = refl

_ : length (nominalCopies separate) ≡ 6
_ = refl

-- The cutflow sees cuts and weights, not observables: `jes` only shifts
-- an observable.
_ : cutVariations separate ≡ (wgt at up) ∷ (trg at up) ∷ []
_ = refl

-- The shifted side of one variation never runs under another, so a `varied`
-- nested there reaches nothing.
_ : reaches {Toy} (hist1D "x" ptAxis (varied val′ up (# "pt") (varied trg up (litN 0) (litN 1)))) (trg at up) "x"
  ≡ false
_ = refl

------------------------------------------------------------------------
-- 5. Reference evaluation oracle tests
------------------------------------------------------------------------

evtBarrel : Event Toy
evtBarrel = toyEvent 1 40 3 true true

evtEndcap : Event Toy
evtEndcap = toyEvent 2 50 2 true false

evtFailTrig : Event Toy
evtFailTrig = toyEvent 1 60 4 false true

-- Trigger fail → short-circuited, 0 fills.
_ : evalEvent demoAnalysis evtFailTrig ≡ []
_ = refl

-- Barrel event: weight 1 * SF 2 = 2.
_ : evalEvent demoAnalysis evtBarrel
  ≡ mkFill "signal/pt" nominal ptAxis (q 40) (q 2)
  ∷ mkFill "signal/njets" nominal nJetsAxis (q 3) (q 2)
  ∷ mkFill "signal/pt" (jes at up) ptAxis (q 50) (q 2)
  ∷ mkFill "signal/njets" (jes at up) nJetsAxis (q 3) (q 2)
  ∷ []
_ = refl

-- Endcap event: weight 2 * SF 3 = 6.
_ : evalEvent demoAnalysis evtEndcap
  ≡ mkFill "signal/pt" nominal ptAxis (q 50) (q 6)
  ∷ mkFill "signal/njets" nominal nJetsAxis (q 2) (q 6)
  ∷ mkFill "signal/pt" (jes at up) ptAxis (toℚ (dec 625 1)) (q 6)
  ∷ mkFill "signal/njets" (jes at up) nJetsAxis (q 2) (q 6)
  ∷ []
_ = refl

-- Fractional scale factors are exact: 2 * 0.95 = 1.9.
_ : evalEvent (withSF "id" (lit (dec 95 2)) ptH) evtEndcap
  ≡ mkFill "pt" nominal ptAxis (q 50) (toℚ (dec 19 1)) ∷ []
_ = refl

-- Reference binning: interior, on an edge, under- and overflow.
_ : binOf ptAxis (q 35) ≡ 3
_ = refl

_ : binOf ptAxis (q 30) ≡ 3
_ = refl

_ : binOf ptAxis (q 0) ≡ 0
_ = refl

_ : binOf ptAxis (q 900) ≡ 29
_ = refl

-- Negative and fractional edges, e.g. a pseudorapidity axis.
_ : binOf (mkAxis 5 (negD 25 1) (dec 25 1)) (toℚ (negD 6 1)) ≡ 1
_ = refl

_ : showDec (negD 5 2) ≡ "-0.05"
_ = refl

------------------------------------------------------------------------
-- 6. Schemas, Surface DSL and pretty printer
------------------------------------------------------------------------

-- Ergonomic auto-checked SF combination (no manual proof needed!):
sfAuto : SF (singleSlot {2} zero ∪ₛ singleSlot {2} (suc zero)) ℕ
sfAuto = combineSF! _*_ {refl} sf0 sf1

_ : runSF _*_ 1 sfAuto ≡ 15
_ = refl

-- A user-defined schema, with `ite` and `orB` over its columns.
Mu : Schema
Mu = "pt" ∶ num ∷ "eta" ∶ num ∷ "tight" ∶ bool ∷ []

muEvent : Event Mu
muEvent = mkEvent (q 1) (q 20 ∷ toℚ (negD 12 1) ∷ false ∷ [])

muAnalysis : Analysis Mu
muAnalysis =
  when (orB (# "tight") (ge (# "pt") (litN 10)))
    (hist1D "x" (axis 10 0 100) (ite (# "tight") (# "eta") (add (# "pt") (litN 5))))

_ : evalEvent muAnalysis muEvent ≡ mkFill "x" nominal (axis 10 0 100) (q 25) (q 1) ∷ []
_ = refl

-- Ergonomic `do`-notation pipeline:
doPipeline : Analysis Toy
doPipeline = runPipeline
  (do
    inChannel "sr"
    require (trigAndPt 25)
    applySFStep "id" (litN 2))
  basicKinH

_ : hasDuplicateSF (analyze doPipeline) ≡ false
_ = refl

_ : evalEvent doPipeline evtBarrel
  ≡ mkFill "sr/pt" nominal ptAxis (q 40) (q 2)
  ∷ mkFill "sr/njets" nominal nJetsAxis (q 3) (q 2)
  ∷ []
_ = refl

_ : showAnalysis doPipeline
  ≡ "channel sr\n  count (pass_trig && (pt >= 25.0))\n  where (pass_trig && (pt >= 25.0))\n    sf id 2.0\n      hist pt [30, 0.0, 300.0] pt\n      hist njets [10, 0.0, 10.0] njets\n"
_ = refl

------------------------------------------------------------------------
-- 7. Phase 2 tests: Cutflow (inefficiency SFs) & verified Optimize
------------------------------------------------------------------------

-- When trigger fails, the cutflow STILL preserves the SF weight!
sfThenCut : Analysis Toy
sfThenCut = withSF "id" (litN 3) (channelWithCut "sr" (# "pass_trig") ptH)

_ : evalCutflow sfThenCut evtFailTrig
  ≡ mkCutEntry nominal "sr" "pass_trig" 0 1 (q 0) (q 3) ∷ []
_ = refl

_ : evalCutflow sfThenCut evtBarrel
  ≡ mkCutEntry nominal "sr" "pass_trig" 1 0 (q 3) (q 0) ∷ []
_ = refl

-- `branch` records its condition too, so the failing arm's weight is kept.
branchCut : Analysis Toy
branchCut = withSF "id" (litN 3) (channel "b" (branch (# "is_barrel") ptH ptH))

_ : evalCutflow branchCut evtBarrel
  ≡ mkCutEntry nominal "b" "is_barrel" 1 0 (q 3) (q 0) ∷ []
_ = refl

-- Cutflows per variation. `jes` raises the SF and lowers the threshold.
-- Cuts that are never reached still have a (zero) line, so events line up.
variedCuts : Analysis Toy
variedCuts =
  withSF "id" (varied jes up (litN 1) (litN 2))
    (when (ge (# "pt") (varied jes up (litN 50) (litN 30)))
      (when (# "is_barrel") ptH))

_ : cutflowStream variedCuts (evtBarrel ∷ evtEndcap ∷ [])
  ≡ mkCutEntry nominal  "" "(pt >= vary[jes = 1](50.0 -> 30.0))" 1 1 (q 2) (q 1)
  ∷ mkCutEntry nominal  "" "is_barrel" 0 1 (q 0) (q 2)
  ∷ mkCutEntry (jes at up) "" "(pt >= vary[jes = 1](50.0 -> 30.0))" 2 0 (q 6) (q 0)
  ∷ mkCutEntry (jes at up) "" "is_barrel" 1 1 (q 2) (q 4)
  ∷ []
_ = refl

-- Dead-branch elimination simplifies `when (litB false)` to `empty`
-- and `when (andB (litB true) trig)` to `when trig`, in the row it had.
messyAnalysis : Analysis Toy
messyAnalysis =
  (when (litB false) ptH)
  ∥ (when (andB (litB true) (# "pass_trig")) (hist1D "pt" ptAxis (add (litN 0) (# "pt"))))

_ : deadBranchElim messyAnalysis ≡ whenAs "(true && pass_trig)" (# "pass_trig") ptH
_ = refl

-- Verified soundness holds for every event:
_ : evalUnder [] (deadBranchElim messyAnalysis) evtBarrel
  ≡ evalUnder [] messyAnalysis evtBarrel
_ = deadBranchElim-sound messyAnalysis [] evtBarrel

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

{-# OPTIONS --guardedness #-}

-- Writes what `make rt-test` needs into `_build/rt/`:
--   * `kernels.mlir`: the kernel and the finalize function of each analysis,
--   * `expected.h`:   pseudo-random events, and what the specification
--                     (`HEP.Semantics.Specification`) gives on them in exact
--                     arithmetic: every histogram bin and the cutflow.
-- The C harness `runtime/test_kernel.c` runs the compiled kernels on the same
-- events and compares. So the expected values are never copied by hand.
--
-- The input has events with more objects than the schemas allow. The specification
-- is given for them truncated, with the number of such events.
module Emit where

open import IO hiding (when)
open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.Integer.Show renaming (show to showℤ)
open import Data.List.Base
  using (List; []; _∷_; map; applyUpTo; upTo; concatMap; length; head; drop)
  renaming (_++_ to _++ˡ_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _%_; _/_; _≡ᵇ_)
open import Data.Nat.Show using (show)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; ↥_; ↧ₙ_) renaming (_+_ to _+ℚ_; _*_ to _*ℚ_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.String.Base using (String; _++_; intersperse; unlines)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Polymorphic.Base using (⊤)
open import Function.Base using (_∘_)
open import System.Exit using (exitFailure)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Arrow using (_⇒_; []; _∷ᵉ_; _∷ᶜ_)
open import HEP.DSL.Step using (along; arrˢ; letˢ; whereˢ; weighˢ; _⨾_)
open import HEP.DSL.Rename using (renameᵃ; byName; byNameWith)
open import HEP.DSL.Fold using (sumOver; countOf)
open import HEP.DSL.Collection
  using (Coll; from; select; refine; countIn; sumIn; leadingIn; forEachIn
        ; countObjects; weighAll)
open import HEP.Backend.Plan
open import HEP.Category.Fold using (sumw; sumw2; sumwx)
open import HEP.DSL.Sites using (cutSites)
open import HEP.DSL.Point using (Point)
open import HEP.DSL.Variations using (universes; defaultPoints)
open import HEP.Semantics.Meaning using (Record)
open import HEP.Semantics.Output using (CutEntry; passN; failN; passW; failW)
open import HEP.Semantics.Specification
  using (meaningEvent; binned; binOfBinned; cutTableOfBags)
open import HEP.Examples.Toy
open import HEP.Examples.Jets
open import HEP.MLIR.LowerAnalysis using (nCuts; emitCutNames)
open import HEP.Backend.Check using (Problem; showProblem)
open import HEP.MLIR.Compile using (compile)
open import HEP.MLIR.Truncated using (emitCollections)
open import HEP.Semantics.Truncation using (collections; truncatedOf)

-- The parameters shifted here, beside `jes`: of a weight, of a selection, of
-- something else, and the scale of `met`.
wgt sel alt mes : Param
wgt = param "wgt"
sel = param "sel"
alt = param "alt"
mes = param "mes"

-- A second analysis exercising what the demo does not: `branch` without SFs,
-- `orB`, `eqN`, `ite`, `mul`, fractional weights, a negative axis, repeated
-- fills of one histogram, and several variations reaching a branch condition,
-- a weight, a boolean column and observables.
edgeAnalysis : Analysis Toy
edgeAnalysis =
  withSF "trig" (varied wgt up (lit (dec 95 2)) (lit (dec 105 2)))
    (branch (orB (eqN (varied sel up (# "njets") (add (# "njets") (litN 1))) (litN 2))
                 (notB (# "pass_trig")))
      (channel "a" (hist1D "d" (mkAxis 5 (negD 25 1) (dec 25 1))
                      (add (mul (# "njets") (lit (dec 5 1))) (lit (negD 2 0)))))
      (channel "b"
         (hist1D "x" ptAxis (ite (varied alt up (# "is_barrel") (notB (# "is_barrel")))
                                 (# "pt") (lit (dec 3050 1))))
        ∥ channel "b" (hist1D "x" ptAxis (varied alt up (# "pt") (mul (# "pt") (lit (dec 75 2)))))
        ∥ channel "b" (when (ge ptScaled (litN 100)) (hist1D "x" ptAxis (# "pt")))))

-- Variations that each reach only some histograms, so most slots are copied
-- from nominal. `c/njets` is filled twice and only one fill depends on `sel`.
splitAnalysis : Analysis Toy
splitAnalysis =
    channel "a" (hist1D "pt" ptAxis ptScaled)
  ∥ channel "b" (withSF "id" (varied wgt up (litN 2) (litN 3)) ptH)
  ∥ channel "c" (when (varied sel up (# "pass_trig") (# "is_barrel")) nJetsH)
  ∥ channel "c" nJetsH

-- No cuts at all, so the cutflow tensor has no rows.
flatAnalysis : Analysis Toy
flatAnalysis = hist1D "pt" ptAxis ptScaled

-- One event fills a bin several times without a loop: twice alike, three times
-- with a variation of one weight, and twice with weights that cancel, where
-- `Σy²` is zero and the squares of the fills are not.
twiceAnalysis : Analysis Toy
twiceAnalysis =
    channel "alike" (ptH ∥ ptH)
  ∥ channel "thrice" (ptH ∥ withSF "id" (varied wgt up (litN 2) (litN 3)) ptH
                          ∥ hist1D "pt" ptAxis ptScaled)
  ∥ channel "cancel" (nJetsH ∥ withSF "trig" (lit (negD 1 0)) nJetsH)
  ∥ channel "once" ptH

-- Few bins, so most events have several jets in one. Two loops and an event-level
-- fill share a path.
coarseAnalysis : Analysis Jets
coarseAnalysis =
  channel "all"
    (  forEach "jets" (hist1D "pt" coarse (varied jes up (# "pt") (mul (# "pt") (lit (dec 125 2)))))
     ∥ forEach "jets" (when (# "btag") (withSF "id" (varied wgt up (lit (dec 5 1)) (negated 1))
                        (hist1D "pt" coarse (# "pt"))))
     ∥ when (# "pass_trig") (hist1D "pt" coarse (# "met")))
  ∥ channel "once" (hist1D "met" coarse (# "met"))
  where
    coarse : Axis
    coarse = axis 2 0 200

    negated : ∀ {Γ} → ℕ → Expr Γ num
    negated n = lit (negD n 0)

------------------------------------------------------------------------
-- Analyses that run on bound values
------------------------------------------------------------------------

-- `pt` is half the input's, and one and a half times it when `jes` is shifted. It
-- hides the input's `pt`, which nothing here may read.
calibration : Toy ⇒ Toy
calibration =
     varied jes up (mul (# "pt") (lit (dec 5 1))) (mul (# "pt") (lit (dec 15 1)))
  ∷ᵉ # "njets" ∷ᵉ # "pass_trig" ∷ᵉ # "is_barrel" ∷ᵉ []

calibratedAnalysis : Analysis Toy
calibratedAnalysis = along calibration
  (  channel "sel"
       (when (andB (# "pass_trig") (ge (# "pt") (litN 50)))
         (  hist1D "pt" ptAxis (# "pt")
          ∥ withSF "id" (ite (ge (# "pt") (litN 100)) (litN 2) (litN 1)) nJetsH))
   -- The same bin twice for one event, so through the scratch.
   ∥ channel "twice" (ptH ∥ ptH))

-- Two arrows, one after the other, on `Jets`. The first hides `met` and adds
-- `ht` and a condition on it. The second's fold reads all three.
WithHt Relative : Schema
WithHt   = "met" ∶ num ∷ "ht" ∶ num ∷ "hard" ∶ bool ∷ "jets" ∶* JetFields atMost 20
         ∷ "pass_trig" ∶ bool ∷ []
Relative = "rel" ∶ num ∷ WithHt

addHt : Jets ⇒ WithHt
addHt =
     varied mes up (add (# "met") (litN 25)) (mul (# "met") (litN 2))
  ∷ᵉ sumOver "jets" (varied jes up (# "pt") (mul (# "pt") (lit (dec 125 2))))
  ∷ᵉ ge (sumOver "jets" (# "pt")) (add (# "met") (litN 100))
  ∷ᵉ #* "jets" ∷ᶜ # "pass_trig" ∷ᵉ []

addRel : WithHt ⇒ Relative
addRel =
     sumOver "jets"
       (ite (orB (andB (# "hard") (ge (mul (# "pt") (litN 4)) (# "ht")))
                 (ge (# "pt") (# "met")))
            (# "pt") (litN 0))
  ∷ᵉ # "met" ∷ᵉ # "ht" ∷ᵉ # "hard" ∷ᵉ #* "jets"
  ∷ᶜ # "pass_trig" ∷ᵉ []

-- The bound values are read by a cut, a weight, histograms, the body of a loop
-- beside values of its own, and a binding inside the body.
boundAnalysis : Analysis Jets
boundAnalysis =
  (arrˢ addHt ⨾ arrˢ addRel) ⨾
    (  hist1D "met" metAxis (# "met")
     ∥ hist1D "rel" htAxis (# "rel")
     ∥ channel "cut"
         (when (andB (ge (# "ht") (litN 100)) (ge (# "rel") (# "met")))
           (withSF "id" (ite (ge (# "ht") (litN 200)) (litN 2) (litN 1))
             (  hist1D "ht" htAxis (# "ht")
              ∥ forEach "jets"
                  (when (ge (mul (# "pt") (litN 4)) (# "ht"))
                    (  hist1D "lead" htAxis (# "pt")
                     ∥ hist1D "met" metAxis (# "met"))))))
     ∥ channel "each"
         (forEachWith "jets" ("half" ≔ mul (# "ht") (lit (dec 5 1)) ⨾ done)
           (  when (andB (# "hard") (ge (# "half") (# "pt")))
                (hist1D "pt" htAxis (add (# "pt") (# "met")))
            ∥ (letˢ "met" (add (# "met") (# "pt")) ⨾ whereˢ (ge (# "met") (# "rel"))) ⨾
                (hist1D "sum" htAxis (add (# "met") (# "half"))))))

-- Written on a smaller schema with other names, and moved to `Jets`.
Small : Schema
Small = "clusters" ∶* JetFields atMost 20 ∷ "energy" ∶ num ∷ []

smallAnalysis : Analysis Small
smallAnalysis =
    hist1D "e" metAxis (# "energy")
  ∥ when (ge (# "energy") (litN 50))
      (  hist1D "sum" htAxis (sumOver "clusters" (ite (ge (# "pt") (# "energy")) (# "pt") (litN 0)))
       ∥ forEachWith "clusters" ("e" ≔ add (# "energy") (litN 0) ⨾ done)
           (when (ge (# "pt") (# "e")) (hist1D "c" htAxis (# "pt"))))

movedAnalysis : Analysis Jets
movedAnalysis =
  renameᵃ (byNameWith (("clusters" , "jets") ∷ ("energy" , "met") ∷ [])) smallAnalysis

------------------------------------------------------------------------
-- Good jets, defined once (`HEP.DSL.Collection`)
------------------------------------------------------------------------

-- `pt` calibrated, and 25% higher when `jes` is shifted, so the cut on it lets other
-- jets through. The factors multiply exactly in f64.
goodJets : Coll Jets (("pt" , num) ∷ ("sf" , num) ∷ ("btag" , bool) ∷ [])
goodJets =
  select "jets" (ge calibrated (litN 40))
    (  "pt"   ≔ calibrated
     ⨾ "sf"   ≔ ite (# "btag") (varied wgt up (lit (dec 5 1)) (lit (dec 25 2))) (litN 2)
     ⨾ "btag" ≔ # "btag"
     ⨾ done)
  where
    calibrated : Expr (inner JetFields Jets) num
    calibrated = varied jes up (# "pt") (mul (# "pt") (lit (dec 125 2)))

goodB : Coll Jets (("pt" , num) ∷ [])
goodB = refine goodJets (# "btag") ("pt" ≔ # "pt" ⨾ done)

-- Every derived form, several uses of one definition, and a definition whose cut
-- reads a value of the event, bound first: its fold and its loop read it.
goodAnalysis : Analysis Jets
goodAnalysis =
    hist1D "met" metAxis (# "met")
  ∥ channel "obs"
      (  hist1D "n" countAxis (countIn goodJets)
       ∥ hist1D "nb" countAxis (countIn goodB)
       ∥ hist1D "ht" htAxis (sumIn goodJets (# "pt"))
       ∥ hist1D "lead" htAxis (leadingIn goodJets (# "pt") (# "pt") (negD 1 0))
       ∥ hist1D "leadsf" countAxis (leadingIn goodJets (# "pt") (# "sf") (negD 1 0)))
  ∥ channel "two"
      (whenAs "two good" (ge (countIn goodJets) (litN 2))
        (hist1D "ht" htAxis (sumIn goodJets (# "pt"))))
  ∥ channel "count" (countObjects "good jets" goodJets ∥ countObjects "good b" goodB)
  ∥ channel "jet"
      (forEachIn goodJets
        (  hist1D "pt" htAxis (# "pt")
         ∥ withSF "obj" (# "sf") (hist1D "wpt" htAxis (# "pt"))
         ∥ whenAs "hard" (ge (# "pt") (# "met")) (hist1D "hard" htAxis (# "pt"))))
  ∥ channel "b" (forEachIn goodB (hist1D "pt" htAxis (# "pt")))
  ∥ channel "joint"
      (weighAll "jet" goodJets (# "sf") ⨾
        (  hist1D "met" metAxis (# "met")
         ∥ forEachIn goodB (hist1D "pt" htAxis (# "pt"))))
  -- The jets that fail have a factor too, so over the source.
  ∥ channel "ineff"
      (weighAll "ineff" (from "jets")
             (ite (ge (varied jes up (# "pt") (mul (# "pt") (lit (dec 125 2)))) (litN 40))
                  (ite (# "btag") (lit (dec 5 1)) (litN 2))
                  (lit (dec 5 1))) ⨾
        hist1D "met" metAxis (# "met"))
  ∥ channel "rel"
      (letˢ "soft" (mul (sumIn goodJets (# "pt")) (lit (dec 25 2))) ⨾
        (  hist1D "n" countAxis (countIn relJets)
         ∥ hist1D "sum" htAxis (sumIn relJets (add (# "pt") (# "soft")))
         ∥ forEachIn relJets (hist1D "pt" htAxis (add (# "pt") (# "soft")))))
  where
    relJets : Coll ("soft" ∶ num ∷ Jets) (("pt" , num) ∷ [])
    relJets = select "jets" (ge (# "pt") (# "soft")) ("pt" ≔ # "pt" ⨾ done)

------------------------------------------------------------------------
-- Other maxima
------------------------------------------------------------------------

-- `Jets`, with at most `m` jets. An analysis on `Jets` moves to it for `m ≤ 20`,
-- and then means the analysis on the first `m` jets.
JetsUpTo : ℕ → Schema
JetsUpTo m = "met" ∶ num ∷ "jets" ∶* JetFields atMost m ∷ "pass_trig" ∶ bool ∷ []

upTo3 : Analysis Jets → Analysis (JetsUpTo 3)
upTo3 = renameᵃ byName

upTo7 : Analysis Jets → Analysis (JetsUpTo 7)
upTo7 = renameᵃ byName

-- Two collections with maxima of their own.
MuonFields : Fields
MuonFields = ("pt" , num) ∷ []

Both : Schema
Both = "met" ∶ num ∷ "jets" ∶* JetFields atMost 3 ∷ "muons" ∶* MuonFields atMost 2
     ∷ "pass_trig" ∶ bool ∷ []

-- Folds and loops over each, a fold over one in a loop over the other, a histogram
-- that both fill with several values of an event in a bin, and a selection: a hard
-- jet or muon after the maximum does not count.
bothAnalysis : Analysis Both
bothAnalysis =
    hist1D "njets" countAxis (countOf "jets")
  ∥ hist1D "nmuons" countAxis (countOf "muons")
  ∥ channel "hard"
      (when (ge (countIn hardJets) (litN 1))
        (  hist1D "nmuons" countAxis (countOf "muons")
         ∥ hist1D "lead" htAxis (leadingIn hardJets (# "pt") (# "pt") (negD 1 0))))
  ∥ channel "all"
      (  forEach "jets" (hist1D "pt" wide (varied jes up (# "pt") (mul (# "pt") (lit (dec 125 2)))))
       ∥ forEach "muons" (withSF "id" (varied wgt up (litN 1) (litN 2)) (hist1D "pt" wide (# "pt"))))
  ∥ channel "near"
      (forEachWith "muons" ("ht" ≔ sumOver "jets" (# "pt") ⨾ done)
        (when (ge (# "ht") (mul (# "pt") (litN 2)))
          (hist1D "ht" htAxis (add (# "ht") (# "pt")))))
  where
    wide : Axis
    wide = axis 8 0 200

    hardJets : Coll Both (("pt" , num) ∷ [])
    hardJets = select "jets" (ge (# "pt") (litN 150)) ("pt" ≔ # "pt" ⨾ done)

------------------------------------------------------------------------
-- Pseudo-random events. All values are multiples of 0.25, so exact in f64,
-- and many fall exactly on bin edges.
------------------------------------------------------------------------

next : ℕ → ℕ
next s = (s * 1103515245 + 12345) % 2147483648

draw : ℕ → ℕ → ℕ × ℕ            -- state, bound ↦ value, state
draw s zero    = 0 , next s
draw s (suc b) = ((s / 65536) % suc b) , next s

quarter : ℕ → ℚ
quarter n = fromℕℚ n *ℚ toℚ (dec 25 2)

events : ℕ → ℕ → List (Event Toy)
events zero    _  = []
events (suc k) s₀ =
  let w  , s₁ = draw s₀ 8
      pt , s₂ = draw s₁ 1400     -- 0 … 350 in steps of 0.25
      nj , s₃ = draw s₂ 12
      tr , s₄ = draw s₃ 4
      br , s₅ = draw s₄ 2
  in mkEvent (quarter (suc w))
       (quarter pt ∷ fromℕℚ nj ∷ not0 tr ∷ not0 br ∷ [])
     ∷ events k s₅
  where
    not0 : ℕ → Bool
    not0 zero = false
    not0 _    = true

nEvents : ℕ
nEvents = 1003

-- Jets of an event.
jetsOf : ℕ → ℕ → List (ORow JetFields) × ℕ
jetsOf zero    s = [] , s
jetsOf (suc k) s =
  let pt , s₁ = draw s 800       -- 0 … 200 in steps of 0.25
      b  , s₂ = draw s₁ 3
      rest , s₃ = jetsOf k s₂
  in (quarter pt ∷ (b ≡ᵇ 0) ∷ []) ∷ rest , s₃

-- The input: 0 to 7 jets in an event, and 19 to 22 in some, so that every maximum
-- used here is met exactly and passed.
jetEvents′ : ∀ {m} → ℕ → ℕ → List (RawEvent (JetsUpTo m))
jetEvents′ zero    _  = []
jetEvents′ (suc k) s₀ =
  let w   , s₁ = draw s₀ 8
      met , s₂ = draw s₁ 800
      n   , s₃ = if k % 50 ≡ᵇ 0 then many (draw s₂ 4) else draw s₂ 8
      js  , s₄ = jetsOf n s₃
      tr  , s₅ = draw s₄ 4
  in mkRaw (quarter (suc w))
       (quarter met ∷ js ∷ (if tr ≡ᵇ 0 then false else true) ∷ [])
     ∷ jetEvents′ k s₅
  where
    many : ℕ × ℕ → ℕ × ℕ
    many (n , s) = 19 + n , s

-- The same events with 0 to 4 muons each.
bothEvents : List (RawEvent Both)
bothEvents = go (jetEvents′ {3} nEvents 511) 77
  where
    muonsOf : ℕ → ℕ → List (ORow MuonFields) × ℕ
    muonsOf zero    s = [] , s
    muonsOf (suc k) s =
      let pt , s₁ = draw s 800
          rest , s₂ = muonsOf k s₁
      in (quarter pt ∷ []) ∷ rest , s₂

    go : List (RawEvent (JetsUpTo 3)) → ℕ → List (RawEvent Both)
    go []                                    _  = []
    go (mkRaw w (met ∷ js ∷ trig ∷ []) ∷ es) s₀ =
      let n  , s₁ = draw s₀ 5
          ms , s₂ = muonsOf n s₁
      in mkRaw w (met ∷ js ∷ ms ∷ trig ∷ []) ∷ go es s₂

-- Where each event's objects start, and where the last one's end.
offsets : ∀ {fs} → ℕ → List (List (ORow fs)) → List ℕ
offsets n []         = n ∷ []
offsets n (js ∷ jss) = n ∷ offsets (n + length js) jss

------------------------------------------------------------------------
-- What the specification gives, laid out like the kernel's tensors
------------------------------------------------------------------------

-- These are `HEP.Semantics.Specification`, not the evaluators or the core. The
-- bag of each event is computed once for each point and shared by the bins,
-- and by the rows: hence `binOfBinned`, proved equal to the `binOfBags` that
-- `binContent` is, and `cutTableOfBags`, which is how `cutTable` is defined.

Cells : Set
Cells = List ℚ

-- `binContent` for every variation, histogram and bin, in that order. Each
-- fill is binned once for its histogram (`binOfBinned-binned`). Slots without
-- a histogram are zero.
reference : ∀ {Γ} → Analysis Γ → List (Event Γ) → Cells
reference a es = concatMap universe (universes (planVars p))
  where
    p = planOf a

    histogram : List (List Record) → Maybe String → Cells
    histogram bags nothing  =
      applyUpTo (λ _ → 0ℚ) (nBinSlots p * 3)
    histogram bags (just h) =
      let own = map (concatMap (binned h)) bags
      in concatMap (λ b → let y = binOfBinned b own
                          in sumw y ∷ sumw2 y ∷ sumwx y ∷ [])
                   (upTo (nBinSlots p))

    universe : Point → Cells
    universe u =
      let bags = map (meaningEvent u a) es
      in concatMap (λ j → histogram bags (head (drop j (map proj₁ (planHists p)))))
                   (upTo (nHistSlots p))

-- The specification's cutflow, laid out `[vars][cuts][4]`: the rows of each
-- point in turn, nominal first, which is the kernel's order.
cutCells : List CutEntry → Cells
cutCells = concatMap λ c →
  fromℕℚ (passN c) ∷ fromℕℚ (failN c) ∷ passW c ∷ failW c ∷ []

-- `streamCutflow a es`, with each point's bags computed once.
cutReference : ∀ {Γ} → Analysis Γ → List (Event Γ) → Cells
cutReference a es =
  cutCells (concatMap (λ u → cutTableOfBags u (cutSites "" a) (map (meaningEvent u a) es))
                      (universes (defaultPoints a)))

------------------------------------------------------------------------
-- C output
------------------------------------------------------------------------

cNum : ℚ → String
cNum q = showℤ (↥ q) ++ ".0/" ++ show (↧ₙ q) ++ ".0"

cBool : Bool → String
cBool true  = "1"
cBool false = "0"

cArray : String → String → List String → String
cArray ty name xs =
  "static const " ++ ty ++ " " ++ name ++ "[] = {\n" ++ intersperse ",\n" xs ++ "\n};\n"

cShape : ∀ {Γ} → String → Analysis Γ → String
cShape name a =
  let p = planOf a
  in "#define " ++ name ++ "_VARS " ++ show (nVarSlots p) ++ "\n"
  ++ "#define " ++ name ++ "_HISTS " ++ show (nHistSlots p) ++ "\n"
  ++ "#define " ++ name ++ "_BINS " ++ show (nBinSlots p) ++ "\n"
  ++ "#define " ++ name ++ "_COPIES " ++ show (length (nominalCopies a)) ++ "\n"
  ++ "#define " ++ name ++ "_CUTS " ++ show (nCuts a) ++ "\n"
  ++ "#define " ++ name ++ "_CUT_COPIES " ++ show (length (cutCopies a)) ++ "\n"

cutArray : ∀ {Γ} → String → Analysis Γ → List (Event Γ) → String
cutArray name a es =
  cArray "double" (name ++ "_cutflow") (map cNum (cutReference a es))
    ++ emitCutNames name a

toyData : String
toyData =
  let es = events nEvents 2026
      column : ∀ {τ} → Ref Toy (val τ) → List ⟦ τ ⟧ᵀ
      column r = map (λ e → lookupRow (row e) r) es
  in cArray "double" "ev_pt" (map cNum (column here))
  ++ cArray "double" "ev_njets" (map cNum (column (there here)))
  ++ cArray "uint8_t" "ev_pass_trig" (map cBool (column (there (there here))))
  ++ cArray "uint8_t" "ev_is_barrel" (map cBool (column (there (there (there here)))))
  ++ cArray "double" "ev_weight" (map (λ e → cNum (weight e)) es)
  ++ cShape "DEMO" demoAnalysis
  ++ cArray "double" "demo_expected" (map cNum (reference demoAnalysis es))
  ++ cShape "EDGE" edgeAnalysis
  ++ cArray "double" "edge_expected" (map cNum (reference edgeAnalysis es))
  ++ cShape "SPLIT" splitAnalysis
  ++ cArray "double" "split_expected" (map cNum (reference splitAnalysis es))
  ++ cShape "FLAT" flatAnalysis
  ++ cArray "double" "flat_expected" (map cNum (reference flatAnalysis es))
  ++ cShape "TWICE" twiceAnalysis
  ++ cArray "double" "twice_expected" (map cNum (reference twiceAnalysis es))
  ++ cShape "CALIB" calibratedAnalysis
  ++ cArray "double" "calib_expected" (map cNum (reference calibratedAnalysis es))
  ++ cutArray "calib" calibratedAnalysis es
  ++ cutArray "demo" demoAnalysis es
  ++ cutArray "edge" edgeAnalysis es
  ++ cutArray "split" splitAnalysis es

-- One analysis: its shape and what the specification gives, on the events
-- truncated.
results : ∀ {Γ} → String → String → Analysis Γ → List (RawEvent Γ) → String
results name NAME a input =
     cShape NAME a
  ++ cArray "double" (name ++ "_expected") (map cNum (reference a es))
  ++ cutArray name a es
  where es = map truncate input

-- The number of events truncated, for each collection of the schema.
truncations : ∀ {Γ} → String → List (RawEvent Γ) → String
truncations {Γ} name input =
  cArray "int64_t" (name ++ "_truncations") (map (λ c → show (truncatedOf c input)) (collections Γ))
    ++ emitCollections name Γ

muonData : String
muonData =
  let mss = map (λ e → lookupRaw (rowʳ e) (there (there here))) bothEvents
      ms  = concatMap (λ x → x) mss
  in cArray "int64_t" "muon_offsets" (map show (offsets 0 mss))
  ++ cArray "double" "muon_pt" (map (λ { (pt ∷ []) → cNum pt }) ms)
  ++ "#define N_MUONS " ++ show (length ms) ++ "\n"
  ++ results "both" "BOTH" bothAnalysis bothEvents
  ++ truncations "both" bothEvents

jetData : String
jetData =
  let es = jetEvents′ {20} nEvents 511
      jss = map (λ e → lookupRaw (rowʳ e) (there here)) es
      js  = concatMap (λ x → x) jss
  in cArray "double" "jet_met" (map (λ e → cNum (lookupRaw (rowʳ e) here)) es)
  ++ cArray "uint8_t" "jet_pass_trig"
       (map (λ e → cBool (lookupRaw (rowʳ e) (there (there here)))) es)
  ++ cArray "double" "jet_weight" (map (λ e → cNum (weightʳ e)) es)
  ++ cArray "int64_t" "jet_offsets" (map show (offsets 0 jss))
  ++ cArray "double" "jet_pt" (map (λ { (pt ∷ _ ∷ []) → cNum pt }) js)
  ++ cArray "uint8_t" "jet_btag" (map (λ { (_ ∷ b ∷ []) → cBool b }) js)
  ++ "#define N_JETS " ++ show (length js) ++ "\n"
  ++ results "jets" "JETS" jetAnalysis es
  ++ results "coarse" "COARSE" coarseAnalysis es
  ++ results "bound" "BOUND" boundAnalysis es
  ++ results "moved" "MOVED" movedAnalysis es
  ++ results "good" "GOOD" goodAnalysis es
  ++ truncations "jets" es
  ++ results "jets3" "JETS3" (upTo3 jetAnalysis) es3
  ++ results "coarse3" "COARSE3" (upTo3 coarseAnalysis) es3
  ++ results "bound3" "BOUND3" (upTo3 boundAnalysis) es3
  ++ results "good3" "GOOD3" (upTo3 goodAnalysis) es3
  ++ truncations "jets3" es3
  ++ results "good7" "GOOD7" (upTo7 goodAnalysis) es7
  ++ truncations "good7" es7
  where
    es3 = jetEvents′ {3} nEvents 511
    es7 = jetEvents′ {7} nEvents 511

header : String
header =
     "/* Generated by exe/Emit.agda. */\n#include <stdint.h>\n"
  ++ "#define N_EVENTS " ++ show nEvents ++ "\n"
  ++ toyData
  ++ jetData
  ++ muonData

-- Each analysis goes through `compile`, so one that fails a check stops the
-- run.
_and_ : List Problem ⊎ String → List Problem ⊎ String → List Problem ⊎ String
inj₁ ps and inj₁ qs = inj₁ (ps ++ˡ qs)
inj₁ ps and inj₂ _  = inj₁ ps
inj₂ _  and inj₁ qs = inj₁ qs
inj₂ s  and inj₂ t  = inj₂ (s ++ t)

infixr 4 _and_

kernels : List Problem ⊎ String
kernels =
      compile "demo" demoAnalysis
  and compile "edge" edgeAnalysis
  and compile "split" splitAnalysis
  and compile "flat" flatAnalysis
  and compile "twice" twiceAnalysis
  and compile "jets" jetAnalysis
  and compile "coarse" coarseAnalysis
  and compile "calib" calibratedAnalysis
  and compile "bound" boundAnalysis
  and compile "moved" movedAnalysis
  and compile "good" goodAnalysis
  and compile "jets3" (upTo3 jetAnalysis)
  and compile "coarse3" (upTo3 coarseAnalysis)
  and compile "bound3" (upTo3 boundAnalysis)
  and compile "good3" (upTo3 goodAnalysis)
  and compile "good7" (upTo7 goodAnalysis)
  and compile "both" bothAnalysis

main : Main
main = run (write kernels)
  where
    write : List Problem ⊎ String → IO ⊤
    write (inj₁ ps) = do
      putStrLn (unlines (map showProblem ps))
      exitFailure
    write (inj₂ mlir) = do
      writeFile "_build/rt/kernels.mlir" mlir
      writeFile "_build/rt/expected.h" header

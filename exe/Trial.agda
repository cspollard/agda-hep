{-# OPTIONS --guardedness #-}

-- Writes what `make trial` needs into `_build/rt/` (on trial: `docs/roadmap.md`):
--   * `trial.mlir`: the kernels of `HEP.MLIR.Trial` for the analyses of `Emit`
--                   and for some with written outputs;
--   * `trial.h`:    what the specification gives for each on the input of `Emit`,
--                   truncated to the maxima of its schema, in the kernels' layout.
-- It prints how each output is accumulated.
module Trial where

open import IO hiding (when)
open import Data.Bool.Base using (true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; [_]; map; concatMap; upTo; length; drop)
  renaming (_++_ to _++ˡ_)
open import Algebra.Bundles using (CommutativeMonoid)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Nat.Show using (show)
open import Data.Product.Base using (_,_; proj₁; proj₂) renaming (_×_ to _×ᵖ_)
open import Data.Rational.Base using (ℚ; 0ℚ)
open import Data.String.Base using (String; _++_; unlines; intersperse)
open import Data.Unit.Polymorphic.Base using (⊤)
open import Data.Vec.Base using (Vec; []; _∷_; toList)
import Data.String.Properties as StrP
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable.Core using (does)
open import System.Environment using (getArgs)
open import Level using (0ℓ)
open import System.Exit using (exitFailure)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.DSL.Blocks
open import HEP.DSL.Notation using (_≥_)
open import HEP.DSL.Output hiding (each)
open import HEP.DSL.Point using (Point; nominal; _at_; up)
open import HEP.DSL.Variations using (universes)
open import HEP.Backend.Plan
open import HEP.Examples.Toy
open import HEP.Examples.Jets
open import HEP.MLIR.LowerAnalysis using (emitFinalize; nCuts)
open import HEP.MLIR.Trial.Emit
open import HEP.MLIR.Truncated using (emitTruncated)
open import HEP.MLIR.Trial.Lower using (module Layout; module Kernel; module Sizes)
open import HEP.MLIR.Trial.Declared using (emitDeclared; checkDeclared; mixedPoints; module DeclaredKernel)
import HEP.MLIR.Trial.Declared as Decl
open import HEP.Semantics.Blocks using (dims; declared; kept)
open import HEP.Semantics.Run using () renaming (run to runStat)
open import HEP.Semantics.Specification using (observed)
open import HEP.Semantics.Written using (size)
open import HEP.Stats.Finite using (finite)
open import HEP.Stats.Measures using (module Measures)
open import HEP.Stats.Approximation finite using (statistics; moments; separately) renaming (output to statOutput)
open import HEP.Stats.Blocks finite

open import Emit hiding (main)

------------------------------------------------------------------------
-- Analyses with written outputs
------------------------------------------------------------------------

Values : Fields
Values = ("x" , num) ∷ ("isP" , bool) ∷ []

-- The loss `∫ s² dq − 2 ∫ s dp` of `s x = a + b·x` and its gradient in the
-- inputs `(a , b)`, and what is not a sum over values: the square of what one
-- event adds to the loss.
lossʷ : Written Values
lossʷ = written {inputs = ("a" , num) ∷ ("b" , num) ∷ []}
  {sums = "loss" ∷ "da" ∷ "db" ∷ []} {keeps = "loss" ∷ "da" ∷ "db" ∷ "loss2" ∷ []} inOne
  (  "loss" ≔ mul w (ite isP (mul (lit (negD 2 0)) s) (mul s s))
   ⨾ "da"   ≔ mul w (ite isP (lit (negD 2 0)) (mul (litN 2) s))
   ⨾ "db"   ≔ mul w (mul x (ite isP (lit (negD 2 0)) (mul (litN 2) s))) ⨾ done)
  (  "loss" ≔ col here ⨾ "da" ≔ col (there here) ⨾ "db" ≔ col (there (there here))
   ⨾ "loss2" ≔ mul (col here) (col here) ⨾ done)
  where
    w   = col here
    x   = col (there here)
    isP = col (there (there here))
    a   = col (there (there (there here)))
    b   = col (there (there (there (there here))))
    s   = add a (mul b x)

-- One value for each event, and beside it two, without a loop.
fitAnalysis : Analysis Toy
fitAnalysis = guard (# "pass_trig")
  (  keepAs "one" (foldᵒ lossʷ) ("x" ≔ # "pt" ⨾ "isP" ≔ # "is_barrel" ⨾ done)
   ∥ keepAs "two" (foldᵒ lossʷ) ("x" ≔ # "njets" ⨾ "isP" ≔ # "is_barrel" ⨾ done)
   ∥ guard (# "pt" ≥ litN 50)
       (keepAs "two" (foldᵒ lossʷ) ("x" ≔ # "pt" ⨾ "isP" ≔ # "is_barrel" ⨾ done)))

Plane : Fields
Plane = ("x" , num) ∷ ("z" , num) ∷ []

-- Cells of 50 GeV, so that two jets of an event often share one.
planeʷ : Written Plane
planeʷ = written {inputs = []} {sums = "y" ∷ []} {keeps = "sumw" ∷ "sumw2" ∷ []}
  (inBins (axis 4 0 200) (col here) ×ᶜ inBins (axis 20 0 200) (col (there here)))
  ("y" ≔ col here ⨾ done)
  ("sumw" ≔ col here ⨾ "sumw2" ≔ mul (col here) (col here) ⨾ done)

-- The loss of all jets of an event, and a histogram of two axes.
jetLossAnalysis : Analysis Jets
jetLossAnalysis = guard (# "pass_trig") (each (#* "jets") done
  (  keepAs "loss" (foldᵒ lossʷ) ("x" ≔ varied jes up (# "pt") (mul (# "pt") (lit (dec 125 2)))
                                   ⨾ "isP" ≔ # "btag" ⨾ done)
   ∥ keepAs "plane" (foldᵒ planeʷ) ("x" ≔ # "pt" ⨾ "z" ≔ # "met" ⨾ done)))

------------------------------------------------------------------------
-- The specification, in the layout of the kernels
------------------------------------------------------------------------

record Trial : Set where
  field
    name columns : String
    {Γ}          : Schema
    analysis     : Analysis Γ
    input        : List (RawEvent Γ)
    inputs′      : List ℚ

open Trial

inputsRow : ∀ fs → List ℚ → ORow fs
inputsRow []                _        = []
inputsRow ((_ , num) ∷ fs)  (q ∷ qs) = q ∷ inputsRow fs qs
inputsRow ((_ , num) ∷ fs)  []       = 0ℚ ∷ inputsRow fs []
inputsRow ((_ , bool) ∷ fs) qs       = false ∷ inputsRow fs (drop 1 qs)

expected : Trial → List ℚ
expected t =
  reference a es ++ˡ cutReference a es
    ++ˡ concatMap (λ u → outputs u (inputs′ t) L.written′) (universes (planVars (planOf a)))
  where
    a  = analysis t
    es = map truncate (input t)
    module L = Layout a

    outputs : Point → List ℚ → List L.Found → List ℚ
    outputs u θ []                 = []
    outputs u θ (L.found h W ∷ fs) =
      concatMap (λ c → toList (observed u a h W (inputsRow (inputs W) θ) es c)) (upTo (size (cells W)))
        ++ˡ outputs u (drop (length (inputs W)) θ) fs

-- Those on `Jets` have at most 20 jets; the others are the same analyses with at
-- most 3 and 7. Of each maximum, some events of the input have fewer, some as many
-- and some more.
trials : List Trial
trials =
    toy "demo" demoAnalysis []
  ∷ toy "edge" edgeAnalysis []
  ∷ toy "split" splitAnalysis []
  ∷ toy "flat" flatAnalysis []
  ∷ toy "twice" twiceAnalysis []
  ∷ toy "calib" calibratedAnalysis []
  ∷ toy "fit" fitAnalysis (toℚ (dec 5 1) ∷ toℚ (dec 25 2) ∷ toℚ (negD 1 0) ∷ toℚ (dec 5 1) ∷ [])
  ∷ record { name = "both" ; columns = "BOTH" ; analysis = bothAnalysis
           ; input = bothEvents ; inputs′ = [] }
  ∷ onJets "" (λ a → a) ++ˡ onJets "3" upTo3 ++ˡ onJets "7" upTo7
  where
    toy : String → Analysis Toy → List ℚ → Trial
    toy n a θ = record
      { name = n ; columns = "TOY" ; analysis = a
      ; input = map raw (events nEvents 2026) ; inputs′ = θ }

    onJets : ∀ {m} → String → (Analysis Jets → Analysis (JetsUpTo m)) → List Trial
    onJets {m} suffix upTo =
        jet′ "jets" jetAnalysis []
      ∷ jet′ "coarse" coarseAnalysis []
      ∷ jet′ "bound" boundAnalysis []
      ∷ jet′ "moved" movedAnalysis []
      ∷ jet′ "good" goodAnalysis []
      ∷ jet′ "jetloss" jetLossAnalysis (toℚ (dec 5 1) ∷ toℚ (dec 25 2) ∷ [])
      ∷ []
      where
        jet′ : String → Analysis Jets → List ℚ → Trial
        jet′ n a θ = record
          { name = n ++ suffix ; columns = "JET" ; analysis = upTo a
          ; input = jetEvents′ {m} nEvents 511 ; inputs′ = θ }

code : Trial → String
code t =
  emitTrial ("trial_" ++ name t) (analysis t)
    ++ emitFinalize ("trial_" ++ name t ++ "_finalize") (analysis t)
    ++ emitTruncated ("trial_" ++ name t ++ "_truncated") (Γ t)

table : Trial → String
table t =
    cArray "double" (name t ++ "_want") (map cNum (expected t))
 ++ cArray "double" (name t ++ "_inputs") (map cNum (0ℚ ∷ []) ++ˡ map cNum (inputs′ t))

entry : Trial → String
entry t = "  X(" ++ intersperse ", "
  ( name t ∷ columns t ∷ show (nVarSlots p) ∷ show (nHistSlots p) ∷ show (nBinSlots p)
  ∷ show (nCuts (analysis t))
  ∷ show (Sizes.outs (Kernel.sizes (analysis t))) ∷ []) ++ ") \\"
  where p = planOf (analysis t)

accumulated : Trial → String
accumulated t = name t ++ ": " ++ intersperse ", "
  (map (λ (h , w) → h ++ " " ++ showWay w) (ways (analysis t)))

------------------------------------------------------------------------
-- Declaration-based trials (`HEP.MLIR.Trial.Declared`)
------------------------------------------------------------------------

private
  module 𝔽 = Measures finite
  ⟦_⟧ᶠ = families (λ n x C → 𝔽.ret x) (λ n x C → 𝔽.∫-ret x _)

  diagVals : ∀ d → CommutativeMonoid.Carrier (statistics (separately (moments (λ n x C → 𝔽.ret x) (λ n x C → 𝔽.∫-ret x _)) d))
           → List ℚ ×ᵖ List ℚ
  diagVals zero    _ = [] , []
  diagVals (suc d) ((_ , (x ∷ []) , ((c ∷ []) ∷ [])) , rest) =
    let xs , cs = diagVals d rest in (x ∷ xs) , (c ∷ cs)

  flattenOne : (f : Family) (d : ℕ) → CommutativeMonoid.Carrier (statistics (⟦_⟧ᶠ f d)) → ℕ → List ℚ
  flattenOne point             d x           n = toList x
  flattenOne gaussian          d (m , x , C) n = toℚ (natD m) ∷ toList x ++ˡ concatMap toList (toList C)
  flattenOne (apart gaussian)  d s           n = let xs , cs = diagVals d s in toℚ (natD n) ∷ xs ++ˡ cs
  flattenOne (apart point)     d s           n = flattenPoint d s
    where
      flattenPoint : ∀ k → CommutativeMonoid.Carrier (statistics (separately (⟦_⟧ᶠ point 1) k)) → List ℚ
      flattenPoint zero    _             = []
      flattenPoint (suc k) ((x ∷ []) , r) = x ∷ flattenPoint k r
  flattenOne (apart (apart f)) zero    _       n = []
  flattenOne (apart (apart f)) (suc d) (x , r) n =
    flattenOne (apart f) 1 x n ++ˡ flattenOne (apart (apart f)) d r n

  flattenDecl : ∀ {inputs} (D : Declaration Family inputs)
              → CommutativeMonoid.Carrier (statistics (approximation ⟦_⟧ᶠ D)) → ℕ → List ℚ
  flattenDecl []       _        n = []
  flattenDecl (b ∷ bs) (s , ss) n = flattenOne (family b) (dims (members b)) s n ++ˡ flattenDecl bs ss n

record DeclTrial : Set where
  field
    dname dcolumns : String
    {dΓ}           : Schema
    {dinputs}      : Fields
    danalysis      : Analysis dΓ
    ddecl          : Declaration Family dinputs
    dinput         : List (RawEvent dΓ)
    dθ             : List ℚ

open DeclTrial

LossInputs : Fields
LossInputs = ("a" , num) ∷ ("b" , num) ∷ []

lossGradAt : String → Integrals LossInputs
lossGradAt nm = record
  { pt = nominal ; name = nm ; ys = Values ; cells = inOne
  ; integrand =
      "loss" ≔ ite isP (mul (lit (negD 2 0)) s) (mul s s)
    ⨾ "da"   ≔ ite isP (lit (negD 2 0)) (mul (litN 2) s)
    ⨾ "db"   ≔ mul x (ite isP (lit (negD 2 0)) (mul (litN 2) s)) ⨾ done }
  where
    x   = col here
    isP = col (there here)
    a   = col (there (there here))
    b   = col (there (there (there here)))
    s   = add a (mul b x)

declExact : Declaration Family []
declExact = [ exact (bins nominal "signal/pt" ptAxis ∷ bins nominal "signal/njets" nJetsAxis ∷ []) ]

declApart : Declaration Family []
declApart = [ independent [ bins nominal "all/pt" (axis 4 0 200) ] ]

declCov1 : Declaration Family []
declCov1 = [ correlated [ bins nominal "all/pt" (axis 5 0 200) ] ]

declCov2 : Declaration Family []
declCov2 = [ correlated (bins (jes at up) "jet/pt" (axis 4 0 500)
                       ∷ bins (jes at up) "jet/hard" (axis 4 0 500) ∷ []) ]

declMixedCells : Declaration Family []
declMixedCells =
  [ correlated (bins nominal "all/pt" (axis 2 0 200)
              ∷ record { pt = nominal ; name = "all/pt" ; ys = Observable ; cells = inOne
                       ; integrand = "total" ≔ litN 1 ⨾ done }
              ∷ []) ]

declDense : Declaration Family LossInputs
declDense = correlated [ lossGradAt "two" ] ∷ exact [ lossGradAt "one" ] ∷ []

-- Compile-time checks: all 6 declarations pass, mixed-point block is rejected.
_ : checkDeclared demoAnalysis declExact ≡ []
_ = refl
_ : checkDeclared coarseAnalysis declApart ≡ []
_ = refl
_ : checkDeclared coarseAnalysis declCov1 ≡ []
_ = refl
_ : checkDeclared jetAnalysis declCov2 ≡ []
_ = refl
_ : checkDeclared coarseAnalysis declMixedCells ≡ []
_ = refl
_ : checkDeclared fitAnalysis declDense ≡ []
_ = refl
_ : checkDeclared demoAnalysis
      [ correlated (bins {[]} nominal "signal/pt" ptAxis ∷ bins (jes at up) "signal/pt" ptAxis ∷ []) ]
    ≡ mixedPoints 0 ∷ []
_ = refl

declTrials : List DeclTrial
declTrials =
    record { dname = "decl_exact" ; dcolumns = "TOY" ; danalysis = demoAnalysis
           ; ddecl = declExact ; dinput = map raw (events nEvents 2026) ; dθ = [] }
  ∷ record { dname = "decl_apart" ; dcolumns = "JET" ; danalysis = coarseAnalysis
           ; ddecl = declApart ; dinput = jetEvents′ {20} nEvents 511 ; dθ = [] }
  ∷ record { dname = "decl_cov1" ; dcolumns = "JET" ; danalysis = coarseAnalysis
           ; ddecl = declCov1 ; dinput = jetEvents′ {20} nEvents 511 ; dθ = [] }
  ∷ record { dname = "decl_cov2" ; dcolumns = "JET" ; danalysis = jetAnalysis
           ; ddecl = declCov2 ; dinput = jetEvents′ {20} nEvents 511 ; dθ = [] }
  ∷ record { dname = "decl_mixed" ; dcolumns = "JET" ; danalysis = coarseAnalysis
           ; ddecl = declMixedCells ; dinput = jetEvents′ {20} nEvents 511 ; dθ = [] }
  ∷ record { dname = "decl_dense" ; dcolumns = "TOY" ; danalysis = fitAnalysis
           ; ddecl = declDense ; dinput = map raw (events nEvents 2026)
           ; dθ = toℚ (dec 5 1) ∷ toℚ (dec 25 2) ∷ [] }
  ∷ []

declExpected : DeclTrial → List ℚ
declExpected t = flattenDecl D (runStat (statOutput (declared θ D) (approximation ⟦_⟧ᶠ D)) (kept a D) es) (length es)
  where
    a  = danalysis t
    D  = ddecl t
    θ  = inputsRow (dinputs t) (dθ t)
    es = map truncate (dinput t)

declCode : DeclTrial → String
declCode t = emitDeclared ("trial_" ++ dname t) (danalysis t) (ddecl t)

declTable : DeclTrial → String
declTable t =
    cArray "double" (dname t ++ "_want") (map cNum (declExpected t))
 ++ cArray "double" (dname t ++ "_inputs") (map cNum (0ℚ ∷ []) ++ˡ map cNum (dθ t))

declEntry : DeclTrial → String
declEntry t = "  X(" ++ intersperse ", "
  ( dname t ∷ dcolumns t ∷ show (Decl.Sizes.outs (DeclaredKernel.sizes (danalysis t) (ddecl t))) ∷ []) ++ ") \\"

-- Without an argument, everything but what the specification gives; with the
-- name of a trial, that trial's part of it, in `want_<name>.h`. The expected
-- values take nearly all of the time, so the Makefile runs the trials side by side.
everything : IO {0ℓ} (⊤ {0ℓ})
everything = do
  putStrLn (unlines (map accumulated trials))
  writeFile "_build/rt/trial.mlir" (unlines (map code trials ++ˡ map declCode declTrials))
  writeFile "_build/rt/trials.txt" (unlines (map name trials ++ˡ map dname declTrials))
  writeFile "_build/rt/trial.h"
    ("/* Generated by exe/Trial.agda. */\n"
      ++ unlines (map (λ t → "#include \"want_" ++ name t ++ ".h\"") trials
                  ++ˡ map (λ t → "#include \"want_" ++ dname t ++ ".h\"") declTrials)
      ++ "\n#define TRIALS(X) \\\n" ++ unlines (map entry trials)
      ++ "\n\n#define DECL_TRIALS(X) \\\n" ++ unlines (map declEntry declTrials) ++ "\n")

oneDecl : String → List DeclTrial → IO {0ℓ} (⊤ {0ℓ})
oneDecl n []       = do
  putStrLn ("no trial " ++ n)
  exitFailure
oneDecl n (t ∷ ts) =
  if does (dname t StrP.≟ n)
  then writeFile ("_build/rt/want_" ++ n ++ ".h") (declTable t)
  else oneDecl n ts

one : String → List Trial → IO {0ℓ} (⊤ {0ℓ})
one n []       = oneDecl n declTrials
one n (t ∷ ts) =
  if does (name t StrP.≟ n)
  then writeFile ("_build/rt/want_" ++ n ++ ".h") (table t)
  else one n ts

dispatch : List String → IO {0ℓ} (⊤ {0ℓ})
dispatch []      = everything
dispatch (n ∷ _) = one n trials

main : Main
main = run (getArgs >>= dispatch)

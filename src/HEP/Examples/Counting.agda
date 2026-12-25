{-# OPTIONS --without-K --safe #-}

-- One experiment, from a model to an inference (stage L1 of `docs/Model.md`): a
-- signal, a background, one systematic, and a histogram of four bins. It is
-- built from the theorems of `HEP.Stats`, over any `Measures` and `Processes`;
-- `qbs` has both (`HEP.QBS.Instance`).
--
-- The goal: from simulation, build a likelihood, and use it with the observed
-- data to infer the parameters `θ`. What we assume of the world:
--
--   θ ──nature──▶ M Row ──analysis──▶ M Bin, the yields ν(θ) ──Poisson──▶ counts
--
-- `M X` is a measure on `X`; its total is an expected number of events. `ν(θ)`
-- integrates over all that can happen in an event, detector included, so we
-- cannot compute it. In practice, then:
--
--   simulation ──DSL──▶ ν at a few points ──interpolate──▶ ν̂(θ) ──▶ L̂(θ ; data)
--   L̂ and the observed data ──inference──▶ a statement about θ
--
-- PROVED
--   * `describes`: the varied analysis, on nominal simulation, has the yields of
--     the nominal analysis on nature with its energy scale shifted.
--   * `likelihood`: `L₀`, from the yields of the four runs, is the density of the
--     data, given (a) and (d). `likelihood-at-points`: given (a′) and (d), at the
--     shifts that were run and for any signal strength.
--   * `unbiased`, `total-unbiased`: runs of the DSL are unbiased for the yields
--     in `L₀`. That does not make the likelihood unbiased: it is not linear in them.
--
-- ASSUMED, or approximated, by name
--   (a)  `Interpolates`, for each process: between the points that are run, the
--        chosen rule `I` gives the true yields.
--   (a′) `AtPoints`: at those points, `I` returns what it is given. This is a
--        property of `I`, not of nature.
--   (b)  `estimate`: sums over finite samples stand for the yields. A sum may be
--        negative, and then it is no yield: `NonNegative` excludes that.
--   (c)  The model: `signal`, `background`, `detector`, `calibrate` and
--        `calibrationRate` are nature's, and a sample `Represents` its process.
--   (d)  `Finite`: nature expects finitely many events, and so does each bin.
--
-- The dependence on the signal strength is exact, and is not in this list.
--
-- One simplification: the parameters are a plain set here. A prior on real
-- parameters needs `qbs`, and a likelihood that is measurable in `θ`.
module HEP.Examples.Counting where

open import Algebra.Bundles using (CommutativeSemiring)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Fin.Base using (Fin; zero; suc; toℕ; remQuot)
open import Data.Integer.Base using (1ℤ)
open import Data.List.Base as List using (List; []; _∷_; concatMap; head; length; mapMaybe)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′) renaming (_>>=_ to _>>=ᵐ_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; NonNegative)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import HEP.Category.Fold using (sumw)
open import HEP.DSL.Analysis using (Analysis; Expr; #_; litN; guard; hist1D)
open import HEP.DSL.Notation using (_∧_; _≥_)
open import HEP.DSL.Types
open import HEP.DSL.Point as Point using (Point; _at_)
open import HEP.Backend.FillsOnce using (fillsOnceAt)
open import HEP.Examples.Toy using (Toy; jes; ptScaled)
open import HEP.Semantics.Dependence using (fillsAt)
open import HEP.Semantics.Expr using (evalExpr)
open import HEP.Semantics.Meaning using (meaning; meaning-keep; meaning-leaf)
open import HEP.Semantics.Meaning.Lands using (landing; fillWeight; within)
open import HEP.Semantics.Output using (Record; filled; fills; fillAxis; value; fillWgt; binOf)
open import HEP.Semantics.Specification using (binContent)
open import HEP.Stats.Measures using (Measures)
import HEP.Stats.Estimate as Estimate
import HEP.Stats.Fit as Fit
import HEP.Stats.Histogram as Histogram
open import HEP.Stats.Interpolation using (module Runs)
import HEP.Stats.Likelihood as Likelihoods
open import HEP.Stats.Poisson using (Processes; module Poisson)

------------------------------------------------------------------------
-- 1. The parameters
------------------------------------------------------------------------

-- `strength` multiplies the signal. `shift` moves the energy scale: 0 is
-- nominal, and 1 is one standard deviation.
record Θ : Set where
  constructor θ[_,_]
  field
    strength   : ℚ
    shift      : ℚ
    .{{positive}} : NonNegative strength
open Θ

-- What a shift does to an event: `pt` grows by 25% for each unit.
calibrate : ℚ → Row Toy → Row Toy
calibrate α (pt ∷ rest) = pt * (1ℚ + α * toℚ (dec 25 2)) ∷ rest

-- The shifts that are run, as variations of the analysis.
pattern nominal = zero
pattern up      = suc zero

universe : Fin 2 → Point
universe nominal = []
universe up      = jes at 1ℤ

shiftAt : Fin 2 → ℚ
shiftAt nominal = 0ℚ
shiftAt up      = 1ℚ

------------------------------------------------------------------------
-- 2. The analysis, for data and simulation alike
------------------------------------------------------------------------

-- `ptScaled` is `pt`, and `1.25 · pt` when `jes` is shifted.
passes : Expr Toy bool
passes = # "pass_trig" ∧ ptScaled ≥ litN 25

h : String
h = "pt"

-- Four bins, with edges at 25, 50, 75, 100 and 125. The DSL puts what is above
-- the axis in the last bin. An event that fails the selection has no bin.
ptAxis : Axis
ptAxis = axis 4 25 125

analysis : Analysis Toy
analysis = guard passes (hist1D h ptAxis ptScaled)

-- Each event has at most one bin, as the likelihood requires.
once : fillsOnceAt h analysis ≡ true
once = refl

-- The bin of an event, if it is selected, with `pt` at `x`.
binAt : Bool → ℚ → Maybe (Fin 4)
binAt selected x = if selected then within 4 (binOf ptAxis x) else nothing

_ : binAt true (fromℕℚ 60) ≡ just (suc zero)
_ = refl

_ : binAt true (fromℕℚ 300) ≡ just (suc (suc (suc zero)))
_ = refl

private
  fill : Bool → ℚ → List Record
  fill selected x = if selected then filled [] h ptAxis x 1ℚ ∷ [] else []

  meaning-analysis : ∀ u r → meaning u analysis ([] , 1ℚ) r
                             ≡ fill (evalExpr u r passes) (evalExpr u r ptScaled)
  meaning-analysis u r = trans (meaning-keep u passes (hist1D h ptAxis ptScaled) ([] , 1ℚ) r)
    (cong (if evalExpr u r passes then_else []) (meaning-leaf u _ ([] , 1ℚ) r))

lands : ∀ u r → landing u analysis h 4 r ≡ binAt (evalExpr u r passes) (evalExpr u r ptScaled)
lands u r = trans (cong bin₁ (meaning-analysis u r)) (either (evalExpr u r passes))
  where
    bin₁ : List Record → Maybe (Fin 4)
    bin₁ ρs = head (fillsAt h (concatMap (fills u) ρs))
              >>=ᵐ λ f → within 4 (binOf (fillAxis f) (value f))

    either : ∀ b → bin₁ (fill b (evalExpr u r ptScaled)) ≡ binAt b (evalExpr u r ptScaled)
    either true  = refl
    either false = refl

-- There are no scale factors.
unweighted : ∀ u r → fillWeight u analysis h r ≡ 1ℚ
unweighted u r = trans (cong weight₁ (meaning-analysis u r)) (either (evalExpr u r passes))
  where
    weight₁ : List Record → ℚ
    weight₁ ρs = maybe′ fillWgt 1ℚ (head (fillsAt h (concatMap (fills u) ρs)))

    either : ∀ b → weight₁ (fill b (evalExpr u r ptScaled)) ≡ 1ℚ
    either true  = refl
    either false = refl

nonNegative : ∀ u r → NonNegative (fillWeight u analysis h r)
nonNegative u r = subst NonNegative (sym (unweighted u r)) _

-- The variation of the analysis is the shift of the event: at point `s`, an
-- event lands where the shifted event lands nominally.
lands-shifted : ∀ s r → landing (universe s) analysis h 4 r
                        ≡ landing Point.nominal analysis h 4 (calibrate (shiftAt s) r)
lands-shifted s r = trans (lands (universe s) r)
  (trans (cong₂ binAt (selects s r) (scales s r)) (sym (lands Point.nominal (calibrate (shiftAt s) r))))
  where
    selects : ∀ s r → evalExpr (universe s) r passes
                      ≡ evalExpr Point.nominal (calibrate (shiftAt s) r) passes
    selects nominal (pt ∷ rest) =
      cong (λ x → evalExpr Point.nominal (x ∷ rest) passes) (sym (ℚP.*-identityʳ pt))
    selects up      (pt ∷ rest) = refl

    scales : ∀ s r → evalExpr (universe s) r ptScaled
                     ≡ evalExpr Point.nominal (calibrate (shiftAt s) r) ptScaled
    scales nominal (pt ∷ rest) = sym (ℚP.*-identityʳ pt)
    scales up      (pt ∷ rest) = refl

------------------------------------------------------------------------
-- The experiment
------------------------------------------------------------------------

module Experiment
  {ℓ} (𝕄 : Measures ℓ) (ℙ : Processes 𝕄) (open Measures 𝕄) (open Processes ℙ)

  ----------------------------------------------------------------------
  -- 3. Nature
  ----------------------------------------------------------------------

  -- What happens in an event, never observed.
  (Z : Set)
  (signal background : M Z)
  (detector : Z → M (Row Toy))
  -- A calibration measurement that counts events, at a rate that depends on the
  -- shift. This is what a constraint term stands for.
  (calibrationRate : ℚ → W)
  where

  private module N = CommutativeSemiring numbers
  open Estimate 𝕄 using (Represents)
  open Fit 𝕄 ℙ using (L̂; fit; density-at)
  open Histogram 𝕄 ℙ
    using (yields; corrected; Describes; describes-changed; estimates-data; data-counts)
  open Likelihoods 𝕄
  open Poisson 𝕄 ℙ using (counted; count; poisson)
  open Runs 𝕄
  open Interpolation

  pattern sig = zero
  pattern bkg = suc zero

  -- What is recorded of each process, at the nominal shift and at any other.
  produced : Fin 2 → M (Row Toy)
  produced sig = signal >>= detector
  produced bkg = background >>= detector

  recorded : Fin 2 → ℚ → M (Row Toy)
  recorded p α = map (calibrate α) (produced p)

  nature : Θ → M (Row Toy)
  nature θ = constantly ⌜ strength θ ⌝ (recorded sig (shift θ)) ⊕ recorded bkg (shift θ)

  -- What the analysis makes of it: the yields in the four bins.
  yield : Fin 2 → ℚ → M (Fin 4)
  yield p α = yields Point.nominal analysis h 4 (recorded p α)

  ν : Θ → M (Fin 4)
  ν θ = yields Point.nominal analysis h 4 (nature θ)

  -- The strength enters through a sum of two terms, so this is exact.
  strengths : Θ → Fin 2 → W
  strengths θ sig = ⌜ strength θ ⌝
  strengths θ bkg = 1ᵂ

  ν-mixture : Mixture strengths shift yield ν
  ν-mixture = mixture-step {c = strengths} {g = shift} {μ = recorded} {ν = nature} _ λ θ f →
    N.trans (∫-⊕ _ _ f) (N.+-cong
      (N.trans (∫-⊙ _ _ f) (∫-* _ _ f))
      (N.sym (N.trans (N.+-identityʳ _) (N.*-identityˡ _))))

  ----------------------------------------------------------------------
  -- 4. Simulation
  ----------------------------------------------------------------------

  -- Both processes are simulated at the nominal shift, and the analysis is run
  -- on each at both points. These are the yields that the runs estimate.
  run : Fin 2 → Fin 2 → M (Fin 4)
  run p s = yields (universe s) analysis h 4
    (corrected (universe s) analysis h (nonNegative (universe s)) (produced p))

  -- They are nature's, at the shifts that are run.
  describes : ∀ p s → Describes (universe s) analysis h (nonNegative (universe s)) (produced p)
                                Point.nominal analysis h (recorded p (shiftAt s)) 4
  describes p s =
    describes-changed (universe s) analysis h (nonNegative (universe s)) Point.nominal analysis h 4
      (calibrate (shiftAt s)) (unweighted (universe s)) (lands-shifted s) (produced p)

  -- A bin of a histogram of the DSL, on a sample.
  content : Fin 2 → Fin 4 → List (Event Toy) → ℚ
  content s b es = sumw (binContent (universe s) analysis h (toℕ b) es)

  module Simulated
    -- One sample for each process: how many events, and the law of one.
    (size : Fin 2 → ℕ)
    (law  : Fin 2 → M (Event Toy))
    (law-prob   : ∀ p → mass (law p) ≈ 1ᵂ)
    (represents : ∀ p → Represents (size p) (law p) (produced p))
    (finite     : ∀ p s b → Finite (bin (yield p (shiftAt s)) b))
    where

    -- Averaged over samples, the histograms are nature's yields.
    unbiased : ∀ p s b → Expect (draws (size p) (law p)) (content s b) (bin (yield p (shiftAt s)) b)
    unbiased p s b =
      estimates-data analysis h once (universe s) (nonNegative (universe s)) 4 b
        (size p) (law-prob p) (represents p) Point.nominal analysis h (describes p s) (finite p s b)

    -- So are the total yields at `θ`, from two independent samples, if the
    -- interpolation is linear with coefficients `c` that are not negative at `θ`.
    total-unbiased
      : ∀ θ (w : ℚ → Fin 2 → W) (c : Fin 2 → ℚ) (nn : ∀ s → NonNegative (c s))
      → (∀ s → w (shift θ) s ≈ ⌜ c s ⌝ {{nn s}}) → ∀ b
      → Expect (draws (size sig) (law sig) ⊗ draws (size bkg) (law bkg))
          (λ (es , es′) → strength θ * Σℚ (λ s → c s * content s b es)
                          + Σℚ (λ s → c s * content s b es′))
          (apply (mixture strengths shift (λ _ → binwise (linear w))) (results (together run)) θ b)
    total-unbiased θ w c nn same b =
      Expect-cong _ (λ _ → refl)
        (N.+-cong (N.*-congˡ (to-run sig))
                  (N.trans (to-run bkg) (N.sym (N.trans (N.+-identityʳ _) (N.*-identityˡ _)))))
        (Expect-+ (Expect-* (strength θ) (first (prob bkg) (interpolated sig)))
                  (second (prob sig) (interpolated bkg)))
      where
        prob : ∀ p → mass (draws (size p) (law p)) ≈ 1ᵂ
        prob p = mass-draws (size p) (law p) (law-prob p)

        interpolated : ∀ p → Expect (draws (size p) (law p))
          (λ es → Σℚ (λ s → c s * content s b es))
          (Σᵂ (λ s → ⌜ c s ⌝ {{nn s}} *ᵂ bin (yield p (shiftAt s)) b))
        interpolated p = linear-unbiased c nn (λ s → unbiased p s b)

        to-run : ∀ p → Σᵂ (λ s → ⌜ c s ⌝ {{nn s}} *ᵂ bin (yield p (shiftAt s)) b)
                       ≈ Σᵂ (λ s → w (shift θ) s *ᵂ bin (run p s) b)
        to-run p = Σ-cong (λ s → N.*-cong (N.sym (same s)) (N.sym (describes p s (at b))))

  ----------------------------------------------------------------------
  -- 5. Data, and its likelihood
  ----------------------------------------------------------------------

  -- What is observed: the bins of the selected events, and the events of the
  -- calibration. As a list of `⊤` is a number, these are five numbers.
  Counts : Set
  Counts = List (Fin 4) × List ⊤

  -- How data comes about: nature is Poisson, and the analysis selects events.
  observed : Θ → M Counts
  observed θ = map (mapMaybe (landing Point.nominal analysis h 4)) (PPP (nature θ))
             ⊗ PPP (constantly (calibrationRate (shift θ)) (ret tt))

  -- On data, the histogram of the DSL holds the counts.
  data-histogram : ∀ b rs → content nominal b (List.map (mkEvent 1ℚ) rs)
                            ≡ fromℕℚ (count b (mapMaybe (landing Point.nominal analysis h 4) rs))
  data-histogram = data-counts analysis h once Point.nominal (unweighted Point.nominal)

  calibration : Likelihood (λ θ → PPP (constantly (calibrationRate (shift θ)) (ret tt)))
  calibration = reparametrise shift (counted calibrationRate)

  module Inference
    (nature-finite : ∀ θ → Finite (mass (nature θ)))
    -- Between the shifts that are run: any function, for each process.
    (I : Fin 2 → Interpolation ℚ 2 4)
    where

    -- In both processes, with the strengths.
    Î : Interpolation Θ 4 4
    Î = mixture strengths shift I

    -- From any four histograms: the likelihood of the model fitted to them.
    model : (κ : Fin 2 → Fin 2 → M (Fin 4))
          → Likelihood (λ θ → PPP (fitted (together κ) Î θ)
                              ⊗ PPP (constantly (calibrationRate (shift θ)) (ret tt)))
    model κ = fit (together κ) Î ⊠ calibration

    reference₀ : M Counts
    reference₀ = Exp (counting 4) ⊗ Exp (ret tt)

    L₀ : Θ → Counts → W
    L₀ = L (model run)

    -- Written out: a Poisson term for each bin, and one for the calibration.
    L₀-is : ∀ θ js cs → L₀ θ (js , cs)
          ≡ ∏ᵂ (λ b → poisson (apply Î (results (together run)) θ b) (count b js))
            *ᵂ poisson (calibrationRate (shift θ)) (length cs)
    L₀-is θ js cs = refl

    -- `L₀` was not chosen: it is the density of the data, at each `θ` where the
    -- interpolated yields of each process are right.
    density : ∀ θ → (∀ p → Agrees (run p) (I p) (yield p) (shift θ))
            → observed θ ≈ᴹ L₀ θ ⊙ reference₀
    density θ right = is-density (histogram-at ⊠ reparametrise (λ _ → θ) calibration) tt
      where
        point process : Fin 4 → Fin 2
        process s = proj₁ (remQuot {2} 2 s)
        point   s = proj₂ (remQuot {2} 2 s)

        histogram-at : Likelihood {Θ = ⊤} (λ _ → map (mapMaybe (landing Point.nominal analysis h 4)) (PPP (nature θ)))
        histogram-at = record
          { reference = Exp (counting 4) ; L = λ _ → L̂ (together run) Î θ
          ; is-density = λ _ →
              density-at analysis h (λ s → universe (point s)) (λ s → produced (process s))
                (λ s → nonNegative (universe (point s)))
                analysis h Point.nominal nature nature-finite 4 Î θ
                (mixture-agrees {c = strengths} {g = shift} {I = I} {κ = run} {μ = yield} {ν = ν}
                  ν-mixture θ right) }

    -- At the shifts that were run, and any strength, nothing is assumed about
    -- what happens between them.
    likelihood-at-points
      : (∀ p → AtPoints (I p) shiftAt) → ∀ s a .{{_ : NonNegative a}}
      → observed θ[ a , shiftAt s ] ≈ᴹ L₀ θ[ a , shiftAt s ] ⊙ reference₀
    likelihood-at-points returns s a = density θ[ a , shiftAt s ] (λ p →
      at-points {κ = run p} {I = I p} {ν = yield p} (returns p) (describes p) s)

    -- THE THEOREM. Everywhere, given one assumption for each process.
    likelihood : (∀ p → Interpolates (I p) shiftAt (yield p)) → Likelihood observed
    likelihood right = record
      { reference = reference₀ ; L = L₀
      ; is-density = λ θ → density θ (λ p →
          interpolates {κ = run p} {I = I p} {ν = yield p} (right p) (describes p) (shift θ)) }

    --------------------------------------------------------------------
    -- 6. Inference
    --------------------------------------------------------------------

    -- An answer is any function of the likelihood of the data at hand
    -- (`infer`). One such method weighs a prior by it, up to normalisation.
    posterior₀ : M Θ → Counts → M Θ
    posterior₀ = posterior (model run)

    -- Bayes: the joint measure, read from either side.
    bayes₀ : (∀ p → Interpolates (I p) shiftAt (yield p)) → ∀ (π : M Θ) (F : Θ × Counts → W)
           → ∫ (π >>= λ θ → map (θ ,_) (observed θ)) F
             ≈ ∫ (reference₀ >>= λ d → map (_, d) (posterior₀ π d)) F
    bayes₀ right = bayes (likelihood right)

    -- In practice there are only finite samples, and their histograms take the
    -- place of the yields of the runs. What to do when a bin is negative is open
    -- on the roadmap.
    NonNegativeBins : (Fin 2 → List (Event Toy)) → Set
    NonNegativeBins samples = ∀ p s b → NonNegative (content s b (samples p))

    estimate : ∀ samples → NonNegativeBins samples → Fin 2 → Fin 2 → M (Fin 4)
    estimate samples ok p s = template (λ b → ⌜ content s b (samples p) ⌝ {{ok p s b}})

    -- So a measurement is this. It uses the likelihood of a model, the one fitted
    -- to the samples; (a) to (c) are all that separates that model from nature.
    measurement : ∀ samples → NonNegativeBins samples
                → {Answer : Set} → ((Θ → W) → Answer) → Counts → Answer
    measurement samples ok = infer (model (estimate samples ok))

{-# OPTIONS --without-K #-}

-- A SKETCH: stage L1e of `docs/Model.md`. One counting experiment, from a model
-- to a likelihood, to test whether the big picture fits together. What it takes
-- from measures and Poisson processes is an interface, which `qbs` satisfies
-- (`HEP.QBS.Instance`). It is not part of the build. To check it:
--
--   agda -i src -i test -i sketch sketch/Counting.agda
--
-- The goal: build an approximate likelihood from simulation, and use it with the
-- observed data to infer the parameters `θ`. First, what we assume of the world,
-- which defines the exact likelihood:
--
--   θ ──nature──▶ M Row ──selection──▶ M ⊤, the yield ν(θ) ──Poisson──▶ count n
--
--   L(θ ; n) = e^(−ν(θ)) ν(θ)ⁿ     (up to n!, which has no θ in it)
--
-- `ν(θ)` integrates over all that can happen in an event, detector included, so we
-- cannot compute it. In practice, then:
--
--   simulated events ──DSL──▶ ν at a few θ ──interpolate──▶ ν̂(θ) ──▶ L̂(θ ; n)
--   L̂ and the observed n ──inference──▶ a statement about θ
--
-- `M X` is a measure on `X`: a way to integrate functions on `X`. Its total need
-- not be 1; here it is an expected number of events. A `Row` is the record of one
-- event, the values of its columns. `⊤` has one element, "kept", so a measure on
-- it is a number. The full `L` below has a second factor, from a calibration.
--
-- Read the types. The main theorem, `likelihood`, is proved from part 0 alone:
-- so the interface says enough. The parts:
--
--   0. what we assume of measures and of Poisson processes (L1a, L1c)
--   1. nature: signal and background, a detector, one systematic
--   2. the analysis: which events are kept
--   3. simulation: samples, run through an `Analysis` of the DSL (L1b)
--   4. data, and its likelihood (L1c)
--   5. inference: points, interpolation, an answer (L1d)
--   6. every approximation, by name
--
-- Parts 0 and 3 to 5 are mostly in the library by now: `HEP.Stats` (measures, a
-- finite instance, `unbiased`, likelihoods and Poisson data, interpolation in
-- `HEP.Stats.Fit`) and `HEP.Semantics.Meaning.Integrand`. Part 5 here is still
-- its own, with one bin.
--
-- One simplification: the parameters are a plain set here. A prior on real
-- parameters needs `qbs`, and a likelihood that is measurable in `θ`.
module Counting where

open import Algebra.Bundles using (CommutativeSemiring)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; length; mapMaybe)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; NonNegative)
import Data.Rational.Properties as ℚP
open import Data.Unit.Base using (⊤; tt)
import Relation.Binary.Reasoning.Setoid as SetoidR
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

open import HEP.Category.Fold using (sumw)
open import HEP.Core.Reducer using (sumℚ; module Reduce)
open import HEP.DSL.Analysis
open import HEP.DSL.Types
open import HEP.DSL.Variations using (Universe)
open import HEP.Examples.Toy using (Toy; ptScaled)
open import HEP.Semantics.Expr using (evalExpr)
open import HEP.Semantics.Meaning using (meaning-keep; meaning-leaf)
open import HEP.Semantics.Meaning.Integrand
  using (total; integrand; binΣw; binContent-sum)
open import HEP.Semantics.Output using (filled)
open import HEP.Semantics.Specification using (binContent)
open import HEP.Stats.Measures using (Measures)
import HEP.Stats.Estimate as Estimate
import HEP.Stats.Likelihood as Likelihoods
open import HEP.Stats.Poisson using (Processes; module Poisson)

private variable
  A X Y Z : Set

------------------------------------------------------------------------
-- 0. What we assume
------------------------------------------------------------------------

-- Measures are in the library: the interface `HEP.Stats.Measures`, what follows
-- from it (`HEP.Stats.Estimate`) and a finite instance (`HEP.Stats.Finite`).

-- Poisson processes are a second interface, `Processes` in `HEP.Stats.Poisson`.
-- What holds of likelihoods is in `HEP.Stats.Likelihood`.

------------------------------------------------------------------------
-- The parameters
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

------------------------------------------------------------------------
-- 2. The analysis
------------------------------------------------------------------------

-- One selection, in the DSL. `ptScaled` is `pt`, and `1.25 · pt` in variation 1.
passes : Expr Toy bool
passes = andB (# "pass_trig") (ge ptScaled (litN 25))

-- On data: which events are kept.
keep : Row Toy → Maybe ⊤
keep r = if evalExpr nothing r passes then just tt else nothing

-- On simulation: count them, by weight, in a histogram of one bin.
counting : Analysis Toy
counting = guard passes (hist1D "n" (axis 1 0 1) (litN 0))

count : Universe → List (Event Toy) → ℚ
count u es = sumw (binContent u counting "n" 0 es)

-- The points of parameter space that a run computes.
data Point : Set where
  nominal up : Point

universe : Point → Universe
universe nominal = nothing
universe up      = just 1

shiftAt : Point → ℚ
shiftAt nominal = 0ℚ
shiftAt up      = 1ℚ

indicator : Maybe ⊤ → ℚ
indicator (just _) = 1ℚ
indicator nothing  = 0ℚ

indicator-nn : ∀ m → NonNegative (indicator m)
indicator-nn (just _) = _
indicator-nn nothing  = _

-- A variation of the analysis selects as the nominal one does on a shifted row.
passes-shift : ∀ p r
  → evalExpr (universe p) r passes ≡ evalExpr nothing (calibrate (shiftAt p) r) passes
passes-shift nominal (pt ∷ rest) =
  cong (λ x → evalExpr nothing (x ∷ rest) passes) (sym (ℚP.*-identityʳ pt))
passes-shift up      (pt ∷ rest) = refl

-- One event of weight 1 counts if the shifted row is kept.
integrand-counting : ∀ p r
  → integrand (binΣw "n" 0) (universe p) counting r
    ≡ indicator (keep (calibrate (shiftAt p) r))
integrand-counting p r =
  trans (cong (total (binΣw "n" 0))
          (trans (meaning-keep (universe p) passes _ ([] , 1ℚ) r)
                 (cong₂ (if_then_else [])
                        (passes-shift p r)
                        (meaning-leaf (universe p) _ ([] , 1ℚ) r))))
        (selected (evalExpr nothing (calibrate (shiftAt p) r) passes))
  where
    record′ = filled [] "n" (axis 1 0 1) (evalExpr (universe p) r (litN 0)) 1ℚ

    selected : ∀ b
      → total (binΣw "n" 0) (if b then record′ ∷ [] else [])
        ≡ indicator (if b then just tt else nothing)
    selected true  = ℚP.+-identityʳ _
    selected false = refl

-- The two readings of the analysis agree. A variation in the DSL is the
-- selection of data, on an event from the model shifted to that point. That a run
-- is a sum over events of an integrand holds for every analysis (`run-sum`); what
-- is particular to this one is its integrand, and that its variation is the
-- model's shift.
count-is-a-sum : ∀ p es
  → count (universe p) es
    ≡ total (λ e → weight e * indicator (keep (calibrate (shiftAt p) (row e)))) es
count-is-a-sum p es =
  trans (binContent-sum (universe p) counting "n" 0 es)
        (Reduce.reduce-cong sumℚ
          (λ e → cong (weight e *_) (integrand-counting p (row e))) es)

------------------------------------------------------------------------
-- The experiment
------------------------------------------------------------------------

module Experiment
  {ℓ} (𝕄 : Measures ℓ) (ℙ : Processes 𝕄) (open Measures 𝕄) (open Processes ℙ)

  ----------------------------------------------------------------------
  -- 1. Nature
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
  open Estimate 𝕄 using (Represents; unbiased-bin)
  open Likelihoods 𝕄 using (Likelihood; on-point; reparametrise; _⊠_; is-density)
  open Poisson 𝕄 ℙ
    using (extended; pow; poisson; ∏-pow; poisson-cong)
    renaming (observed to selection)

  data Process : Set where
    sig bkg : Process

  truth : Process → M Z
  truth sig = signal
  truth bkg = background

  recorded : Process → ℚ → M (Row Toy)
  recorded s α = map (calibrate α) (truth s >>= detector)

  -- The model: for each `θ`, a measure on what is recorded.
  nature : Θ → M (Row Toy)
  nature θ = constantly ⌜ strength θ ⌝ (recorded sig (shift θ)) ⊕ recorded bkg (shift θ)

  -- What the analysis makes of it.
  kept : M (Row Toy) → M ⊤
  kept μ = μ >>= λ r → maybe-ret (keep r)

  ν : Θ → M ⊤
  ν θ = kept (nature θ)

  rate : Process → ℚ → W
  rate s α = mass (kept (recorded s α))

  -- The strength enters by finitely many integrals, so this is exact.
  expected : Θ → W
  expected θ = ⌜ strength θ ⌝ *ᵂ rate sig (shift θ) +ᵂ rate bkg (shift θ)

  ν-rate : ∀ θ → mass (ν θ) ≈ expected θ
  ν-rate θ =
    N.trans (∫->>= (nature θ) _ _) (N.trans (∫-⊕ _ _ _) (N.+-cong
      (N.trans (∫-⊙ _ _ _) (N.trans (∫-* _ _ _) (N.*-congˡ (N.sym (∫->>= _ _ _)))))
      (N.sym (∫->>= _ _ _))))

  ----------------------------------------------------------------------
  -- 3. Simulation
  ----------------------------------------------------------------------

  -- One sample for each process, generated at the nominal point. The shift is
  -- varied in each event, by the analysis.
  module Simulated
    (size : Process → ℕ)
    (law  : Process → M (Event Toy))
    (law-prob   : ∀ s → mass (law s) ≈ 1ᵂ)
    (represents : ∀ s → Represents (size s) (law s) (truth s >>= detector))
    where

    -- Runs of the DSL, averaged over samples, give the rates at each point.
    unbiased : ∀ s p → Finite (rate s (shiftAt p))
             → Expect (draws (size s) (law s)) (count (universe p)) (rate s (shiftAt p))
    unbiased s p fin =
      unbiased-bin (universe p) counting "n" 0 (size s) (law-prob s) (represents s)
        (Expect-cong _ (λ r → sym (integrand-counting p r)) N.refl expect-f)
      where
        f : Row Toy → ℚ
        f r = indicator (keep (calibrate (shiftAt p) r))

        nn : ∀ r → NonNegative (f r)
        nn r = indicator-nn (keep (calibrate (shiftAt p) r))

        indicator-mass : ∀ m → ⌜ indicator m ⌝ {{indicator-nn m}} ≈ mass (maybe-ret m)
        indicator-mass (just y) = N.trans ⌜1⌝ (N.sym (∫-ret y _))
        indicator-mass nothing  = N.trans ⌜0⌝ (N.sym (∫-none _))

        integral : ∫ (truth s >>= detector) (λ r → ⌜ f r ⌝ {{nn r}}) ≈ rate s (shiftAt p)
        integral = N.sym (N.trans (∫->>= (recorded s (shiftAt p)) _ _)
          (N.trans (∫-map (calibrate (shiftAt p)) (truth s >>= detector) _)
            (∫-cong (truth s >>= detector)
              (λ r → N.sym (indicator-mass (keep (calibrate (shiftAt p) r)))))))

        expect-f : Expect (truth s >>= detector) f (rate s (shiftAt p))
        expect-f = Expect-cong _ (λ _ → refl) integral
          (Expect-∫ _ f nn (Finite-resp (N.sym integral) fin))

  ----------------------------------------------------------------------
  -- 4. Data, and its likelihood
  ----------------------------------------------------------------------

  -- What is observed: the events kept, and the counts of the calibration. As a
  -- list of `⊤` is a number, these are two numbers.
  Counts : Set
  Counts = List ⊤ × List ⊤

  one : M ⊤
  one = ret tt

  -- How data comes about: nature is Poisson, and the analysis selects events.
  observed : Θ → M Counts
  observed θ = map (mapMaybe keep) (PPP (nature θ))
             ⊗ PPP (constantly (calibrationRate (shift θ)) one)

  L : Θ → Counts → W
  L θ (xs , cs) = poisson (expected θ) (length xs)
               *ᵂ poisson (calibrationRate (shift θ)) (length cs)

  -- The main theorem. `L` was not chosen: it is the density of the data.
  reference : M Counts
  reference = Exp one ⊗ Exp one

  private
    open SetoidR N.setoid

    mass-one : ∀ c → mass (constantly c one) ≈ c
    mass-one c = N.trans (∫-⊙ (λ _ → c) one _) (N.trans (∫-ret tt _) (N.*-identityʳ c))

    -- The library's likelihood of the data, at one `θ`: the selected events and
    -- the calibration, two independent Poisson counts.
    at-θ : ∀ θ → Finite (mass (nature θ)) → Likelihood (λ (_ : ⊤) → observed θ)
    at-θ θ fin = selection keep (λ _ → fin) (on-point (λ _ → ν θ))
      ⊠ extended (on-point (λ _ → constantly (calibrationRate (shift θ)) one))

    -- A count on one point, as a Poisson term.
    term : ∀ {a v} → a ≈ v → (xs : List ⊤) → exp⁻ a *ᵂ ∏ (λ _ → a) xs ≈ poisson v (length xs)
    term q xs = N.trans (N.*-congˡ (∏-pow _ xs)) (poisson-cong q (length xs))

  likelihood : ∀ θ → Finite (mass (nature θ)) → observed θ ≈ᴹ L θ ⊙ reference
  likelihood θ fin f = begin
    ∫ (observed θ) f
      ≈⟨ is-density (at-θ θ fin) tt f ⟩
    ∫ (Likelihoods.L (at-θ θ fin) tt ⊙ reference) f
      ≈⟨ ∫-⊙ _ reference f ⟩
    ∫ reference (λ d → Likelihoods.L (at-θ θ fin) tt d *ᵂ f d)
      ≈⟨ ∫-cong reference (λ (xs , cs) →
           N.*-congʳ (N.*-cong (term (ν-rate θ) xs) (term (mass-one _) cs))) ⟩
    ∫ reference (λ d → L θ d *ᵂ f d)
      ≈⟨ ∫-⊙ (L θ) reference f ⟨
    ∫ (L θ ⊙ reference) f ∎

  ----------------------------------------------------------------------
  -- 5. Inference
  ----------------------------------------------------------------------

  -- An answer is any function of the likelihood of the data at hand.
  infer : {Answer : Set} → ((Θ → W) → Answer) → Counts → Answer
  infer method d = method (λ θ → L θ d)

  -- One such method: weigh a prior by the likelihood (up to normalisation).
  posterior : M Θ → Counts → M Θ
  posterior π d = (λ θ → L θ d) ⊙ π

  -- Bayes: the joint measure, read from either side.
  bayes : ∀ (π : M Θ) → (∀ θ → Finite (mass (nature θ))) → ∀ (F : Θ × Counts → W)
        → ∫ (π >>= λ θ → map (θ ,_) (observed θ)) F
          ≈ ∫ (reference >>= λ d → map (_, d) (posterior π d)) F
  bayes π fin = Likelihoods.bayes 𝕄
    (record { reference = reference ; L = L ; is-density = λ θ → likelihood θ (fin θ) }) π

  -- Between the points that are run: any function at all.
  Interpolation : Set ℓ
  Interpolation = (Point → W) → ℚ → W

  -- The likelihood that is used in practice, from rates at points.
  L-from : Interpolation → (Process → Point → W) → Θ → Counts → W
  L-from I r θ (xs , cs) =
      poisson (⌜ strength θ ⌝ *ᵂ I (r sig) (shift θ) +ᵂ I (r bkg) (shift θ)) (length xs)
   *ᵂ poisson (calibrationRate (shift θ)) (length cs)

  ----------------------------------------------------------------------
  -- 6. Every approximation, by name
  ----------------------------------------------------------------------

  -- (a) The interpolation is the true dependence on the shift.
  Interpolates : Interpolation → Set ℓ
  Interpolates I = ∀ s α → I (λ p → rate s (shiftAt p)) α ≈ rate s α

  L-exact : ∀ I → Interpolates I → ∀ θ d → L-from I (λ s p → rate s (shiftAt p)) θ d ≈ L θ d
  L-exact I exact θ (xs , cs) =
    N.*-congʳ (poisson-cong (N.+-cong (N.*-congˡ (exact sig (shift θ))) (exact bkg (shift θ)))
                            (length xs))

  -- (b) The sums of a finite sample stand for the rates. A sum may be negative,
  -- and then it is no rate: the type of `⌜_⌝` asks for a proof that it is not.
  -- What to do otherwise is left open on the roadmap.
  estimate : (samples : Process → List (Event Toy))
           → (∀ s p → NonNegative (count (universe p) (samples s)))
           → Process → Point → W
  estimate samples ok s p = ⌜ count (universe p) (samples s) ⌝ {{ok s p}}

  -- So a measurement is this. (a) and (b) are all that separates it from `infer`,
  -- beyond a wrong model or detector.
  measurement : Interpolation → (samples : Process → List (Event Toy))
              → (∀ s p → NonNegative (count (universe p) (samples s)))
              → {Answer : Set} → ((Θ → W) → Answer) → Counts → Answer
  measurement I samples ok method d = method (λ θ → L-from I (estimate samples ok) θ d)

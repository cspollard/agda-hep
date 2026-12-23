{-# OPTIONS --without-K #-}

-- A SKETCH, with holes: stage L1e of `docs/Model.md`. One counting experiment,
-- from a model to a likelihood, to test whether the big picture fits together
-- before the rest is proved. It is not part of the build. To check it:
--
--   agda --library-file=libraries -i src -i test -i sketch sketch/Counting.agda
--
--   Θ ──nature──▶ M Row ──analysis──▶ M ⊤ ──Poisson──▶ data ──likelihood──▶ answer
--                   ▲
--                   └── simulation estimates its integrals, through the DSL
--
-- Read the types. A hole `{! !}` is a proof still owed. The main theorem,
-- `likelihood`, is proved from part 0 alone: so the interface says enough. The
-- parts:
--
--   0. what we assume of measures and of Poisson processes (L1a, L1c)
--   1. nature: signal and background, a detector, one systematic
--   2. the analysis: which events are kept
--   3. simulation: samples, run through an `Analysis` of the DSL (L1b)
--   4. data, and its likelihood (L1c)
--   5. inference: points, interpolation, an answer (L1d)
--   6. every approximation, by name
--   7. the finite instance of part 0
--
-- One simplification: the parameters are a plain set here. A prior on real
-- parameters needs `qbs`, and a likelihood that is measurable in `θ`.
module Counting where

open import Algebra.Bundles using (CommutativeRing; CommutativeSemiring)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; length; mapMaybe)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; NonNegative)
import Data.Rational.Properties as ℚP
open import Data.Unit.Base using (⊤; tt)
open import Level using (0ℓ) renaming (suc to lsuc)
import Relation.Binary.Reasoning.Setoid as SetoidR
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans)

import HEP.Category.Bag as Bag
open import HEP.Category.Fold using (sumw)
open import HEP.DSL.Analysis
open import HEP.DSL.Types
open import HEP.DSL.Variations using (Universe)
open import HEP.Examples.Toy using (Toy; ptScaled)
open import HEP.Semantics.Expr using (evalExpr)
open import HEP.Semantics.Specification using (binContent)
import ModelTests as T

private variable
  A X Y Z : Set

------------------------------------------------------------------------
-- 0. What we assume
------------------------------------------------------------------------

-- Measures. Spaces are plain sets: rows, lists and bins are discrete, and in
-- `qbs` every function out of a discrete space is a morphism.
--
-- There are two integrals. `∫` takes a density, with values in `W` (`[0,∞]` in
-- `qbs`), and always exists. `Expect μ f v` takes a rational function of any sign,
-- as weighted samples need, and says that its integral exists and is `v`.
record Measures ℓ : Set (lsuc ℓ) where
  infixr 7 _⊙_
  infixl 6 _⊕_
  infixl 5 _>>=_
  infixr 6 _⊗_
  infix 4 _≈ᴹ_
  field
    numbers : CommutativeSemiring ℓ ℓ

  open CommutativeSemiring numbers public
    using (_≈_) renaming (Carrier to W; _+_ to _+ᵂ_; _*_ to _*ᵂ_; 0# to 0ᵂ; 1# to 1ᵂ)

  field
    M      : Set → Set ℓ
    ∫      : M X → (X → W) → W
    Expect : M X → (X → ℚ) → W → Set ℓ
    Finite : W → Set ℓ
    ⌜_⌝    : (q : ℚ) → .{{NonNegative q}} → W

    ret    : X → M X
    _>>=_  : M X → (X → M Y) → M Y
    _⊙_    : (X → W) → M X → M X                 -- change of density
    _⊕_    : M X → M X → M X                     -- both processes happen
    none   : M X                                 -- nothing happens

  _≈ᴹ_ : M X → M X → Set ℓ
  μ ≈ᴹ ν = ∀ f → ∫ μ f ≈ ∫ ν f

  field
    ∫-cong : ∀ (μ : M X) {f g} → (∀ x → f x ≈ g x) → ∫ μ f ≈ ∫ μ g
    ∫-ret  : ∀ (x : X) f → ∫ (ret x) f ≈ f x
    ∫->>=  : ∀ (μ : M X) (k : X → M Y) f → ∫ (μ >>= k) f ≈ ∫ μ (λ x → ∫ (k x) f)
    ∫-⊙    : ∀ d (μ : M X) f → ∫ (d ⊙ μ) f ≈ ∫ μ (λ x → d x *ᵂ f x)
    ∫-⊕    : ∀ (μ ν : M X) f → ∫ (μ ⊕ ν) f ≈ ∫ μ f +ᵂ ∫ ν f
    ∫-none : ∀ (f : X → W) → ∫ none f ≈ 0ᵂ
    ∫-*    : ∀ (μ : M X) c f → ∫ μ (λ x → c *ᵂ f x) ≈ c *ᵂ ∫ μ f
    ∫-swap : ∀ (μ : M X) (ν : M Y) (f : X → Y → W)
           → ∫ μ (λ x → ∫ ν (f x)) ≈ ∫ ν (λ y → ∫ μ (λ x → f x y))
    -- The laws of `Expect` are left open: filling the holes will say which.

  mass : M X → W
  mass μ = ∫ μ (λ _ → 1ᵂ)

  map : (X → Y) → M X → M Y
  map h μ = μ >>= λ x → ret (h x)

  _⊗_ : M X → M Y → M (X × Y)
  μ ⊗ ν = μ >>= λ x → ν >>= λ y → ret (x , y)

  constantly : W → M X → M X
  constantly c μ = (λ _ → c) ⊙ μ

  -- An event gives at most one `y`.
  maybe-ret : Maybe Y → M Y
  maybe-ret (just y) = ret y
  maybe-ret nothing  = none

  -- `n` independent draws.
  draws : ℕ → M X → M (List X)
  draws zero    P = ret []
  draws (suc n) P = P >>= λ x → draws n P >>= λ xs → ret (x ∷ xs)

  ∏ : (X → W) → List X → W
  ∏ g []       = 1ᵂ
  ∏ g (x ∷ xs) = g x *ᵂ ∏ g xs

  -- `P` is the
  -- law of one generated event. `n` of them represent `μ` if the weighted mean of
  -- every `f` is its integral. This is importance sampling, with the
  -- normalisation (cross section, luminosity) inside the weight.
  Represents : ℕ → M (Event Toy) → M (Row Toy) → Set ℓ
  Represents n P μ =
    ∀ f v → Expect μ f v → Expect P (λ e → fromℕℚ n * (weight e * f (row e))) v

-- Poisson processes, as a second interface: it needs `exp`, which the finite
-- instance does not have.
record Processes {ℓ} (𝕄 : Measures ℓ) : Set (lsuc ℓ) where
  open Measures 𝕄
  field
    exp⁻ : W → W                                 -- `e^(−v)`
    Exp  : M X → M (List X)                      -- `Σₙ μⁿ / n!`

  PPP : M X → M (List X)
  PPP μ = constantly (exp⁻ (mass μ)) (Exp μ)

  field
    exp⁻-cong   : ∀ {a b} → a ≈ b → exp⁻ a ≈ exp⁻ b
    Exp-cong    : ∀ {μ ν : M X} → μ ≈ᴹ ν → Exp μ ≈ᴹ Exp ν
    Exp-density : ∀ g (ρ : M X) → Exp (g ⊙ ρ) ≈ᴹ ∏ g ⊙ Exp ρ                 -- in the `qbs` prototype
    PPP-prob    : ∀ (μ : M X) → Finite (mass μ) → mass (PPP μ) ≈ 1ᵂ           -- in the `qbs` prototype
    -- An analysis of Poisson data gives Poisson data (request 3 to `qbs`). It
    -- must give at most one `y` for each event, which the type `Maybe` says.
    PPP-select  : ∀ (k : X → Maybe Y) (μ : M X) → Finite (mass μ)
                → map (mapMaybe k) (PPP μ) ≈ᴹ PPP (μ >>= λ x → maybe-ret (k x))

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

total : (A → ℚ) → List A → ℚ
total φ []       = 0ℚ
total φ (e ∷ es) = φ e + total φ es

-- The two readings of the analysis agree. A variation in the DSL is the
-- selection of data, on an event from the model shifted to that point. The run
-- is a sum over events of this integrand (L1b: from `meaning`, for every
-- analysis).
count-is-a-sum : ∀ p es
  → count (universe p) es
    ≡ total (λ e → weight e * indicator (keep (calibrate (shiftAt p) (row e)))) es
count-is-a-sum p es = {! !}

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
    unbiased s p fin = {! !}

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

  pow : W → ℕ → W
  pow v zero    = 1ᵂ
  pow v (suc n) = v *ᵂ pow v n

  -- `e^(−v) vⁿ`: a Poisson term, up to `n!`, which has no parameter in it.
  poisson : W → ℕ → W
  poisson v n = exp⁻ v *ᵂ pow v n

  L : Θ → Counts → W
  L θ (xs , cs) = poisson (expected θ) (length xs)
               *ᵂ poisson (calibrationRate (shift θ)) (length cs)

  -- The main theorem. `L` was not chosen: it is the density of the data.
  reference : M Counts
  reference = Exp one ⊗ Exp one

  private
    open SetoidR N.setoid

    -- Every measure on one point is a number.
    on-one : ∀ (μ : M ⊤) → μ ≈ᴹ constantly (mass μ) one
    on-one μ f = begin
      ∫ μ f                          ≈⟨ ∫-cong μ (λ _ → N.sym (N.*-identityʳ _)) ⟩
      ∫ μ (λ _ → f tt *ᵂ 1ᵂ)          ≈⟨ ∫-* μ (f tt) (λ _ → 1ᵂ) ⟩
      f tt *ᵂ mass μ                 ≈⟨ N.*-comm _ _ ⟩
      mass μ *ᵂ f tt                 ≈⟨ ∫-ret tt (λ x → mass μ *ᵂ f x) ⟨
      ∫ one (λ x → mass μ *ᵂ f x)    ≈⟨ ∫-⊙ (λ _ → mass μ) one f ⟨
      ∫ (constantly (mass μ) one) f  ∎

    ∏-pow : ∀ c (xs : List ⊤) → ∏ (λ _ → c) xs ≈ pow c (length xs)
    ∏-pow c []       = N.refl
    ∏-pow c (_ ∷ xs) = N.*-congˡ (∏-pow c xs)

    -- Counting events of a Poisson process: a Poisson term.
    counts : ∀ (μ : M ⊤) v → mass μ ≈ v → PPP μ ≈ᴹ (λ xs → poisson v (length xs)) ⊙ Exp one
    counts μ v p f = begin
      ∫ (PPP μ) f
        ≈⟨ ∫-⊙ _ (Exp μ) f ⟩
      ∫ (Exp μ) (λ xs → exp⁻ (mass μ) *ᵂ f xs)
        ≈⟨ Exp-cong (on-one μ) _ ⟩
      ∫ (Exp (constantly (mass μ) one)) (λ xs → exp⁻ (mass μ) *ᵂ f xs)
        ≈⟨ Exp-density (λ _ → mass μ) one _ ⟩
      ∫ (∏ (λ _ → mass μ) ⊙ Exp one) (λ xs → exp⁻ (mass μ) *ᵂ f xs)
        ≈⟨ ∫-⊙ _ (Exp one) _ ⟩
      ∫ (Exp one) (λ xs → ∏ (λ _ → mass μ) xs *ᵂ (exp⁻ (mass μ) *ᵂ f xs))
        ≈⟨ ∫-cong (Exp one) (λ xs → N.trans
             (N.*-cong (N.trans (∏-pow _ xs) (pow-cong p (length xs))) (N.*-congʳ (exp⁻-cong p)))
             (N.trans (N.sym (N.*-assoc _ _ _)) (N.*-congʳ (N.*-comm _ _)))) ⟩
      ∫ (Exp one) (λ xs → poisson v (length xs) *ᵂ f xs)
        ≈⟨ ∫-⊙ _ (Exp one) f ⟨
      ∫ ((λ xs → poisson v (length xs)) ⊙ Exp one) f ∎
      where
        pow-cong : ∀ {a b} → a ≈ b → ∀ n → pow a n ≈ pow b n
        pow-cong q zero    = N.refl
        pow-cong q (suc n) = N.*-cong q (pow-cong q n)

    ∫-⊗ : ∀ (μ : M X) (ρ : M Y) f → ∫ (μ ⊗ ρ) f ≈ ∫ μ (λ x → ∫ ρ (λ y → f (x , y)))
    ∫-⊗ μ ρ f = N.trans (∫->>= μ _ f) (∫-cong μ (λ x →
      N.trans (∫->>= ρ _ f) (∫-cong ρ (λ y → ∫-ret (x , y) f))))

    -- Independent measurements multiply.
    product : ∀ {μ α : M X} {ρ β : M Y} d e → μ ≈ᴹ d ⊙ α → ρ ≈ᴹ e ⊙ β
            → μ ⊗ ρ ≈ᴹ (λ (x , y) → d x *ᵂ e y) ⊙ (α ⊗ β)
    product {μ = μ} {α} {ρ} {β} d e p q f = begin
      ∫ (μ ⊗ ρ) f
        ≈⟨ ∫-⊗ μ ρ f ⟩
      ∫ μ (λ x → ∫ ρ (λ y → f (x , y)))
        ≈⟨ N.trans (p _) (∫-⊙ d α _) ⟩
      ∫ α (λ x → d x *ᵂ ∫ ρ (λ y → f (x , y)))
        ≈⟨ ∫-cong α (λ x → N.trans (N.*-congˡ (N.trans (q _) (∫-⊙ e β _)))
             (N.trans (N.sym (∫-* β (d x) _)) (∫-cong β (λ y → N.sym (N.*-assoc _ _ _))))) ⟩
      ∫ α (λ x → ∫ β (λ y → (d x *ᵂ e y) *ᵂ f (x , y)))
        ≈⟨ N.trans (∫-⊙ _ (α ⊗ β) f) (∫-⊗ α β _) ⟨
      ∫ ((λ (x , y) → d x *ᵂ e y) ⊙ (α ⊗ β)) f ∎

    mass-one : ∀ c → mass (constantly c one) ≈ c
    mass-one c = N.trans (∫-⊙ (λ _ → c) one _) (N.trans (∫-ret tt _) (N.*-identityʳ c))

  likelihood : ∀ θ → Finite (mass (nature θ)) → observed θ ≈ᴹ L θ ⊙ reference
  likelihood θ fin = product _ _
    (λ f → N.trans (PPP-select keep (nature θ) fin f) (counts (ν θ) (expected θ) (ν-rate θ) f))
    (counts _ (calibrationRate (shift θ)) (mass-one _))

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
  bayes π fin F = {! !}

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
  L-exact I exact θ d = {! !}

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

------------------------------------------------------------------------
-- 7. The finite instance of part 0
------------------------------------------------------------------------

-- Bags of points with rational weights. `ModelTests` has the proofs, so part 0
-- is not empty. The other instance is `qbs`, which also has `Processes`.
finite : Measures 0ℓ
finite = record
  { numbers = CommutativeRing.commutativeSemiring ℚP.+-*-commutativeRing
  ; M       = Bag.M
  ; ∫       = T.∫
  ; Expect  = λ μ f v → T.∫ μ f ≡ v
  ; Finite  = λ _ → ⊤
  ; ⌜_⌝     = λ q → q
  ; ret     = Bag.ret
  ; _>>=_   = Bag._>>=_
  ; _⊙_     = T._⊙_
  ; _⊕_     = _++_
  ; none    = []
  ; ∫-cong  = T.∫-cong
  ; ∫-ret   = λ x f → trans (ℚP.+-identityʳ _) (ℚP.*-identityˡ (f x))
  ; ∫->>=   = T.push-pull
  ; ∫-⊙     = T.∫-⊙
  ; ∫-⊕     = T.∫-++
  ; ∫-none  = λ _ → refl
  ; ∫-*     = T.∫-*
  ; ∫-swap  = {! !}
  }

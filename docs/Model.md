# Simulation-based inference: what it means

**The goal is the likelihood** `L(θ) = p(data | θ)`: how probable the observed data are, for each value of the model's parameters. We cannot compute it, because it integrates over everything in an event that is not observed. We can simulate events. This is simulation-based inference (SBI), and the purpose of this project.

**We approximate it by integrals, and the integrals by finite weighted samples.**

```
target        ∫ f dμ_θ              fixed, and unknown
estimator     Σᵢ wᵢ f(xᵢ)           random, because the sample is
its variance  estimated from the same sample, by Σᵢ (wᵢ f(xᵢ))²
```

With the normalisation in the weights the estimator is unbiased, and it tends to the target as the sample grows. The likelihood built from such estimates then tends to the true one in the limits, and under the conditions, of §3 and §4. The data need not be binned: a histogram is one choice of `f`, with a convenient likelihood.

**Independent events give the structure we use.**

- Every analysis of a sample is a sum over events, `Σᵢ φ(eᵢ)`. That is our choice, and it is what makes samples split, merge and reorder. It also gives the coherence laws: changing the events and then summing is one sum (§2).
- For independent events of the same law, such a sum is what the law of large numbers is about, so it converges and its error can be estimated (§3).
- The event is the unit. What one event gives, such as its jets, may be correlated, and is combined before events are added.

Steps, folds, weights and kernels are the plumbing for this. How sure each claim below is:

- **[proved]** in the library;
- **[checked]** proved in [`ModelTests`](../test/ModelTests.agda), for finite measures with rational weights, or in [`SampleTests`](../test/SampleTests.agda);
- **[qbs]** proved in `qbs`, for s-finite measures;
- **[argued]** a standard fact or a short argument, not formalised here.

## 1. The pipeline

```
nature      Θ ──model──▶ M Z ──detector──▶ M X ──analysis──▶ M Y ──Poisson──▶ P (Bag Y)
simulation  └──── can be sampled only ────┘                                      │ one draw
data                                                                             ▼
inference   Θ × Bag Y ──likelihood──▶ [0,∞)      then      (Θ → [0,∞)) ──▶ answer
```

`Θ` holds the parameters, `Z` what happened in an event (never observed), `X` what is recorded, and `Y` what the analysis keeps: a few variables, the output of a network, a bin. `M` is measures, which are rates and not probabilities.

1. **The model is a family of measures** `μ_θ : M X`. It is an integral over all of `Z`. That is why its density cannot be computed, and why it can be sampled.
2. **An analysis is a step `X → M Y`**, the same for data and simulation. It gives the measure `ν_θ` on `Y`.
3. **Simulation estimates `ν_θ`**, by integration (§§2, 3).
4. **The likelihood is a density** between Poisson processes, and `ν_θ` determines it (§4).
5. **Inference is a function of the likelihood**: maximise it, profile it, or integrate it against a prior (§5).

**There are three main ways to use simulation**, all of them folds over events:

| Method | What the fold computes | What is learned |
|---|---|---|
| Learned ratio | a loss, and its gradient | the density ratio itself, for any `Y` |
| Template fit | the integrals `ν_θ(bin)` | the density on a finite `Y`: a histogram *is* a density **[checked]** (`is-density`) |
| Learned summary | features of each event | a better `Y`, for either of the above |

For the first, let `p = r ⊙ q`, the measure with density `r` against `q`. The loss `∫ s² dq − 2 ∫ s dp` is two integrals that simulation estimates without knowing `r`, and `s = r` minimises it **[checked]** (`loss`). So training a network is this same integration, with the network's weights as further parameters.

## 2. Steps, and folds as families of integrals

A step is a kernel. It pushes measures forward and pulls integrands back:

```
∫ f d(k⁎ μ)  =  ∫ k*f dμ            (k*f) x = ∫ f d(k x)
```

**[proved]** for bags and every reducer (`observe->>=`), **[checked]** (`push-pull`), **[qbs]** (`∫-join`). A cut is a density 0 or 1, a calibration is a change of variables, and a loop over jets is a kernel of mass greater than one. `Analysis` is a presheaf on steps, which is what integrands are.

**One pass computes a family of integrals.** An *output* is a commutative monoid `N` and a function `φ` from what one event keeps to `N`, and a run is the homomorphism from bags of events into `N` with `e ↦ φ(e)` ([`Language.md`](Language.md), “The meaning”). A product of monoids is one too, so `N` may be

- `V`: one integral;
- `B → V`: an integral for each `b`. A histogram is the case of indicators of bins;
- `Θ → V`: an integral for each `θ`, which is *a function of the parameters* **[checked]** (`one-pass`).

Histograms are not special here.

**Events that are independent stay so.** A step applied to `n` independent draws gives `n` independent draws, from the image of their law **[checked]** (`draws-step`). So a calibrated or smeared sample is again a sample.

A fold over the *objects* of one event is part of the integrand, and need not be an integral itself: `leading` is not additive.

## 3. Simulation estimates integrals

A sample is a bag of entries `(w , x)`. If each entry is a draw from `P` with `E_P[w · f x] = ∫ f dμ` for every `f`, which is importance sampling, then sums over the sample are unbiased **[checked]** (`unbiased`, `estimates`), and so is a run of every output of an analysis, for `n · E_P[φ ∘ m]` **[proved]** (`HEP.Stats.Estimate.unbiased-run`), which for `φ` linear in the weight is an integral against `μ` (`unbiased`):

```
E[Σᵢ wᵢ f(xᵢ)] = n · ∫ f dμ          E[Σᵢ φ(eᵢ)] = n · E_P[φ]
```

- **A sample is more than the measure it stands for.** `Σw²` depends on the entries and not only on the measure, so weights are never merged by addition **[checked]** (`same-measure`).
- **`Σy²` estimates the variance of the estimator**, with `y` what one event adds to it, if the number of events is Poisson: the variance is then `∫ y²` **[qbs]** (`campbell-var`), which `Σy²` estimates like any other integral. For a fixed number of events it is too large **[checked]** (`square-of-total`). It is an estimate too, and a poor one from few entries or a few large weights. It covers the size of the simulated sample, and neither systematics nor the fluctuation of the data.
- **Negative weights need no signed measures.** The weight is part of the entry, and `w · f x` is a signed *integrand* **[checked]** (`split`).

**The estimates converge.** If `w · f x` has a finite variance `σ²`, the mean of `n` independent draws is off by `ε` or more with probability at most `σ²/(n ε²)` **[qbs]** (`weak-law-rate`). It is not yet stated for a run of an analysis: `Measures` has no order on its numbers, so it cannot say this.

**Scale factors are importance sampling from the simulated measure to the data measure:**

```
dμ_data/dq  =  dμ_sim/dq  ·  dμ_data/dμ_sim
               generator     scale factors
```

- Weights multiply because densities chain **[checked]** (`⊙-chain`). Applying a scale factor twice gives the wrong measure. Data has none.
- A factor measured in variables `z` corrects the distribution of `z` **[checked]** (`projection`). For other observables it assumes that simulation is right *at fixed* `z`.
- A ratio cannot fill a region that simulation leaves empty.

## 4. The likelihood

In general, a likelihood is the density of a model's data against one reference measure, for each value of the parameters ([`HEP.Stats.Likelihood`](../src/HEP/Stats/Likelihood.agda)). Poisson data ([`HEP.Stats.Poisson`](../src/HEP/Stats/Poisson.agda): unbinned, binned, and a count times a shape) and a fixed number of events with a normalised shape are cases of it.

**Data is a Poisson process**, `PPP μ = e^(−μ(X)) · Σₙ μⁿ / n!` on finite sequences of events. If `ν_θ = g_θ ⊙ ρ` for one reference measure `ρ` on `Y`, then **[proved]** from the interface (`extended`), **[qbs]** (`PPP-likelihood`)

```
PPP ν_θ = L(θ, –) ⊙ Exp ρ          L(θ; y₁ … yₙ) = e^(−ν_θ(Y)) · ∏ᵢ g_θ(yᵢ)          Exp ρ = Σₙ ρⁿ / n!
```

So the extended likelihood is derived, not chosen. For `n` events it is also **[checked]** (`likelihood`). It holds for any `Y`, binned or not.

**What simulation must supply is `ν_θ(Y)` and `g_θ`.** The first is an integral. The second is a density, and *a density at a point is not an integral over a finite sample*. There are several ways to get it from integrals:

| `Y` | `g_θ` | Error beyond that of the integrals |
|---|---|---|
| any | a learned ratio to `ν_{θ₀}`, the minimum of a loss (§1) | the class of functions, and the training |
| continuous | a smoothed sample | the width of the smoothing |
| finite: bins | the histogram | none, for the binned data |

If `ν_θ = Σₛ cₛ(θ) νₛ`, such as signal and background, only the finitely many `gₛ` are needed (§5).

**In the limit** of a large sample, for fixed data and at each `θ` that is simulated, `L̂(θ) → L(θ)` if the estimated `g_θ` converges at the observed `yᵢ` **[argued]**. For bins this follows from the convergence of the yields, since a Poisson term is continuous in its yield. Otherwise the last column must vanish too: more simulation alone is not enough. That the best fit converges needs more, a limit that is uniform in `θ`.

**A lemma: disjoint bins are independent.** If each event gives at most one bin, the likelihood of Poisson data is a product of Poisson terms, one for each bin, up to a factor without `θ` **[proved]** (`observed`, `bins`): the counts are independent. It is useful, and nothing above requires it.

- In general *an event must give at most one `y`*, or the `y`s are not a Poisson process and the formula fails. Several values from one event are one `y`, a tuple. If one event can fill two bins the counts are correlated.
- `fillsOnceAt` finds the safe histograms. For such a histogram the contents on data are the counts, and on simulation they are unbiased for the yields in the likelihood, provided simulation with its scale factors describes the data (`Describes`) **[proved]** (`data-counts`, `estimates-data`).

A poor choice of `Y` makes the likelihood less informative, not wrong: binning is such a choice. An error in `ν_θ` makes it wrong. Independent measurements multiply, so a constraint term is the likelihood of other data that shares some of `θ`.

## 5. Parameters

**Parameters are separate from observed values.** We integrate over events and not over `Θ`. A model is a kernel `Θ → M X`, and everything built from it is a function of `θ`. A measure `π` on `Θ` joins the two, `∫ F d(π ⋉ k) = ∫∫ F(θ,x) dk_θ(x) dπ(θ)` **[checked]** (`joint`), **[qbs]** (`∫-joint`). With `π` a prior this is Bayesian inference. With `π` a point it is the model at that `θ` (`at-a-point`).

**`θ` enters in two places.** In the analysis, as a weight or a shifted value: this is varied in each event, before integration, and the errors are correlated. Or in the sample, such as a generator choice or a mass: each `θ` has its own sample, it is varied after integration, and the errors are independent.

**Variations approximate a function of `θ`.** A run cannot store such a function in general. It does one of two things:

- **Exact, by finitely many integrals**, if `f_θ(x) = Σₛ cₛ(θ) gₛ(x)` **[proved]** (`finite-rank`) for `cₛ ≥ 0`, and **[checked]** for either sign. A signal strength is such a case, and so are amplitudes polynomial in couplings.
- **Approximate, by points.** Compute `ν` at a finite set of points, and extend it with an interpolation `I`. **Any `I` may be used**: the result is the likelihood of the fitted model (`fit`), and that of nature wherever `I` gives the true yields (`exact`). At the points that is so if `I` returns what it is given there; between them it is the named assumption `Interpolates` **[proved]** ([`HEP.Stats.Interpolation`](../src/HEP/Stats/Interpolation.agda), [`HEP.Stats.Fit`](../src/HEP/Stats/Fit.agda)).

  `I` may be applied to each event or to the result, interchangeably, *exactly when it is a homomorphism of results* **[proved]** (`Sums`). For a rule used in each bin, this is also exactly when it may be applied before or after merging bins (`additive⇒merges`, `merges⇒additive`). Linear interpolation passes, and exponential interpolation does not **[checked]** (`power`). The language should make the order explicit.

A point may shift several parameters. At a point that is run, nothing is assumed about how shifts combine. Between points, `I` assumes it. The meaning of an analysis is defined at any point, and the evaluators take a list of points, but by default, and always in a kernel, a run is at nominal and at each shift the analysis mentions, alone.

## 6. Where approximations enter

| Approximation | Where | Controlled by |
|---|---|---|
| The model or detector is wrong | `μ_θ` | parameters with constraints; scale factors |
| Finite simulation | `ν̂` in place of `ν` | its declared distribution ([`Language.md`](Language.md)), such as a Gaussian with its covariance; a likelihood averaged over it |
| Normalising by the sum of generated weights | `ν̂` becomes a ratio of sums | a normalisation known beforehand |
| Points and interpolation | `I`, by the hypothesis `Interpolates` | more points |
| A learned ratio is not the minimum, or a smoothed density is too wide | `g_θ` | the loss, calibration on simulation; the width |
| Asymptotic formulas | the answer | the size of the data |

More simulation does nothing for a wrong model, for the interpolation, or for the asymptotic formulas. The likelihood is not linear in `ν`, so an unbiased `ν̂` does not give an unbiased likelihood, but it can still converge (§4) **[argued]**.

## 7. Two instances

The theory is stated against a small interface with two instances:

| | Finite, in the core | [`qbs`](https://github.com/cspollard/qbs) |
|---|---|---|
| Measures | bags of weighted points | s-finite |
| Numbers | `ℚ`, any sign | `[0,∞]`, signed integrands |
| Logic | constructive | excluded middle, as a parameter |
| Gives | all but `exp`: the likelihood for `n` events | all of it |

Rows hold rational data, so every analysis is measurable with nothing to prove **[qbs]** (`Disc⊣Forget`). `HEP.Stats.Measures` takes every space to be discrete, `Θ` too, so it does not say that a likelihood is measurable in `θ` ([roadmap](roadmap.md)).

## 8. What is built

| Part | What is proved | Where |
|---|---|---|
| Interface | measures, integrals, kernels and densities, with a finite instance and `qbs` | `HEP.Stats.{Measures,Finite}`, `HEP.QBS.Instance` |
| Folds | a run of any output of *any* analysis estimates `n · E_P[φ ∘ m]` without bias, and for `φ` linear in the weight the integral of its integrand | `HEP.Semantics.Run`, `HEP.Semantics.Meaning.Integrand`, `HEP.Stats.Estimate` |
| Uncertainty of the integrals | a declared approximation gives a distribution of them, block by block, which has mass 1 and does not depend on the order of events; a Gaussian on `ℝᵈ` with mean `Σx` and covariance `Σ x⊗x`, not yet joined to it | `HEP.Stats.{Approximation,Blocks}`, `HEP.QBS.Instance.Gaussian` |
| Likelihood | in general; for Poisson data, unbinned and binned; for a shape alone; for histograms of the language | `HEP.Stats.{Likelihood,Poisson,Histogram}` |
| Inference | results at points, any interpolation, and when it is a homomorphism | `HEP.Stats.{Interpolation,Fit}` |
| One example | four bins, a background and one systematic, from model to likelihood, simulated by an analysis | [`HEP.Examples.Counting`](../src/HEP/Examples/Counting.agda) |

The example's likelihood is the density of its data, given exact `ν` at the points and `Interpolates` between them, and its `ν̂` is unbiased. Every approximation it uses is a named hypothesis or function, listed at the top of the module.

**Not yet proved: convergence** (§§3, 4), of a run of any analysis and then of the likelihood. It is on the [roadmap](roadmap.md).

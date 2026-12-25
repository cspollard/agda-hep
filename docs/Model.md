# Simulation-based inference: what it means, and the plan

**The purpose of this project is simulation-based inference (SBI).** We cannot evaluate the density of what a detector records, but we can simulate it. From simulation we construct how to infer parameters from observed data. Steps, folds, weights and kernels are plumbing for that. This document says what the whole pipeline means, so that each part has a place in it.

How sure each claim is:

- **[proved]** in the library;
- **[checked]** proved in [`ModelTests`](../test/ModelTests.agda), for finite measures with rational weights;
- **[qbs]** proved in `qbs`, for s-finite measures;
- **[argued]** a standard fact or a short argument, not formalised here.

## 1. The pipeline

```
nature      Θ ──model──▶ M Z ──detector──▶ M X ──analysis──▶ M Y ──Poisson──▶ P (Bag Y)
simulation  └──── can be sampled only ────┘                                      │ one draw
data                                                                             ▼
inference   Θ × Bag Y ──likelihood──▶ [0,∞)      then      (Θ → [0,∞)) ──▶ answer
```

`Θ` holds the parameters, `Z` what happened in an event (never observed), `X` what is recorded, and `Y` what the analysis keeps: a bin, a few variables, the output of a network. `M` is measures, which are rates and not probabilities.

1. **The model is a family of measures** `μ_θ : M X`. It is an integral over all of `Z`. That is why its density cannot be computed, and why it can be sampled.
2. **An analysis is a step `X → M Y`**, the same for data and simulation. It gives the measure `ν_θ` on `Y`.
3. **Simulation estimates `ν_θ`**, by integration (§§2, 3).
4. **The likelihood is a density** between Poisson processes, and `ν_θ` determines it (§4).
5. **Inference is a function of the likelihood**: maximise it, profile it, or integrate it against a prior (§5).

**There are three ways to use simulation**, all of them folds over events:

| Method | What the fold computes | What is learned |
|---|---|---|
| Template fit | the integrals `ν_θ(bin)` | the density on a finite `Y`: a histogram *is* a density **[checked]** (`is-density`) |
| Learned ratio | a loss, and its gradient | the density ratio itself, for any `Y` |
| Learned summary | features of each event | a better `Y`, for either of the above |

For the second, let `p = r ⊙ q`, the measure with density `r` against `q`. The loss `∫ s² dq − 2 ∫ s dp` is two integrals that simulation estimates without knowing `r`, and `s = r` minimises it **[checked]** (`loss`). So training a network is this same integration, with the network's weights as further parameters.

## 2. Steps, and folds as families of integrals

A step is a kernel. It pushes measures forward and pulls integrands back:

```
∫ f d(k⁎ μ)  =  ∫ k*f dμ            (k*f) x = ∫ f d(k x)
```

**[proved]** for bags and every reducer (`observe->>=`), **[checked]** (`push-pull`), **[qbs]** (`∫-join`). A cut is a density 0 or 1, a calibration is a change of variables, and a loop over jets is a kernel of mass greater than one. `Analysis` is a presheaf on steps, which is what integrands are.

**One pass computes a family of integrals.** Results live in a commutative monoid `N`, and a fold is the homomorphism into it from bags of events. A product of monoids is one too, so `N` may be

- `V`: one integral;
- `B → V`: an integral for each `b`. A histogram is the case of indicators of bins;
- `Θ → V`: an integral for each `θ`, which is *a function of the parameters* **[checked]** (`one-pass`).

Histograms are not special here. They are on the data side (§4).

A fold over the *objects* of one event is part of the integrand, and need not be an integral itself: `leading` is not additive.

## 3. Simulation estimates integrals

A sample is a bag of entries `(w , x)`. If each entry is a draw from `P` with `E_P[w · f x] = ∫ f dμ` for every `f`, which is importance sampling, then sums over the sample are unbiased **[checked]** (`unbiased`, `estimates`), and so is a run of every analysis **[proved]** (`HEP.Stats.Estimate.unbiased`):

```
E[Σᵢ wᵢ f(xᵢ)] = n · ∫ f dμ          E[Σᵢ φ(eᵢ)] = n · E_P[φ]
```

- **A sample is more than the measure it stands for.** `Σw²` depends on the entries and not only on the measure, so weights are never merged by addition **[checked]** (`same-measure`).
- **`Σy²` estimates the variance**, with `y` an event's total in a bin, if the number of events is Poisson **[argued]**. For a fixed number of events it is too large **[checked]** (`square-of-total`).
- **Negative weights need no signed measures.** The weight is part of the entry, and `w · f x` is a signed *integrand* **[checked]** (`split`).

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

So the extended likelihood is derived, not chosen. For `n` events it is also **[checked]** (`likelihood`). Every method of §1 supplies `g_θ`:

- **Binned:** `ρ` counts bins and `g_θ` is the histogram. This is the product of Poisson terms, up to a factor without `θ` **[proved]** (`bins`).
- **Learned:** `ρ = ν_{θ₀}` and `g_θ` is the learned ratio. The yield `ν_θ(Y)` is still an integral.

**An event must give at most one `y`.** If one event can fill two bins, the counts are not independent and neither formula holds. This is where disjoint bins matter. `fillsOnceAt` finds the safe case. For such a histogram the contents on data are the counts, and on simulation they are unbiased for the yields in the likelihood, provided simulation with its scale factors describes the data (`Describes`) **[proved]** (`data-counts`, `estimates-data`).

A poor choice of `Y` makes the likelihood less informative, not wrong. An error in `ν_θ` makes it wrong. Independent measurements multiply, so a constraint term is the likelihood of other data that shares some of `θ`.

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
| Finite simulation | `ν̂` in place of `ν` | its variance; a likelihood term for the sample itself |
| Normalising by the sum of generated weights | `ν̂` becomes a ratio of sums | a normalisation known beforehand |
| Points and interpolation | `I`, by the hypothesis `Interpolates` | more points |
| A learned ratio is not the minimum | `g_θ` | the loss, calibration on simulation |
| Asymptotic formulas | the answer | the size of the data |

The likelihood is not linear in `ν`, so an unbiased `ν̂` does not give an unbiased likelihood **[argued]**.

## 7. Two instances

The theory is stated against a small interface with two instances:

| | Finite, in the core | [`qbs`](qbs-requests.md) |
|---|---|---|
| Measures | bags of weighted points | s-finite |
| Numbers | `ℚ`, any sign | `[0,∞]`, signed integrands |
| Logic | constructive | excluded middle, as a parameter |
| Gives | all but `exp`: the likelihood for `n` events | all of it |

Rows hold rational data, so every analysis is measurable with nothing to prove **[qbs]** (`Disc⊣Forget`).

## 8. Plan

**L1. The pipeline, end to end.** The first stage, and the one to get right. It adds no construct to the DSL and changes no kernel.

| Part | Deliverable | State |
|---|---|---|
| L1a. Interface | measures, integrals, kernels, densities; a finite instance | proved: `HEP.Stats.{Measures,Finite}`; `qbs` is an instance, with its Poisson processes, assuming excluded middle: `HEP.QBS.Instance` |
| L1b. Folds | one run of *any* analysis estimates its integrals, without bias | proved: `HEP.Semantics.Meaning.Integrand`, `HEP.Stats.Estimate` |
| L1c. Likelihood | in general; for Poisson data, unbinned and binned; for a shape alone | proved: `HEP.Stats.{Likelihood,Poisson}`, and `HEP.Stats.Histogram` for histograms of the DSL |
| L1d. Inference | results at points, any interpolation, the homomorphism criterion | proved: `HEP.Stats.{Interpolation,Fit}`, for histograms of the DSL |
| L1e. One example | a histogram of four bins with a background and one systematic, from model to likelihood, simulated through the DSL | proved, from the theorems above: [`HEP.Examples.Counting`](../src/HEP/Examples/Counting.agda) |

- *Done:* the example's likelihood is proved to be the density of its data, given exact `ν` at the points and `Interpolates` between them, and its `ν̂` is proved unbiased. Every approximation it uses is a named hypothesis or a named function, listed at the top of the module.

What follows L1 is in the [roadmap](roadmap.md).

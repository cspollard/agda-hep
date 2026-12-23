# Requests to `qbs`

**Status: ready to send, 2026-12-23; not sent.** What [`agda-hep`](https://github.com/cspollard/agda-hep) needs from [`qbs`](https://github.com/cspollard/qbs), read at `1c89633` (`main`). Each request can be an issue. Names are suggestions.

## The use

Particle physics does *simulation-based inference*. A model with parameters `θ` predicts a rate of events, a measure `μ_θ` on a space `X`. We cannot evaluate its density, but we can simulate it. Data is a Poisson process with intensity `μ_θ`. We want to derive the likelihood of `θ` as a density between two such processes, and to prove what weighted simulated samples estimate.

## What `qbs` has, and suffices

| Needed | Where |
|---|---|
| Models as kernels `Θ ⇒ T X`, their powers, the joint with a prior | `CondIID.{kpow, kpow-iid, jointM, ∫-joint}` |
| Bayes' rule for a given likelihood | `CoinPosterior.{posterior, bayes}` |
| Change of density, push-forward | `SFiniteReweight`, `SFinite.∫ᴹ-map` |
| Countable sums, of measures and of kernels | `SFiniteSum.{sumPre, sumK}` |
| Signed integrands against a positive measure (this covers negative event weights) | `SignedTest`, `SignedExpect`, `SignedFubini` |
| Moments of weighted samples of fixed size, covariances | `IID.IID-moments`, `SgSample`, `RandomVector` |
| Differentiation under the integral | `SignedLimits.deriv-Ex` |
| Discrete spaces, whose maps are all morphisms | `Concrete.DiscQ` |

There is nothing on Poisson distributions or point processes.

## Requests, in order of need

### 1. The Poisson process and its density

**We have a prototype:** [`PoissonProcess.agda`](qbs/PoissonProcess.agda), 200 lines, `--safe`, no postulates, checked against `1c89633`. It uses only what is in `qbs`. Please adopt it, or something better, in the style of the library.

| Name | Statement |
|---|---|
| `ListQ X` | finite sequences, the countable coproduct of the powers `Xⁿ` |
| `ExpM μ` | `Σₙ (1/n!) μⁿ` on `ListQ X`, for any s-finite `μ` |
| `∫-ExpM` | `∫ ∏ᵢ g(xᵢ) d(ExpM μ) ≈ exp (∫ g dμ)` |
| `ExpM-density` | `ExpM (g ⊙ μ) ≈ (∏ g) ⊙ ExpM μ` |
| `ExpM-map` | `ExpM (h⁎ μ) ≈ (ListQ h)⁎ (ExpM μ)` |
| `PPP μ`, `PPP-prob` | `e^{−μ(X)} · ExpM μ`, a probability if `μ(X)` is bounded |
| `PPP-likelihood` | `PPP (g ⊙ ρ) ≈ L ⊙ ExpM ρ`, with `L(x₁ … xₙ) = e^{−∫ g dρ} ∏ᵢ g(xᵢ)` |

Sequences are enough: no quotient by permutations is needed, if statements that depend on it are restricted to symmetric tests.

### 2. The same for kernels

- `ExpM` and `PPP` of a kernel `Θ ⇒ T X`, as kernels `Θ ⇒ T (ListQ X)`. `sumK` and `kpow` look sufficient.
- For a density `g : Θ × X ⇒ WQ`, the likelihood as a morphism `L : Θ × ListQ X ⇒ WQ`, with `PPP-likelihood` at each `θ`.

This makes the likelihood a function of `θ` for fixed data, which is what `posterior` takes.

### 3. Superposition and restriction

- For a symmetric test `f`, `∫ f d(ExpM (μ + ν)) ≈ ∫∫ f (xs ++ ys) d(ExpM μ) d(ExpM ν)`. This needs `_++_` on `ListQ`, and the binomial identity.
- For a decidable part `A` of `X`, the points of `PPP μ` in `A` and those outside `A` are independent Poisson processes.
- So for finitely many disjoint parts, the numbers of points are independent, and each has the **Poisson distribution**, `e^{−l} lⁿ/n!`, with mean and variance `l`.

This gives the usual binned likelihood, and what a selection does to data.

### 4. Moments of sums over the process (Campbell's formulas)

For signed tests `f`, `g`, integrable and square integrable against `μ` of bounded mass, and `P = PPP μ`:

```
E_P[Σᵢ f(xᵢ)]                 ≃ ∫ f dμ
Cov_P(Σᵢ f(xᵢ) , Σᵢ g(xᵢ))    ≃ ∫ f g dμ
```

The second is why a sum of squared weights estimates a variance. With `X = ℝ × Y` and `f(w , y) = w · h(y)`, it covers compound Poisson sums with negative weights. It needs the sum over a `ListQ` as a signed test.

### 5. Rationals among the signed values

An injective ring homomorphism `ℚ → Sg` that respects the order, extending `qC`. Our integrands take rational values. `qC-add` and `qC-mul` do this for positive rationals; zero and signs are missing.

### 6. Later

Useful, and blocking nothing:

- finite measures on `ListQ X` that agree on every `∏ g` agree on symmetric tests;
- a central limit theorem, or a bound on the distance between a Poisson sum and a Gaussian;
- a discrete model for *finitely supported* measures over any commutative ring. `Model.*` asks for a `CompleteSemiring`, which `ℚ` is not. Our own finite rational case would then be an instance, with no classical logic.

## What we can offer

Besides the prototype, [`ModelTests`](../test/ModelTests.agda) has finite rational versions of the unbiasedness of sums over samples, the variance at fixed size, the likelihood for `n` events, and the loss that learns a density ratio.

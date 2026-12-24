# `qbs`: what it gives us, and what we could give back

[`qbs`](https://github.com/cspollard/qbs) supplies s-finite measures and Poisson processes. Of our six requests (their text is in git history, at `3374868`), 1 to 5 are proved and on its `main`, where `deps/qbs` is pinned. The sixth is deferred: symmetric tests from products, a central limit theorem, finitely supported measures over any ring. **We need nothing more for L1.**

## The instance

[`HEP.QBS.Instance`](../src/HEP/QBS/Instance.agda) proves every law of `Measures` and `Processes` for the measures of `qbs`, assuming only excluded middle. `make qbs` checks it; it is not in `HEP.Everything`, since it needs much of `qbs`.

- `M X` is the measures on `Maybe X`, where `nothing` counts for nothing. In `qbs` an empty space has no measure, not even zero.
- `Finite v` is "at most some natural number".
- `Expect μ f v` is that `∫ f⁺`, `∫ f⁻` and `v` are finite, and `∫ f⁺ = ∫ f⁻ + v`. It holds for any measure, not only probabilities.

Not used yet:

- For priors on real parameters: kernels in `θ` and Bayes' rule (`Inference.PoissonLikelihood`).
- For the statistics of finite simulation, after L1: Campbell's formulas (`Continuous.Campbell`), which give the mean and covariance of weighted sums.
- `QBS.Poisson`, one import for all of this. Our modules import the parts, as they were written before it.

## Their questions

From `plans/08-reply.md` in `qbs`:

1. *Morphisms between `ListQ (DiscQ X)` and `DiscQ (List X)`?* We need only the first to the second, and have it (`HEP.QBS.Instance.Lists`). Nothing to do.
2. *`PPP-select` as a theorem of the library?* Yes please. We have proved it for plain sets (`HEP.QBS.Instance.Processes`), by the route they suggest.
3. *Which form of `Finite`?* Theirs, "at most some natural number", fits. There are two forms of the number, `Exp.natE` and `Bounded.nat`, which we had to prove equal (`natE≈nat`).

## Would sit better in `qbs`

In order of use to others:

- **`PPP-select`**, for `k : X ⇒ Y + 1` and any quasi-Borel `X` and `Y`: keeping and relabelling the points of a Poisson process gives a Poisson process. `PPP-filter` is the case that only keeps.
- `natE n ≈ nat n`.
- On cuts, without the hypothesis that both are non-negative: `rc (p + q) ≤ rc p + rc q`, and `rc (q p) ≈ rc q · rc p` for `q ≥ 0` (`HEP.QBS.Instance.Cuts`).
- A family of morphisms `B ⇒ Y` indexed by a plain set, as one morphism from `DiscQ A × B` (`mor₂` in `HEP.QBS.Instance.Discrete`).
- Additivity and monotonicity of `∫ᴹ` beside its other laws, not in `FatouAux` and `SupTest`.
- A zero measure on every space, the empty one included. This would remove our `Maybe`, but changes what a measure is there, so it is theirs to weigh.

## Later

An approximate likelihood for finite simulation (the scaled Poisson, or a Gaussian) needs a bound on its error. That is the deferred central limit theorem, or something weaker. We do not know yet which form we need, so it is not a request.

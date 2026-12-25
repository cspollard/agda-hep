# `qbs`: what it gives us, and what we gave back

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

## Given back

[cspollard/qbs#2](https://github.com/cspollard/qbs/pull/2), merged on 2026-12-24, moved there what we had proved here: selection of a Poisson process (`PPP-selectM`), `natE≈nat`, `rc-⊕-sub`, `rc-⊗ˡ` and `uncurryDisc`. The instance uses them. What stays here is about our own spaces: reading sequences as lists (`HEP.QBS.Instance.Lists`), and `mor₂`, which is `uncurryDisc` for plain sets.

Not offered, for them to weigh:

- Additivity and monotonicity of `∫ᴹ` beside its other laws, not in `FatouAux` and `SupTest`.
- A zero measure on every space, the empty one included. This would remove our `Maybe`, but changes what a measure is there.

`plans/08-reply.md` in `qbs` still asks two questions. Morphisms between `ListQ (DiscQ X)` and `DiscQ (List X)`: we need only the first to the second, and have it. The form of `Finite`: theirs, "at most some natural number", fits.

## Later

An approximate likelihood for finite simulation (the scaled Poisson, or a Gaussian) needs a bound on its error. That is the deferred central limit theorem, or something weaker. We do not know yet which form we need, so it is not a request.

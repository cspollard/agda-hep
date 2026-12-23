# `qbs`: what it gives us, and what we could give back

[`qbs`](https://github.com/cspollard/qbs) supplies s-finite measures and Poisson processes. Of our six requests (their text is in git history, at `3374868`), 1 to 5 are proved on its branch `dev/for-hep`, which is not merged; `deps/qbs` is pinned there at `730049c`. The sixth is deferred: symmetric tests from products, a central limit theorem, finitely supported measures over any ring.

## The instance

[`HEP.QBS.Instance`](../src/HEP/QBS/Instance.agda) proves every law of `Measures` and `Processes` for the measures of `qbs`, assuming only excluded middle. The interface did not have to change. `make qbs` checks it; it is not in `HEP.Everything`, since it needs much of `qbs`.

- `M X` is the measures on `Maybe X`, where `nothing` counts for nothing. In `qbs` an empty space has no measure, not even zero.
- `Finite v` is "at most some natural number".
- `Expect μ f v` is that `∫ f⁺`, `∫ f⁻` and `v` are finite, and `∫ f⁺ = ∫ f⁻ + v`. It holds for any measure, not only probabilities.

Not used yet: kernels in `θ` and Bayes' rule (`Inference.PoissonLikelihood`), and Campbell's formulas (`Continuous.Campbell`), which L2 needs for the statistics of simulation.

## Their questions

From `plans/08-reply.md`, on that branch:

1. *Morphisms between `ListQ (DiscQ X)` and `DiscQ (List X)`?* We need only the first to the second, and have it (`HEP.QBS.Instance.Lists`).
2. *`PPP-select` as a theorem of the library?* We have proved it (`HEP.QBS.Instance.Processes`). It is general, and would sit better in `qbs`.
3. *Which form of `Finite`?* Theirs, "at most some natural number", fits.

## Would sit better in `qbs`

- A zero measure on every space, the empty one included. This would remove our `Maybe`.
- Every function out of `DiscQ` is a morphism, also with a parameter (`mor`, `mor₂`).
- The sum of two measures on one space.
- On cuts: `rc (p + q) ≤ rc p + rc q`, and `rc (q p) ≈ rc q · rc p` for `q ≥ 0` and any `p`.
- Additivity and monotonicity of `∫ᴹ` beside its other laws, not in `FatouAux` and `SupTest`.

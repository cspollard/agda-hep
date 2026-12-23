# `qbs`: what we asked for, what has landed, what is left

[`qbs`](https://github.com/cspollard/qbs) is to be the general instance of our theory: s-finite measures, and Poisson processes. We made six requests against `1c89633` (their text is in git history, at `3374868`). **Requests 1 to 5 are proved on its branch `dev/for-hep`** (read at `730049c`, 2026-12-23: not merged, and not built by us). Its plan is `plans/08-for-hep.md` there.

| Request | In `qbs` |
|---|---|
| 1. The Poisson process and its density | `Continuous/{ListQ, ExpMeasure, PoissonProcess}` |
| 2. The same for kernels; the likelihood as a function of `θ`; Bayes | `Continuous/PoissonKernel`, `Inference/PoissonLikelihood` |
| 3. Superposition, restriction, Poisson counts | `Continuous/Poisson{Split, Restrict, Partition, Super}`, `Inference/PoissonDist` |
| 4. Campbell's formulas, also for weights of either sign | `Continuous/Campbell` |
| 5. Rationals among the signed values | `Continuous/RationalSigned` (`ratℚ`) |
| 6. Later: symmetric tests from products, a central limit theorem, finitely supported measures over any ring | deferred |

## The instance, which is ours to write

`HEP.Stats.Measures` and `Processes` (`HEP.Stats.Poisson`), with `M X` the measures on `DiscQ X`. Expected route for each law of `Processes`:

| Ours | From |
|---|---|
| `exp⁻-0`, `exp⁻-+` | `negExp-zero`; `NegExpAdd.negExp-⊕`, with no bound |
| `Exp-cong`, `Exp-density` | `ExpM-cong`, `ExpM-density` |
| `PPP-prob` | `PPP-prob`, with `Finite` as "at most some natural number" |
| `PPP-select` | `PPP-map` along `X → Y + 1`, `PPP-split`, then forget the second side, by `PPP-prob` |

What may take work:

- **Sequences.** Ours are `DiscQ (List X)`, theirs `ListQ (DiscQ X)`. A morphism each way is needed.
- **`Expect`** is relational, and is to be `Ex` of a rational integrand through `ratℚ`, with a value in `[0,∞]`.
- **Excluded middle** is a parameter of `qbs`, so the instance takes it as one. It uses `--lossy-unification`, so it stays outside the core.

## Their questions

1. *`ℚ` or `ℚᵘ`?* The standard library's `ℚ`, which they have.
2. *Is a partition `X ⇒ Fin k` convenient?* Yes. An analysis gives `X → Maybe (Fin n)` (`landing`), which is one with `k = n + 1`.
3. *Requests 3 or 4 first?* Both are done.

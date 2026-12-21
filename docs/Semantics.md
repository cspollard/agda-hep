# Semantics and equational theory

Code: [`HEP.Semantics`](../src/HEP/Semantics.agda), [`HEP.Semantics.Laws`](../src/HEP/Semantics/Laws.agda), [`HEP.Transform.Rewrite`](../src/HEP/Transform/Rewrite.agda).

## 1. Meaning

The **reference evaluator is the specification.** `⟦ a ⟧ ctx` is the list of fills `a` produces for one event, given a context (row, channel path, weight, active variation).

| Construct | Meaning |
|---|---|
| `empty` | no fills |
| `a ∥ b` | the fills of `a`, then those of `b`, on the same event and context |
| `channel s a` | `a`, with `s` appended to the histogram path |
| `when p a` | `a` if `p` holds, otherwise no fills |
| `branch p a b` | `a` if `p` holds, otherwise `b` |
| `withSF k w a` | `a`, with the weight multiplied by `w` |
| `hist1D n x e` | one fill of `e` on axis `x` with the current weight, tagged with the active variation |

The one expression form that looks at the active variation is `varied v nominal shifted`: it is `shifted` when `v` is active and `nominal` otherwise. It can appear in any cut, weight or observable.

### Variations

An event is evaluated once nominally and once for each variation the analysis mentions (`HEP.DSL.Variations.variations`), with only that variation active:

```agda
evalUnder vs a e = concatMap (λ u → ⟦ a ⟧ (… u)) (nothing ∷ map just vs)
evalEvent a      = evalUnder (variations a) a
```

So every histogram has a complete copy per variation, and a shift in a cut moves events in or out of that copy only. Variations are not combined with each other: there is no universe with two active at once, and the inner `varied u` in the shifted side of `varied v` (with `u ≠ v`) never takes effect. An up/down pair is two ids. `Cutflow` is nominal only.

A stream of events is evaluated event by event. `evalStream-++` says splitting the input splits the output, which is why chunked and tail execution are correct, and `evalMoore-correct` presents the analysis as a single-pass Moore machine.

## 2. Equivalence

`a ≋ b` means that in every context the two fill lists are **permutations** of each other. `≋-observe` turns this into the statement that matters:

```agda
≋-observe : a ≋ b → ∀ vs f es
          → observe f (evalStreamUnder vs a es) ≡ observe f (evalStreamUnder vs b es)
```

`observe f` sums `f` over fills, so every moment of every bin of every histogram, in every variation, is covered. The list `vs` is a parameter because two equivalent analyses need not mention the same variations (removing dead code can drop one); compare them under the original's. Every constructor respects `≋` (`∥-cong`, `when-cong`, …), so a law may be applied anywhere inside an analysis.

**Not preserved:** cutflows (fusing or sharing cuts changes which entries are recorded), and the order of histogram slots in a `Plan` (compare compiled outputs by name).

## 3. Laws

| Group | Laws |
|---|---|
| Commutative monoid | `∥-assoc`, `∥-identityˡ`, `∥-identityʳ`, `∥-comm` |
| Cuts | `when-∥`, `when-when` (fusion), `when-empty`, `when-true`, `when-false`, `branch-when` |
| Channels | `channel-∥`, `channel-empty`, `channel-when`, `channel-withSF` |
| Scale factors | `withSF-∥`, `withSF-when`, `withSF-comm` |
| Variations | `when-varied-same`, `withSF-varied-same`, `evalExpr-nominal` |

All except `∥-comm` preserve even the order of fills.

## 4. Proof-carrying rewrites

A `Rewrite a` is a result, a proof `a ≋ result`, and a trace of laws applied.

- `fuseCuts` turns nested cuts into one conjunction.
- `share` merges sibling analyses under the same channel, cut or scale factor.
- `optimise` is `share` followed by `fuseCuts`.

For example, two separately written fills of channel `sr` with the same selection and weight become one copy of all three, with trace `share channel sr`, `share cut pass_trig`, `share sf 0 2.0` (see [`test/RewriteTests.agda`](../test/RewriteTests.agda)). Expressions are compared syntactically, so `a + b` and `b + a` are not identified. `deadBranchElim` (`HEP.Transform.Optimize`) has its own exact soundness proof.

## 5. Numeric model

Laws and proofs are over exact `ℚ`. Compiled kernels use `f64` with no fast-math flags. A rewrite can change the order in which weights are multiplied or fills are added, so compiled outputs of equivalent analyses agree only up to rounding, and a value very close to a bin edge or a cut threshold can fall on the other side compared with the oracle.

## 6. Open points

- **Variations.** It is not proved that a variation an analysis never mentions fills the same as nominal, or that `share` and `fuseCuts` keep the set of variations.
- **Scale-factor invariant.** `Static` flags nesting the same slot, but there is no theorem connecting that flag to the evaluator.
- **No completeness claim** for the laws: they are sound, not an axiomatisation of `≋`.
- The static report of a rewritten analysis has not been proved equal to the original's.

## 7. Why not the `agda-reals` internal logic (yet)

`agda-reals` has a formula language over regular extensive (and Heyting) categories, with Kripke–Joyal forcing. It is not used here:

- Every predicate in the DSL is a decidable `bool` expression over `ℚ` or `f64`, so Agda's `Bool` and `≡` are enough for all the laws above.
- It would bring categorical structure and universe levels into a small, fast-checking core.

It becomes the right tool when cuts are read over **constructive reals**, where `x ≥ 25` is not decidable and "which side of the cut" is only known locally. That is the natural setting for relating the compiled analysis to a real-valued physics specification, or for IRC-safety statements about cut observables. Because `Expr` is first-order syntax, such a reading can be added as a second `ExprAlg` sending `bool` expressions to formulas, without changing the DSL or the existing proofs.

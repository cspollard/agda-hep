# Domain Physics: Kinematics & IRC Safety

This document covers the Phase 3 physics interfaces designed to integrate with `agda-reals` and `agda-jet`:

- [`HEP.Physics.Kinematics`](../src/HEP/Physics/Kinematics.agda)
- [`HEP.Physics.IRCSafety`](../src/HEP/Physics/IRCSafety.agda)

Both modules remain `--without-K --safe` and dependency-light.

---

## 1. Ring-Parameterized Kinematics (`HEP.Physics.Kinematics`)

`RingOps R` abstracts over the commutative-ring operations (`0#`, `1#`, `_+R_`, `_-R_`, `_*R_`, `negR`), matching a subset of the ordered Heyting fields in [`agda-reals`](https://github.com/cspollard/agda-reals.git).

- **`LVec R`** — Lorentz 4-vector `(energy, px, py, pz)` with Minkowski signature `(+, -, -, -)`.
- Total ring-only operations: `zeroLVec`, `addLVec`, `scaleLVec`, `dotMinkowski`, `mass2`, `pt2`, `invMass2`, and `deltaR2`.
- **`intRing`** — exact `ℤ` instance for `refl`-checked tests in [`test/Tests.agda`](../test/Tests.agda).
- **Other instantiations:**
  - [`HEP.Reals.Kinematics`](../src/HEP/Reals/Kinematics.agda) — generic adapter from `agda-reals`'s `OrderedHeytingField`.
  - [`HEP.Reals.Bishop`](../src/HEP/Reals/Bishop.agda) — concrete Bishop constructive-real `bishopRing` and `ℝ-LVec` kinematics (type-checked; [`test/DeepTests.agda`](../test/DeepTests.agda) asserts nothing about its values).

Neither kinematics nor IRC safety is connected to the analysis DSL or to compiled kernels yet: there are no four-vector columns.

---

## 2. IRC-Safety Certificates (`HEP.Physics.IRCSafety`)

`IRCSafety` defines the adapter seam for [`agda-jet`](https://github.com/cspollard/agda-jet.git) (which proves ε-δ IRC safety for $e^+e^-$ $k_t$, hadron $k_t$, Cambridge/Aachen, and anti-$k_t$ clustering):

- **`IRCRel R`** — abstract `SoftEmit`, `CollinearSplit`, and `_≈jets_` relations.
- **`IRCSafeAlg rel`** — a jet clustering function bundled with `ir-safe` and `c-safe` proofs.
- **`IRCSafeObs rel EqO`** — an observable preserving `_≈jets_`.
- **`composeIRC`** — proves that composing an `IRCSafeAlg` with an `IRCSafeObs` yields an `EndToEndIRC` event observable.
- [`HEP.Jet.Adapter`](../src/HEP/Jet/Adapter.agda) — packages `(collinearSafe × infraredSafe)` pairs matching `agda-jet`'s `Jet.Theorems` shape into `IRCSafeAlg` and `certifiedJetObservable`.
- [`HEP.Jet.FromReals`](../src/HEP/Jet/FromReals.agda) — bridges `agda-reals`'s `OrderedHeytingField` and `IsPseudoOrderedLattice` into `agda-jet`'s `Algebra.OrderedHeytingField` and `HasMin` (`toJetOHF`, `toJetHasMin`).
- [`HEP.Jet.Bishop`](../src/HEP/Jet/Bishop.agda) — concrete instantiation of `agda-jet`'s `EE-Kt-isIRCSafe` (e⁺e⁻ Durham kₜ ε-δ IRC safety) directly over `agda-reals`'s constructive Bishop reals (`--without-K --safe`).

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
- **Two planned instantiations:**
  - `agda-reals` (plus `sqrt`/`log` for `eta`, `phi`, `mass`, `deltaR`) for constructive proofs.
  - `f64` via `agda-MLIR` for compiled SIMD/MLIR kernels.

---

## 2. IRC-Safety Certificates (`HEP.Physics.IRCSafety`)

`IRCSafety` defines the adapter seam for [`agda-jet`](https://github.com/cspollard/agda-jet.git) (which proves ε-δ IRC safety for $e^+e^-$ $k_t$, hadron $k_t$, Cambridge/Aachen, and anti-$k_t$ clustering):

- **`IRCRel R`** — abstract `SoftEmit`, `CollinearSplit`, and `_≈jets_` relations.
- **`IRCSafeAlg rel`** — a jet clustering function bundled with `ir-safe` and `c-safe` proofs.
- **`IRCSafeObs rel EqO`** — an observable preserving `_≈jets_`.
- **`composeIRC`** — proves that composing an `IRCSafeAlg` with an `IRCSafeObs` yields an `EndToEndIRC` event observable.

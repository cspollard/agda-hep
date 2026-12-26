# `agda-hep`

A prototype language for HEP analyses, in Agda (`--without-K --safe`), with a mathematical meaning and proofs, compiled to native kernels through MLIR.

**The purpose is simulation-based inference:** constructing, from simulated events, how to infer the parameters of a model from observed ones. [`Model.md`](docs/Model.md) says what that means, and what is proved of it. **The means is an algebra of analyses:** steps that are combined, composed and moved by operations with laws. The [introduction](docs/Introduction.lagda.md) ([on the web](https://cspollard.github.io/agda-hep/)) follows one event through it.

**Status.** Built: analyses over typed columns and collections (of a maximal size that the user gives), with systematic variations, scale factors, histograms and cutflows. The evaluators, and the kernels in a model of MLIR, are proved to agree with one meaning; the printed MLIR and the compiled code are tested against it. From simulation to a likelihood there is a theory, proved over an interface to measures that [`qbs`](https://github.com/cspollard/qbs) satisfies, and one worked example. An analysis can also declare which integrals it is for and which covariances to keep; the trial kernels (`make trial`) read single-point declarations, while `compile` does not yet. There is no convenient way yet to run a kernel on your own data, and performance is not tuned.

## Documentation

| | |
|---|---|
| [`Model.md`](docs/Model.md) | what simulation-based inference means here |
| [`Introduction.lagda.md`](docs/Introduction.lagda.md) | what an analysis means, following one event (checked by Agda) |
| [`Tutorial.lagda.md`](docs/Tutorial.lagda.md) | from an analysis to a compiled kernel (checked by Agda) |
| [`Language.md`](docs/Language.md) | the reference: constructs, laws, kernels, and how to add to them |
| [`STYLE.md`](docs/STYLE.md) | Agda style, module-size, performance, and verification guidelines |
| [`roadmap.md`](docs/roadmap.md) | the plan |

## Source

| Where | What |
| --- | --- |
| `HEP/DSL` | the language: schemas, expressions, steps, analyses, `do`-notation |
| `HEP/Semantics`, `HEP/Category` | the meaning, the specification, the laws, and the category theory under them |
| `HEP/Backend`, `HEP/Transform` | static report, checks, evaluators, rewrites |
| `HEP/Core`, `HEP/MLIR`, `runtime` | the core of reducers, the lowering to MLIR, the C interface and its test |
| `HEP/Stats`, `HEP/QBS` | estimates and likelihoods over an interface to measures, and its instance from `qbs` |
| `HEP/Examples` | two schemas with analyses, and `Counting`, from a model to a likelihood |
| `HEP/Physics`, `HEP/Reals`, `HEP/Jet` | adapters to `agda-reals` and `agda-jet`, not connected to the language |

## Quick start

Requires Agda 2.7.0.1, with `agda-stdlib` v2.3 and `agda-categories` (tested at `02be9337`) in `~/.agda/libraries`. The other libraries are submodules, pinned to commits of their `main`.

```bash
git clone https://github.com/cspollard/agda-hep.git
cd agda-hep
git submodule update --init

make RAMLIMIT=4G check   # layout, library, tests, tutorial, executables
make rt-test             # compile kernels and compare them with the specification (LLVM/MLIR 23; LLVM_BIN=...)
make trial               # rt-test, and the same for the new lowering on trial (docs/roadmap.md)
make qbs                 # the instance from qbs (slow the first time)
make html                # the documentation site, in ./html (needs pandoc)
```

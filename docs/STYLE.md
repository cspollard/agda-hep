# Style and Engineering Guidelines

Binding rules for people and LLM agents working in `agda-hep`, distilled from this repository and its upstream libraries (`agda-mlir`, `qbs`, `agda-reals`).

---

## 1. Design & Mathematical Discipline

- **Semantics first, syntax second.** Describe every concept in mathematical language first (which set, monoid, homomorphism, kernel, or integral it is), then how it is written or computed. A syntax is a way to write some of these things, never their definition.
- **Universal properties and derived forms first.** Before adding a new generator, leaf, or kernel op, check whether it can be a derived form with laws (`HEP.DSL.Collection`, `HEP.DSL.Fold`, `HEP.DSL.Blocks`). Every new primitive goes through the full pipeline: syntax → `meaning` / specification → laws → core / lowering → agreement proofs → `rt-test` / `trial`.
- **Generic first, instantiate last.** Prove algebra and statistical theorems over abstract interfaces (`Measures`, `Processes`, `CommutativeSemiring`, ordered fields) and instantiate concretely (`HEP.Stats.Finite`, `HEP.QBS.Instance`, `ℚ`) afterwards.
- **Laws and approximations are explicit hypotheses, never postulates.** Every physical or statistical assumption (`Describes`, `Interpolates`, `NonNegativeBins`, `Finite`, `Represents`) is a named hypothesis. Always distinguish what is **proved**, **checked** (finite/rational), and **tested only** (MLIR text, LLVM, IEEE `f64`).
- **Event boundary & statistical rules.** Weights multiply and are never merged by addition (`Σw²`). Within an event, values may be correlated (`φ : Bag(ℚ × Y) → N`); across events, a run is a commutative monoid homomorphism (`run-++`, `run-↭`).

---

## 2. Agda Rules

- **Safety header:** `{-# OPTIONS --without-K --safe #-}` on every library and test module. Only executables (`exe/*.agda`) may omit `--safe`. **Zero `postulate`s, zero `trustMe`, zero `TERMINATING` pragmas, and zero holes (`?`, `{! !}`) in committed code.**
- **No `rewrite` and avoid `with` on large goals.**
  - `rewrite` is `with` plus a `refl` match and normalizes the entire goal—it hangs or exhausts the heap on `sem`, `meaning`, and `ℚ` terms.
  - Instead of `with` inside large proofs or nested `where` blocks, extract a **named helper lemma with an explicit type signature** (e.g., matching on an arbitrary `Bool`, `Way`, or `Maybe`) and use `cong`, `cong₂`, `subst` (with an explicit motive), or equational reasoning (`begin … ∎`).
- **Avoid deeply nested `where` blocks.** A `where` block several levels deep drags the full local context into every conversion check and `with`-abstraction. Give every `where` helper a type signature; if a lemma is more than ~15–20 lines or needs its own case split, promote it to a top-level private helper or a sibling helper module.
- **Eliminate `subst` early.** When a lemma receives an equality `e : x ≡ y` and a `subst P e v`, factor it into a top-level lemma and pattern-match `refl` on `e` immediately rather than pushing `subst` through large terms.
- **Equational reasoning chains.** For more than 2–3 steps of `trans`, use `Relation.Binary.Reasoning.Setoid` or `Relation.Binary.PropositionalEquality.≡-Reasoning` (`begin … ∎`) instead of deeply nested `trans (trans …) (…)` so intermediate terms are visible and checked.
- **Keep `meaning` and heavy definitions `opaque`.** Reason about `meaning` via its equations (`meaning-keep`, `meaning-arr`, `meaning-leaf`, …); never unfold `meaning` inside library proofs (only in small concrete tests via `opaque unfolding meaning`).
- **Explicit implicits under non-injective operations.** Standard library `ℚ` normalizes fractions by computing `gcd` on every `+_`, `*_`, `-_`. Leaving implicits to unification under `ℚ` arithmetic, `sem`, `lookup`, or `concatMap` can stall Agda or exhaust the heap. Pass summands, motives, and predicates explicitly.
- **Imports and reuse.** Search `agda-stdlib` and `agda-categories` before writing generic lemmas. Import explicitly with `using (…)` from `.Base` modules where available; rename clashing imports instead of qualifying everywhere. Keep core directories free of `HEP.MLIR` and submodule imports (`make layout`).
- **No instance arguments in new APIs** unless interfacing with stdlib (`NonNegative` on `ℚ`). Pass evidence explicitly or via decidable `T (…)` proofs that compute on closed terms.

---

## 3. Module Size, Compile Time & Memory Budget

- **Per-module budget:** Every module should type-check in **under 60 seconds** and fit within **`+RTS -M4G -RTS`** (aim for < 2 GB where practical).
- **Split early, not after stalling.** If a proof module exceeds ~400–600 lines or approaches 45 s to check, split it along natural seams:
  - `*Props` / `*Helpers`: small arithmetic, vector, list, and model-operation lemmas;
  - `*Layout` / `*State`: buffer disjointness, bounds, and state invariants;
  - `*Correct`: top-level induction and main theorem.
- **Use `agda-mcp` for interactive proof work** (`agda_load_and_goals`, `agda_hole_action`, `agda_unify_with_hole`, `agda_search_library`) instead of blind full-file rechecks.
- **Never run two Agda processes on the same checkout** (including mixing CLI `agda` with `agda-mcp` at the same time).
- **Diagnosing slow modules:**
  1. Delete the module's `.agdai` under `_build/` before timing (`agda +RTS -M4G -RTS src/…/X.agda`)—Agda 2.7 caches WIP `.agdai` files even with holes, which can mask real check times.
  2. Use `agda --profile=definitions` when checking finishes; if it hangs or hits heap limit, **bisect by stubbing suspect lemmas with `{!!}`** until the slow declaration is isolated.
- **Runtime sharing in executables (`exe/*.agda`):** Agda's `let` is substitution and `case_of_` is inlined; to share computed values at runtime, pass them to a named function or pattern lambda.

---

## 4. Submodules, Docs, and Verification Checklist

- **Never edit `deps/*`** (they are separate repositories) and **never run `find /`** or search from the filesystem root.
- **Documentation hygiene:** Keep docs concise and accurate; put details in module header comments stating what the module proves or provides. Update `docs/roadmap.md` when milestones land and `NEXT.md` for the immediate next step.
- **Tests must be able to fail:** Every new MLIR lowering or check (`Problem`) gets differential coverage in `make rt-test` / `make trial` or `test/CheckTests.agda`. After any `HEP.MLIR` change, check `_build/rt/*.llvm.mlir` for unintended `memref.copy` ops.

### Before Committing
1. Run `make RAMLIMIT=4G check` (must exit 0; includes `layout`, `AllTests`, tutorials, and executables).
2. If `HEP.MLIR` or `runtime/` changed, run `make rt-test` and `make trial` (all lines `ok`, exit 0).
3. If `HEP.QBS` changed, run `make qbs` (exit 0).
4. Grep changed Agda files for `postulate`, `trustMe`, `rewrite`, `TERMINATING`, and holes (`?`, `{!`).
5. Commit cleanly on a branch from `main` (never commit untracked scratch files; merge and push only when asked).

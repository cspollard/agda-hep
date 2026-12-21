# Upgrading `haskell-atlas` to an `agda-categories` DSL → MLIR

This document reviews `haskell-atlas` with an eye toward rebuilding its pure analysis core as an `agda-categories`-based DSL compiled down to performant code (e.g., MLIR), while preserving the algebraic insights that make the Haskell library work well.

> **Historical.** These are the notes that started the project. They describe intentions, not the current code; see [`roadmap.md`](roadmap.md) and the other documents for that.

---

## 1. Repository Architecture at a Glance

`haskell-atlas` separates naturally into three layers:

1. **Systematics, weights & selection**
   - `src/Atlas/Variation.hs` — `VarMap = StrictMap T.Text`, `Vars = Variation VarMap` (a nominal value paired with a keyed map of systematic variations).
   - `src/Atlas/ScaleFactor.hs` — `SF = HashMap T.Text (Product Double)` with `runSF = getProduct . fold`.
   - `src/Atlas/PhysObj.hs` — `PhysObj a = MaybeT (WriterT SF Vars) a`, plus `collapsePO` for commuting lists with `PhysObj`.
   - `src/Atlas/DataMC.hs` — An unfinished type-level stub distinguishing `Data'` from `MC`.
2. **Composable single-pass analysis folds**
   - `src/Atlas/Histogramming.hs` — `Control.Foldl`-based Moore machines (`VarFill`, `VarFills`), profunctor/applicative/monoidal combinators (`prebind` / `(=$<<)`, `(<$=)`, `liftAF`, `physObjH`, `foldedH`, `channel`, `channelWithLabel`, `channelsWithLabels`), and histogram definitions (`hist1DDef`, `hist2DDef`, `prof1DDef`, `nH`, `ptH`, `etaH`, `lvHs`).
3. **I/O, merging, normalization & YODA output**
   - `src/Atlas/Streaming.hs`, `src/Atlas/CrossSections.hs`, `src/Atlas/ProcessInfo.hs`, `src/Atlas/ToYoda.hs`, `app/run-atlas-hadd.hs`, `app/run-atlas-dump.hs`.

**Scope boundary:** Layers 1 and 2 are already close to a categorical IR and are strong candidates for an `agda-categories` DSL compiled to MLIR. Layer 3 (`zlib`, `attoparsec`, regex filtering, CLI parsing, YODA formatting) should remain in a thin host shell.

---

## 2. Core High-Level Insights to Maintain

These are the central design ideas in `haskell-atlas` that should *not* be lost when moving to Agda and MLIR:

1. **Single-pass, composable folds (Moore machines) are the unifying abstraction.**
   Histograms, cutflows, efficiencies, and multi-channel trees should all remain morphisms in one compositional algebra (`prebind`/contramap, applicative fan-out product, and monoidal merging).
2. **Selection, multiplicative weights, and systematic variations are orthogonal effects.**
   The conceptual decomposition in `PhysObj = MaybeT (WriterT SF Vars)` is right. Preserve that separation in the DSL even as the runtime representation changes from nested monad transformers to flat masked/vectorized tensors.
3. **Histogram filling and `hadd` are the same algebra.**
   Both filling a histogram and merging files (`addFiles`) are associative-commutative monoid homomorphisms. Single-pass fusion, chunk-level parallelism, and distributed file merging all follow from the same algebraic law.
4. **`Variation` distinguishes `nominal` from systematic shifts.**
   Do not flatten systematics into an unstructured loop. Keeping the pointed structure (`nominal` + variations) enables nominal sharing and guarantees consistent output schemas across variations.
5. **Named scale factors prevent silent double-counting.**
   The reason `ScaleFactor` is a keyed map rather than a bare `Double` is provenance/idempotence—avoiding silently multiplying the same correction twice (e.g., applying a lepton ID SF twice). When compiling away runtime `HashMap`s, preserve that guarantee statically via typed SF slots or disjoint coproducts rather than reverting to raw floats.
6. **Keep metadata, normalization, and I/O outside the inner loop.**
   Labels, YODA annotations, `ProcessInfo`, cross-section scaling, and serialization belong strictly at the boundary. The compiled kernel should operate purely on dense numerical buffers.
7. **Data vs. MC should be a first-class, static distinction.**
   Separate `Data` from `MC` at the type/category level so MC-only concepts (scale factors, MC weights, systematic variations, cross-section scaling) cannot leak into Data.

---

## 3. What to Upgrade in `agda-categories` → MLIR

### 3.1 `Control.Foldl` (`VarFill` / `VarFills`) → Symmetric Monoidal Category of Moore Machines

In `src/Atlas/Histogramming.hs`, `Foldl` is already used as:
- a **profunctor** (`prebind` / `(=$<<)`, `(<$=)`),
- an **applicative** (`liftAF`, sharing the input stream across multiple folds), and
- a **monoid** when the output is a monoid (`mconcat` in `channelsWithLabels` and `lvHs`).

**Upgrade:**
- Model analyses as morphisms in a symmetric monoidal category / profunctor of Moore machines `(S, s₀ : S, step : S × A → S, extract : S → B)` whose leaves are commutative-monoid-valued reductions (`hist1DFill`, `hist2DFill`, `prof1DFill`).
- **MLIR lowering:** Because the DSL excludes arbitrary recursion and opaque host closures, a complete analysis DAG compiles to a **single fused loop** (`scf.for` / `affine.for`) over columnar (SoA) `memref` buffers. Commutative-monoid bin accumulation enables automatic vectorization and `scf.parallel` chunked reductions.

### 3.2 `VarMap` / `Vars` (`StrictMap T.Text`) → Statically Indexed Families (`V → _`) + Sparse Dependency Graphs

In `src/Atlas/Variation.hs`, `Vars` wraps `StrictMap T.Text`, paying per-event costs for hash-map lookups, `alignWith`, and strict forcing (`force`).

**Upgrade:**
- Represent the variation set as a statically known finite index type `V` (e.g., `Nominal ⊎ Fin n`), making `Vars A` a **pointed product / presheaf on the discrete category `V`**.
- Track which kinematics and cuts depend on which systematic sources (a dependency lattice / pullback–pushforward along `V_sub ↪ V`).
- **Performance win:** Avoid duplicating nominal computations across O(100) unaffected variations (e.g., a jet energy scale shift that does not affect muon `pT`).
- **Proof target:** Prove in Agda that the sparse/factored evaluation graph is extensionally equal to the naive pointwise `V → _` semantics.

### 3.3 `SF` (`HashMap T.Text (Product Double)`) → Static Keyed Monoid / Disjoint Slots

In `src/Atlas/ScaleFactor.hs`, `SF` allocates and merges `HashMap`s per object/event (the commented-out accumulator version in that file reflects the runtime overhead). Furthermore, `HM.union` and `StrictMap`'s `Semigroup` instance are **left-biased**, so duplicate keys silently shadow rather than fail.

**Upgrade:**
- Replace dynamic `T.Text` keys with a statically indexed finite set of SF slots `K` (or disjoint coproducts / graded monoids).
- Duplicate-SF prevention becomes a compile-time proof.
- **MLIR lowering:** Each SF becomes a scalar `f64` register multiplied straight into the event weight before accumulation—zero hash maps in the inner loop.

### 3.4 `PhysObj` (`MaybeT (WriterT SF Vars)`) → Masked/Weighted Semantics

`src/Atlas/PhysObj.hs` highlights two real design tensions:
1. Both `physObjH` (`src/Atlas/Histogramming.hs`) and `collapsePO` (`src/Atlas/PhysObj.hs`) contain `TODO` comments noting that **inefficiency scale factors are dropped** when a value is `Nothing`.
2. `collapsePO` and the commented-out `Crosswalk PhysObj` are awkward largely because `MaybeT (WriterT SF Vars)` must dynamically align `VarMap`s when commuting with `[]`.

**Upgrade:**
- With a fixed finite `V`, `Vars` commutes trivially with lists/vectors (`V → List A`), eliminating `Align` and `These` entirely.
- Separate selection (boolean predicate/mask), multiplicative weights (commutative monoid / semiring action combined with histogram `+`), and **explicitly model pass vs. fail weights** if inefficiency SFs need to be retained for cutflows/efficiencies.
- **MLIR lowering:** `MaybeT` lowers to `arith.select` / predicated bin increments (branchless and SIMD-friendly).

### 3.5 `Folder` / `Annotated` / `addFiles` / `scaleH` → Static Metadata + Dense Tensor Algebra

Currently:
- Runtime folds carry `Folder (Annotated (Vars Obj))` (text labels, titles, bin definitions, `Map.Strict` paths).
- `src/Atlas/ToYoda.hs` notes `TODO: so much traverse.....` and uses partial `xsecs IM.! dsid proci`.
- `src/Atlas/Streaming.hs` checks dataset compatibility (`i /= i'`) at runtime in `addFiles`.

**Upgrade:**
- Move all labels, annotations, bin edges, channel paths, and variation names into a **compile-time manifest**.
- Lower the runtime state to a dense multi-dimensional tensor (e.g., `memref<V×C×B×M×f64>` for variations × channels × bins × moments `{sumw, sumw2, sumwx, ...}`).
- `addFiles` (`run-atlas-hadd`) and `scaleH` (`Atlas.ToYoda`) become elementwise `linalg.add` and `linalg.mul` with statically checked schema compatibility (matching `dsid`, binning, and variation set).

### 3.6 `Atlas.DataMC` → First-Class Type/Category Distinction

`src/Atlas/DataMC.hs` is currently an unused 12-line stub, which forces `src/Atlas/ToYoda.hs` to special-case `if dsid proci == 0`.

**Upgrade:**
- Encode `Data` vs. `MC` directly in the DSL schema so Data pipelines structurally omit `SF`, MC weights, and systematic variations—both safer and faster.

---

## 4. Mapping Summary

| Current Haskell Abstraction | Categorical / Agda Upgrade | MLIR Lowering |
| --- | --- | --- |
| `Foldl` (`VarFill`, `VarFills`) | SMC / profunctor of Moore machines | Single fused `scf.for` / `affine.for` loop |
| `hist1DFill`, `hist2DFill`, `prof1DFill` | Commutative monoid homomorphisms | Vectorized / `scf.parallel` reductions |
| `Vars = Variation (StrictMap T.Text)` | Pointed family `V → _`, `V = Nominal ⊎ Fin n` + dependency lattice | Static tensor dimension `V` with shared nominal subgraphs |
| `SF = HashMap T.Text (Product Double)` | Disjoint-slot / graded commutative monoid | Scalar `f64` registers |
| `PhysObj = MaybeT (WriterT SF Vars)` | Masked + weighted semantics (with optional fail-weight channel) | `arith.select` / predicated accumulation |
| `Folder (Annotated (Vars Obj))` | Compile-time manifest + dense tensor schema | `memref<V×C×B×M×f64>` |
| `addFiles` / `scaleH` | Schema-indexed monoid op / scalar action | `linalg.add` / `linalg.mul` |
| `DataMC` stub (`if dsid == 0`) | Separate `Data` and `MC` DSL objects/indices | Distinct kernels without runtime branching |

---

## 5. Monadic & Kleisli Interfaces: Ergonomics + Provability + Speed

`haskell-atlas` already has the right split between **monadic/Kleisli** style and **applicative/monoidal** style. Look at `src/Atlas/Histogramming.hs`:

```haskell
prebind :: (Monad m, Profunctor p) => (a -> m b) -> p (m b) c -> p (m a) c
prebind g = lmap (>>= g)

channel :: (Alternative m, Monad m) => (a -> m Bool) -> Foldl (m a) r -> Foldl (m a) r
channel c = prebind (\x -> cut c x >> return x)
```

- **`a -> m b`** is a morphism in the **Kleisli category** `Kl(m)` — the *per-event / per-object* physics pipeline (reconstruct, attach SFs, apply cuts, propagate systematics).
- **`prebind` / `(=$<<)`** is contravariant pullback of folds along `Kl(m)` — formally, a **presheaf** `Kl(m)ᵒᵖ → Set` (or into a category of Moore machines).
- **`liftAF` / `mconcat`** is only **Applicative / Monoidal** — the *cross-event* aggregation (splitting one event into many channels and histograms).

**The key rule for MLIR:** keep that exact split — **monadic/Kleisli inside an event, applicative/monoidal across events.** Avoid an unrestricted Haskell-style `Monad` over arbitrary `Set → Set` functions (which introduces opaque closures, unbounded recursion, and dynamic histogram/key creation).

### 5.1 Graded / Indexed Kleisli Category (Per-Event Physics)

Index the physics monad by static compile-time metadata instead of using runtime `HashMap`s:

```agda
-- Conceptually:
Phys : VarSet → SFSlots → Ty → Set
_⇒_  : Ty → VarSet → SFSlots → Ty → Set
```

- **Composition (`>=>` / `>>=`):** Composing `A →[v₁, k₁] B` and `B →[v₂, k₂] C` produces `A →[v₁ ∪ v₂, k₁ ⊎ k₂] C`.
- **Ergonomics:** Agda supports `do`-notation using whatever `_>>=_` and `_>>_` are in scope, so analysts still write clean linear physics code:
  ```agda
  selectZ = do
    μs ← selectMuons evt
    _  ← require (length μs ≥ 2)
    _  ← applyMuonIDSF μs   -- statically consumes slot `muonID`
    m  ← invariantMass μs
    _  ← require (60 ≤ m ≤ 120)
    return m
  ```
- **Provable correctness:** Double-counting a scale factor fails to typecheck because `k₁ ⊎ k₂` enforces disjointness. Monad laws and commutativity of independent SF applications are provable directly in `agda-categories`.
- **Performance:** The grades directly drive MLIR lowering — `v` controls systematic sharing (skipping unaffected variations), and `k` compiles to flat `f64` scalar registers.

### 5.2 Kleisli Category Over DSL Types (Not Arbitrary `Set`)

Make the monad/Kleisli category internal to the **deep-embedded expression language** (scalars, 4-vectors, bounded arrays of physics objects), not arbitrary Agda functions:
- Every Kleisli arrow `A → M B` is **inspectable syntax** rather than an opaque closure.
- Authors retain `do`-notation, `>=>`, `cut`, and `channel`.
- Lowering targets branchless MLIR (`arith`, `scf`, `memref`) without defunctionalizing arbitrary closures.

### 5.3 Presheaf / Pullback Bridge (`prebind`)

Use `prebind` (`=$<<`) to bridge the two layers:
- **Vertical (within one event/channel):** Graded Kleisli category `Kl(M)` (`do`-notation, `>=>`, `channel`).
- **Horizontal (across channels/histograms):** Symmetric monoidal category of `Fold`s (`&&&`, `mconcat`, `channelsWithLabels`).
- **Bridge law:** Functoriality of `prebind` is directly the loop-fusion law:
  ```
  prebind (f >=> g) h  ≡  prebind f (prebind g h)
  ```

### 5.4 Note on Transformer Order & Inefficiency SFs

In `src/Atlas/PhysObj.hs`, the existing definition is:

```haskell
newtype PhysObj a = PhysObj { unPO :: MaybeT (WriterT SF Vars) a }
-- runPhysObj :: PhysObj a -> Vars (Maybe a, SF)
```

That transformer order **already preserves the `SF` on `Nothing`**; it is only `physObjH` (`src/Atlas/Histogramming.hs`) and `collapsePO` (`src/Atlas/PhysObj.hs`) that discard it. Keeping that order (or modeling pass vs. fail weights explicitly in the graded effect) gives short-circuiting `do`-notation for cuts, explicit inefficiency SF accounting, and direct lowering to `arith.select` / predicated accumulation in MLIR.

| Layer | Best Interface | Why |
| --- | --- | --- |
| Per-event / per-object physics | **Graded Kleisli category** with Agda `do`-notation (over DSL types) | Ergonomic linear code, static SF deduplication, static variation tracking, direct MLIR lowering |
| Cuts & histogram routing | **`prebind` pullback** (presheaf on `Kl(M)`) | Same `=$<<` / `channel` API as `haskell-atlas`; functoriality gives verified loop fusion |
| Multi-channel / multi-histogram aggregation | **Applicative / Symmetric Monoidal category** (`&&&`, `mconcat`) | Guarantees static output tensor shapes, single-pass fusion, and parallel reductions |

---

## 6. Introspection vs. Provability: `Applicative`, `Selective`, and `Monad`

In general, `Monad` is strictly more opaque than `Applicative` because `>>= : M A → (A → M B) → M B` lets the *shape* of the next computation depend on a runtime value of type `A`, and in a shallow embedding `A → M B` is an opaque function that cannot be inspected without running it.

In a **deep-embedded** Agda DSL, however, it is crucial to separate **runtime value dependence** from **opacity**. The real boundary is **fixed/bounded structure** vs. **unbounded data-dependent structure**:

| Layer / Abstraction | Value-dependent? | Statically introspectable? | MLIR lowering |
| --- | --- | --- | --- |
| **`Applicative` / SMC** (`<*>`, `&&&`, `mconcat`) | No | **Exact** | Flat fused loops & dense tensors |
| **`Selective`** (`select`, `branch`, `ifS`, `whenS`) | Yes (finite branching / short-circuiting) | **Exact branch structure / static upper bound on taken effects** | `scf.if` (skip expensive work) or `arith.select` (branchless SIMD) |
| **Graded / deep-embedded `Monad`** (over DSL types) | Yes (data flow + bounded branches) | **Static upper bound** (via grades & inspectable AST) | `arith` / `scf` / bounded `scf.for` |
| **Shallow / unrestricted `Monad`** (opaque host closures, dynamic keys) | Yes (structure itself) | **No** | Cannot compile directly to static MLIR kernels |

### 6.1 Which User Operations Fit Where?

| Category | Example HEP / `haskell-atlas` Operations | What Is Provable / Introspectable |
| --- | --- | --- |
| **`Applicative` / SMC** | Histogram & channel declarations (`ptH`, `etaH`, `lvHs`, `channelsWithLabels`), fan-out (`liftAF`), systematic index set `V`, `addFiles` / `scaleH` tensor shapes | Exact output schema, exact variation set, exact SF slots, exact loop fusion |
| **`Selective`** | Trigger & preselection cuts (`whenS`), short-circuiting cut chains (`<&&>`, `<||>`), conditional SF application (`if isBarrel then sfBarrel else sfEndcap`), skipping expensive object reconstruction/tagging on failing events | All reachable branches, histograms, variations, and SF slots are statically visible; per-path SF disjointness is checkable |
| **Graded / deep-embedded `Monad`** | Sequential data-dependent kinematics (`mll ← invariantMass μ₁ μ₂`, calibrated jets feeding into `MET`), object selection returning derived values for later steps | Static upper bound on variation dependencies `v` and SF slots `k`; sound fusion and sharing proofs |
| **Unrestricted `Monad` (avoid in core DSL)** | Dynamic histogram names (`"jet_" ++ show (length jets)`), arbitrary host callbacks inside `>>=`, unbounded recursion | None without runtime checks; keep outside the compiled kernel |

**Key shift across the boundary:** `Applicative` gives *exact* static knowledge by direct graph introspection. Moving into `Selective` or a graded/deep-embedded `Monad` turns exact effect knowledge into a **sound over-approximation** (e.g., union of variations/SFs across branches), while preserving all key correctness invariants (no double-counted SFs, sound nominal sharing, schema-safe `hadd`).

### 6.2 Categorical Semantics of `Selective` Functors (and Why They Fit Here)

A **Selective applicative functor** (Mokhov, Mitchell & Peyton Jones, *ICFP 2019*) sits strictly between `Applicative` and `Monad`, adding a single primitive:

```agda
select : F (A ⊎ B) → F (A → B) → F B
```

From `select`, you immediately get conditional control flow without `Monad`:

```agda
branch : F (A ⊎ B) → F (A → C) → F (B → C) → F C
ifS    : F Bool → F A → F A → F A
whenS  : F Bool → F ⊤ → F ⊤
```

**Categorical semantics:**
- In the `Arrow` correspondence over a cartesian closed category, `Applicative` corresponds to `Arrow` (products `×`), **`Selective` corresponds to `ArrowChoice` (products + coproducts `+`)**, and `Monad` corresponds to `ArrowApply` (exponentials `⇒`).
- `select` captures **static branching over coproducts** (`A ⊎ B`) paired with an `Applicative` (lax monoidal) product structure (`<*>`), subject to coherence laws (identity, distributivity over `select`, associativity, and optionally rigidity: `f <*> g ≡ select (inj₁ <$> f) (flip ($) <$> g)`).
- Crucially, unlike `>>=`, `select` **never introduces an opaque host function `A → F B`**. Both the `A` and `B` branches are *already present* in the `F`-structure before runtime values are known.
- The **free `Selective` functor** behaves like a statically inspectable decision DAG / branching effect tree:
  - A **static/over-approximating interpretation** (a `Selective`-preserving homomorphism into `Const M` for any monoid `M`, such as `(VarSet, ∪)` or `(SFSlots, ⊎)`) collects the union of all reachable variations, SF slots, and histogram bins without executing any event.
  - A **dynamic/conditional interpretation** inspects the runtime `A ⊎ B` tag and executes *only* the chosen branch (e.g., skipping heavy computations on events that fail a trigger).
- **Non-rigid vs. rigid `Selective`:**
  - *Non-rigid* `Selective` allows **true short-circuiting** (crucial for skipping expensive reconstruction/tagging when a preselection cut fails) and lowers directly to `scf.if`.
  - *Rigid* `Selective` (where `<*>` is recovered from `select`) is equivalent in static structure to evaluating both branches and selecting the result, lowering naturally to branchless `arith.select` for SIMD vectorization.

**Concrete uses in `haskell-atlas` → MLIR:**
1. **`cut`, `channel`, `channelWithLabel`, `channelsWithLabels` (`src/Atlas/Histogramming.hs`):** Currently typed with `(Alternative m, Monad m) =>`, even though a channel cut does not need arbitrary monadic binding—it just tests a boolean predicate and either skips or runs the downstream fold. Replacing `Monad` with `Selective` preserves full static visibility into every reachable histogram, variation, and SF slot across all channels while enabling both `scf.if` (skipping expensive channels) and `arith.select` (branchless SIMD cuts).
2. **Conditional scale factors (standard in ATLAS analyses):** Applying a barrel vs. endcap lepton SF, a trigger SF only when the trigger fires, or a *b*-tagging SF only on tagged jets fits `ifS` / `branch` directly—letting the compiler statically check SF-slot disjointness on every path while skipping unused branches at runtime.
3. **Where `Selective` is *not* needed:** `ptH`, `etaH`, `lvHs`, `nH`, `liftAF`, `addFiles`, and `scaleH` are purely `Applicative` / monoidal. Genuine value-passing physics pipelines (e.g., `μs ← selectMuons evt; mll ← invariantMass μs`) still belong in the graded/deep-embedded `Monad` (or plain expression composition via `lmap` / `<$=`).

---

## 7. Compiler Correctness Properties Worth Proving in Agda

Using `agda-categories`, the compiler passes themselves can be structured as structure-preserving functors with machine-checked laws:

- **Fusion / functoriality:** Composing `channel`/`prebind` with `hist1DDef` is equivalent to executing a single fused loop.
- **Associativity & commutativity of reduction:** Parallelizing across event chunks and merging files (`addFiles`) is order-independent (up to floating-point rounding).
- **Soundness of systematic sharing:** Evaluating a sparse/factored variation dependency DAG matches the naive pointwise `V → _` semantics.
- **Schema agreement & totality:** Merging outputs and applying cross-section scaling are statically well-typed, eliminating runtime `dsid` mismatches and partial `IntMap` lookups.
- **No double-counted scale factors:** Disjointness/uniqueness of SF slots enforces the provenance guarantee originally intended by `ScaleFactor`.

---

## 8. What Should Stay Outside the DSL

Keep these in a thin host runtime (Haskell, Rust, C++, or Python):
- File discovery and CLI parsing (`optparse-applicative`).
- Compression / decompression (`zlib`) and streaming I/O (`pipes`).
- Regex filtering of histogram names (`filterFolder`).
- Cross-section table parsing (`attoparsec`).
- YODA serialization and plotting metadata formatting.

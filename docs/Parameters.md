# Named parameters and points of parameter space

**Stage 1 (names) is built** ([`HEP.DSL.Param`](../src/HEP/DSL/Param.agda)); stage 2 is next. The rest is a design: its main definitions, and the claims marked **[checked]**, were tried in Agda on a cut-down expression language.

**The problem.** A systematic was a bare number (`varied 1 …`), so two authors who both picked `1` had made one systematic. A run still shifts at most one parameter (`Universe = Maybe Param`), although [`Model.md`](Model.md) §5 allows more. And which run stands for which `θ` is written by hand for each analysis.

**The proposal in one paragraph.** A parameter is a name. A point gives settings to finitely many parameters, and nominal is the empty point. `varied` says what a value becomes when a parameter is at a setting. A run takes a list of points, and that one list fixes the rows of the output and the `point : Fin m → Θ` of the likelihood.

## Parameters

```agda
jes jer : Param
jes = param "jes"
jer = param "jer"
```

- **Equal names mean the same parameter**, in every analysis, channel and sample. That is how HistFactory correlates modifiers. Sharing a name is a statement, where sharing a number was an accident.
- **Names stay in the core.** A surface layer that resolved names to today's numbers would not help: two components, each with its own table, would again both get `1`. Column names can be resolved to positions because a schema is there to resolve them in, and parameters have none.
- **A misspelt `jes` is a scope error**, since a parameter is defined once and then used by its Agda name. A misspelt string is a different parameter, which the static report lists.
- **Only the name belongs to the analysis.** Free or constrained, and by what, is declared in the likelihood. A signal strength is a parameter that no analysis mentions.

## Points

```agda
Point   = List (Param × ℤ)          -- what is not listed is at 0
nominal = []

points = nominal ∷ jes at up ∷ jes at down ∷ jes at up ++ jer at up ∷ []     -- up = +1, down = -1
```

A setting is an integer: ±1 and ±2 standard deviations, or the number of a replica or of a scale choice. 0 is always nominal.

**Points are an input of the run.** Today the universes are read off the analysis. Shifts one at a time can be, and remain the default. Combinations cannot: there are exponentially many, and which are worth running is the analyst's choice.

A parameter that needs its own sample, such as a mass, is not shifted by the analysis. The sample then has a point of its own, and a run is at both together. No parameter may be in both.

## What `varied` means

```agda
varied : Param → ℤ → Expr Γ τ → Expr Γ τ → Expr Γ τ

pt′ = varied jes up (varied jes down (# "pt") (# "pt" * lit (dec 8 1))) (# "pt" * lit (dec 125 2))
```

`varied p s a b` is `b` at a point where `p` is at `s ≠ 0`, and `a` otherwise. An up/down pair is two of them, and gets a short form.

- **At nominal it is its first argument** **[checked]**, as now.
- **Points that agree on every parameter an expression mentions give the same value** **[checked]**. This replaces "a variation that is not mentioned gives the nominal result", which is the case where one point is nominal. `uses` takes a point instead of a number, with the same proof **[checked]**.

**Two parameters in one value are the delicate case**, new with points that shift both.

```agda
(# "pt" * jesFactor) * jerFactor                     -- both apply
varied jes up (varied jer up (# "pt") smeared) scaled  -- at both, `scaled`: jer is lost
```

The second is right one shift at a time, and silently wrong at the combined point. We cannot guess what was meant, so `check` refuses it: at a point that is run, the shifted side chosen must mention every other shifted parameter that the side not chosen mentions. The test is on the syntax, and finds the second and not the first **[checked]**. To say that `jer` has no effect there, mention it: `varied jer up scaled scaled`.

`check` also refuses a point given twice, and a setting that no expression handles, if the analysis mentions the parameter (`jes at 3` would silently be nominal). A parameter that it does not mention is allowed, and changes nothing: several channels can then share one list of points, and their rows line up.

## Scale factors

A slot becomes a name too: `withSF "btag" w`. It stays a different thing from a parameter:

- the **slot** says which factor this is, and that it is applied once. The check does not change;
- its **uncertainty** is a parameter like any other, by `varied` in `w`.

One factor often has several parameters (b-tagging: heavy, light, statistical), and one parameter may move several factors.

## The likelihood

`Θ` can still be any set. The runs live in assignments, `Param → ℚ`, and both halves of the glue are computed from `points`:

```agda
run   : Fin (length points) → Point          -- replaces `universe` in Counting
run   = lookup points
point : Fin (length points) → Param → ℚ      -- replaces `shiftAt`
point s p = value (run s) p / 1
```

`AtPoints I point` and `Interpolates I point ν` keep their definitions. They read "`I` returns the runs at the points that were run" and "`I` is right in between", now for several parameters at once.

**What stays by hand is physics.** That running `jes at up` on nominal simulation describes nature with its energy scale shifted (`Describes`; `lands-shifted` in `Counting`) is a claim about the analysis and the detector. No list of points can supply it.

## Kernels

A row of the output becomes a point, with nominal still row 0. `varied` is decided when the kernel is generated, by `active`, and a row enters the text only as an index. So with the default points, in today's order, the kernels should be **byte-identical**: that is the test of stages 1 and 2. The names of cutflow rows do change, as they print the cut (`vary[1]` becomes `vary[jes = 1]`).

Each point costs a pass over the body, as each variation does now, and a row that cannot differ from nominal is still copied. A histogram that sees only one of two shifted parameters is computed twice. We accept that until it is measured.

## How the examples would read

```agda
-- HEP.Examples.Jets
ptUp  = varied jes up (# "pt") (# "pt" * lit (dec 125 2))
combo = withSF "btag" (litN 1 + nTags) (hist1D "hard" htAxis hardHt)

-- HEP.Examples.Counting: `universe` and `shiftAt` go
points        = nominal ∷ jes at up ∷ []
lands-shifted : ∀ s r → landing (run s) analysis h 4 r
                      ≡ landing nominal analysis h 4 (calibrate (point s jes) r)
```

## Stages

Each leaves `make check` and `make rt-test` passing.

1. **Names. Done.** `Param` and slot names replace the numbers; still one shift at a time.
2. **Points.** `Universe` becomes `Point`, `varied` takes a setting, and `uses`, `selects`, `reaches` take a point. This is the large stage: 49 files name `Universe`. At least 16 of them only pass it on, and many others only fix it to nominal or to one shift. The proofs that change most are where it is taken apart: `active`, `Uses`, `Dependence`, `Constructs`, `Meaning.Nominal`, `Plan` and `PlanProofs`, `Resolve`, `MLIR.Kernel`.
3. **Points as input** of the evaluators and `compile`, with the three new checks. `rt-test` gains an analysis with two parameters on one `pt`, up and down, run at a combined point.
4. **The likelihood.** `HEP.Stats.Fit` takes `points`, and `Counting` is rewritten with it.

## Not now

- **A parameter as a number in an expression**, `# "pt" * (1 + 0.25 × jes)`. It would make `lands-shifted` hold at every shift and not only those run. It needs rational settings, and constants folded in the kernels. Tables of up and down shifts, which are the usual case, need `varied` anyway.
- **A run on data**: nominal only, and no scale factors. Points make the first half easy to state. The second is on the [roadmap](roadmap.md).

## Decisions

| | Question | Recommendation |
|---|---|---|
| 1 | Are parameters names in the core, or resolved to numbers? | names in the core |
| 2 | Does an equal name always mean the same parameter? | yes, as in HistFactory |
| 3 | Settings: integers, only up and down, or rationals? | integers |
| 4 | A shift that hides another at a combined point: refuse, or let the outer win? | refuse |
| 5 | Default points | nominal, and each shift alone, as today |
| 6 | Is a scale-factor slot a parameter? | no: a separate name |
| 7 | Stages 1 and 2 separately, or together? | separately, since each has the byte-identical test |

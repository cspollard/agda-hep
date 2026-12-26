/* Differential test of the trial kernels (`HEP.MLIR.Trial`) on the events of
 * `expected.h`: every cell of the output against the specification (`trial.h`).
 * Some events have more objects than the schemas allow.
 * This is testing on finitely many events, not a proof.
 *
 * With a number of events as argument, it instead times the kernels against
 * today's (`kernels.o`) on that many random ones. */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "expected.h"
#include "hep_rt.h"
#include "trial.h"

typedef struct {
  double *allocated, *aligned;
  int64_t offset, size[1], stride[1];
} flat;

static flat flat_of(double *data, int64_t n) {
  flat f = {data, data, 0, {n}, {1}};
  return f;
}

/* The events, by schema. */
static struct {
  int64_t n, objects, muons;
  const double *pt, *njets, *toy_weight;
  const uint8_t *toy_trig, *barrel;
  const double *met, *jet_pt, *jet_weight;
  const int64_t *offsets;
  const uint8_t *btag, *jet_trig;
  const int64_t *muon_offsets;
  const double *muon_pt;
} ev;

#define TOY_TYPES hep_col_f64 *, hep_col_f64 *, hep_col_u8 *, hep_col_u8 *, hep_col_f64 *
#define TOY_COLUMNS                                                          \
  hep_col_f64 c1 = hep_f64(ev.pt, ev.n), c2 = hep_f64(ev.njets, ev.n),       \
              w = hep_f64(ev.toy_weight, ev.n);                              \
  hep_col_u8 c3 = hep_u8(ev.toy_trig, ev.n), c4 = hep_u8(ev.barrel, ev.n);
#define TOY_ARGS &c1, &c2, &c3, &c4, &w

#define JET_TYPES hep_col_f64 *, hep_col_i64 *, hep_col_f64 *, hep_col_u8 *, hep_col_u8 *, hep_col_f64 *
#define JET_COLUMNS                                                          \
  hep_col_f64 c1 = hep_f64(ev.met, ev.n),                                    \
              c3 = hep_f64(ev.jet_pt, ev.objects),                           \
              w = hep_f64(ev.jet_weight, ev.n);                              \
  hep_col_i64 c2 = hep_i64(ev.offsets, ev.n + 1);                            \
  hep_col_u8 c4 = hep_u8(ev.btag, ev.objects), c5 = hep_u8(ev.jet_trig, ev.n);
#define JET_ARGS &c1, &c2, &c3, &c4, &c5, &w

#define BOTH_TYPES hep_col_f64 *, hep_col_i64 *, hep_col_f64 *, hep_col_u8 *, hep_col_i64 *, hep_col_f64 *, hep_col_u8 *, hep_col_f64 *
#define BOTH_COLUMNS                                                         \
  JET_COLUMNS hep_col_i64 c6 = hep_i64(ev.muon_offsets, ev.n + 1);           \
  hep_col_f64 c7 = hep_f64(ev.muon_pt, ev.muons);
#define BOTH_ARGS &c1, &c2, &c3, &c4, &c6, &c7, &c5, &w

typedef void kernel(int64_t, int64_t, double *, int64_t, const double *);
typedef void finalizer(hep_hist *, hep_cutflow *);

#define TRIAL(name, S, V, H, B, C, OUTS)                                     \
  void _mlir_ciface_trial_##name(S##_TYPES, int64_t, int64_t, flat *, flat *); \
  finalizer _mlir_ciface_trial_##name##_finalize;                            \
  static void run_##name(int64_t b, int64_t e, double *out, int64_t n,       \
                         const double *in) {                                 \
    S##_COLUMNS flat o = flat_of(out, n), i = flat_of((double *)in, 64);     \
    _mlir_ciface_trial_##name(S##_ARGS, b, e, &o, &i);                       \
  }
TRIALS(TRIAL)

typedef struct {
  const char *name;
  kernel *run;
  finalizer *finalize;
  const double *want, *inputs;
  int64_t vars, hists, bins, cuts, outs;
} trial;

#define ENTRY(name, S, V, H, B, C, OUTS)                                     \
  {#name, run_##name, _mlir_ciface_trial_##name##_finalize, name##_want,     \
   name##_inputs + 1, V, H, B, C, OUTS},
static const trial trials[] = {TRIALS(ENTRY)};

/* The histograms and the cutflow are the first cells. */
static void finish(const trial *t, double *out) {
  hep_hist h = hep_hist_of(out, t->vars, t->hists, t->bins);
  hep_cutflow c = hep_cutflow_of(out + t->vars * t->hists * t->bins * 3, t->vars, t->cuts);
  t->finalize(&h, &c);
}

static int compare(const trial *t, const char *how, const double *out) {
  int64_t bad = 0, filled = 0;
  for (int64_t k = 0; k < t->outs; ++k) {
    filled += t->want[k] != 0.0;
    if (!(fabs(out[k] - t->want[k]) <= 1e-12 * (1.0 + fabs(t->want[k]))) && bad++ < 5)
      fprintf(stderr, "FAIL %s: cell %lld got %.17g want %.17g\n", t->name,
              (long long)k, out[k], t->want[k]);
  }
  printf("%s %s %s: %lld cells (%lld non-zero)\n", bad || !filled ? "FAIL" : "ok  ",
         t->name, how, (long long)t->outs, (long long)filled);
  return bad != 0 || filled == 0;
}

static int check(const trial *t) {
  double *out = calloc((size_t)t->outs, sizeof *out);
  t->run(0, ev.n, out, t->outs, t->inputs);
  finish(t, out);
  int fails = compare(t, "in one call", out);
  for (int64_t k = 0; k < t->outs; ++k) out[k] = 0.0;
  t->run(0, 1, out, t->outs, t->inputs);
  t->run(1, 1, out, t->outs, t->inputs);
  t->run(1, 400, out, t->outs, t->inputs);
  t->run(400, ev.n, out, t->outs, t->inputs);
  finish(t, out);
  fails += compare(t, "in parts", out);
  free(out);
  return fails;
}

/* The count of truncated events, beside two of the kernels. */
void _mlir_ciface_trial_jets3_truncated(hep_col_i64 *, int64_t, int64_t, hep_col_i64 *);
void _mlir_ciface_trial_both_truncated(hep_col_i64 *, hep_col_i64 *, int64_t, int64_t,
                                       hep_col_i64 *);

static int counted(const char *name, const int64_t *got, const int64_t *want,
                   const char *const *names) {
  int bad = 0;
  for (int k = 0; names[k]; ++k) {
    int ok = got[k] == want[k] && want[k] != 0;
    printf("%s %s truncated %s: %lld\n", ok ? "ok  " : "FAIL", name, names[k],
           (long long)got[k]);
    bad += !ok;
  }
  return bad;
}

static int truncated(void) {
  int64_t a[1] = {0}, b[2] = {0};
  hep_col_i64 jets = hep_i64(ev.offsets, ev.n + 1),
              muons = hep_i64(ev.muon_offsets, ev.n + 1),
              as = hep_i64(a, 1), bs = hep_i64(b, 2);
  _mlir_ciface_trial_jets3_truncated(&jets, 0, 400, &as);
  _mlir_ciface_trial_jets3_truncated(&jets, 400, ev.n, &as);
  _mlir_ciface_trial_both_truncated(&jets, &muons, 0, 400, &bs);
  _mlir_ciface_trial_both_truncated(&jets, &muons, 400, ev.n, &bs);
  return counted("jets3", a, jets3_truncations, jets3_collections) +
         counted("both", b, both_truncations, both_collections);
}

#define DECL_TRIAL(name, S, OUTS)                                            \
  void _mlir_ciface_trial_##name(S##_TYPES, int64_t, int64_t, flat *, flat *); \
  static void run_##name(int64_t b, int64_t e, double *out, int64_t n,       \
                         const double *in) {                                 \
    S##_COLUMNS flat o = flat_of(out, n), i = flat_of((double *)in, 64);     \
    _mlir_ciface_trial_##name(S##_ARGS, b, e, &o, &i);                       \
  }
DECL_TRIALS(DECL_TRIAL)

typedef struct {
  const char *name;
  kernel *run;
  const double *want, *inputs;
  int64_t outs;
} decl_trial;

#define DECL_ENTRY(name, S, OUTS)                                            \
  {#name, run_##name, name##_want, name##_inputs + 1, OUTS},
static const decl_trial decl_trials[] = {DECL_TRIALS(DECL_ENTRY)};

static int compare_decl(const decl_trial *t, const char *how, const double *out) {
  int64_t bad = 0, filled = 0;
  for (int64_t k = 0; k < t->outs; ++k) {
    filled += t->want[k] != 0.0;
    if (!(fabs(out[k] - t->want[k]) <= 1e-12 * (1.0 + fabs(t->want[k]))) && bad++ < 5)
      fprintf(stderr, "FAIL %s: cell %lld got %.17g want %.17g\n", t->name,
              (long long)k, out[k], t->want[k]);
  }
  printf("%s %s %s: %lld cells (%lld non-zero)\n", bad || !filled ? "FAIL" : "ok  ",
         t->name, how, (long long)t->outs, (long long)filled);
  return bad != 0 || filled == 0;
}

static int check_decl(const decl_trial *t) {
  double *out = calloc((size_t)t->outs, sizeof *out);
  t->run(0, ev.n, out, t->outs, t->inputs);
  int fails = compare_decl(t, "in one call", out);
  for (int64_t k = 0; k < t->outs; ++k) out[k] = 0.0;
  t->run(0, 1, out, t->outs, t->inputs);
  t->run(1, 1, out, t->outs, t->inputs);
  t->run(1, 400, out, t->outs, t->inputs);
  t->run(400, ev.n, out, t->outs, t->inputs);
  fails += compare_decl(t, "in parts", out);
  free(out);
  return fails;
}

#include "trial_time.h"

int main(int argc, char **argv) {
  if (argc > 1) return time_all(atoll(argv[1]), argc > 2 ? atoi(argv[2]) : 7);
  ev.n = N_EVENTS, ev.objects = N_JETS;
  ev.pt = ev_pt, ev.njets = ev_njets, ev.toy_weight = ev_weight;
  ev.toy_trig = ev_pass_trig, ev.barrel = ev_is_barrel;
  ev.met = jet_met, ev.jet_pt = jet_pt, ev.jet_weight = jet_weight;
  ev.offsets = jet_offsets, ev.btag = jet_btag, ev.jet_trig = jet_pass_trig;
  ev.muons = N_MUONS, ev.muon_offsets = muon_offsets, ev.muon_pt = muon_pt;
  int fails = truncated();
  for (size_t k = 0; k < sizeof trials / sizeof *trials; ++k) fails += check(&trials[k]);
  for (size_t k = 0; k < sizeof decl_trials / sizeof *decl_trials; ++k)
    fails += check_decl(&decl_trials[k]);
  return fails != 0;
}

/* Differential test: run the compiled kernels on the events in `expected.h`
 * and compare every histogram cell with `binState` (`HEP.Core.Program`), whose
 * squares are of each event's total, and every cutflow cell with
 * `HEP.Backend.Cutflow`. Some events have more objects than the schemas allow; the
 * counts of them are compared with `HEP.Semantics.Truncation`.
 * This is testing on finitely many events, not a proof. */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#include "expected.h"
#include "hep_rt.h"

typedef struct {
  double *allocated, *aligned;
  int64_t offset, size[1], stride[1];
} flat;

static flat flat_of(double *data, int64_t n) {
  flat f = {data, data, 0, {n}, {1}};
  return f;
}

static double no_inputs[1] = {0.0};

/* Every analysis is run as `void (begin, end, out)`: a wrapper per kernel
 * binds the columns of its schema and passes the flat output buffer. */
#define BUFFERS int64_t begin, int64_t end, flat *out

#define TOY_KERNEL(name)                                                    \
  void _mlir_ciface_##name(hep_col_f64 *, hep_col_f64 *, hep_col_u8 *,      \
                           hep_col_u8 *, hep_col_f64 *, int64_t, int64_t,   \
                           flat *, flat *);                                 \
  static void run_##name(BUFFERS) {                                         \
    hep_col_f64 pt = hep_f64(ev_pt, N_EVENTS),                              \
                nj = hep_f64(ev_njets, N_EVENTS),                           \
                w = hep_f64(ev_weight, N_EVENTS);                           \
    hep_col_u8 tr = hep_u8(ev_pass_trig, N_EVENTS),                         \
               br = hep_u8(ev_is_barrel, N_EVENTS);                         \
    flat in = flat_of(no_inputs, 0);                                        \
    _mlir_ciface_##name(&pt, &nj, &tr, &br, &w, begin, end, out, &in);      \
  }

/* A collection is passed as its offsets and then one array per field. */
#define JET_KERNEL(name)                                                    \
  void _mlir_ciface_##name(hep_col_f64 *, hep_col_i64 *, hep_col_f64 *,     \
                           hep_col_u8 *, hep_col_u8 *, hep_col_f64 *,       \
                           int64_t, int64_t, flat *, flat *);               \
  static void run_##name(BUFFERS) {                                         \
    hep_col_f64 met = hep_f64(jet_met, N_EVENTS),                           \
                pt = hep_f64(jet_pt, N_JETS),                               \
                w = hep_f64(jet_weight, N_EVENTS);                          \
    hep_col_i64 off = hep_i64(jet_offsets, N_EVENTS + 1);                   \
    hep_col_u8 btag = hep_u8(jet_btag, N_JETS),                             \
               tr = hep_u8(jet_pass_trig, N_EVENTS);                        \
    flat in = flat_of(no_inputs, 0);                                        \
    _mlir_ciface_##name(&met, &off, &pt, &btag, &tr, &w, begin, end, out,   \
                        &in);                                               \
  }

#define BOTH_KERNEL(name)                                                   \
  void _mlir_ciface_##name(hep_col_f64 *, hep_col_i64 *, hep_col_f64 *,     \
                           hep_col_u8 *, hep_col_i64 *, hep_col_f64 *,      \
                           hep_col_u8 *, hep_col_f64 *, int64_t, int64_t,   \
                           flat *, flat *);                                 \
  static void run_##name(BUFFERS) {                                         \
    hep_col_f64 met = hep_f64(jet_met, N_EVENTS),                           \
                pt = hep_f64(jet_pt, N_JETS),                               \
                mu = hep_f64(muon_pt, N_MUONS),                             \
                w = hep_f64(jet_weight, N_EVENTS);                          \
    hep_col_i64 off = hep_i64(jet_offsets, N_EVENTS + 1),                   \
                mu_off = hep_i64(muon_offsets, N_EVENTS + 1);               \
    hep_col_u8 btag = hep_u8(jet_btag, N_JETS),                             \
               tr = hep_u8(jet_pass_trig, N_EVENTS);                        \
    flat in = flat_of(no_inputs, 0);                                        \
    _mlir_ciface_##name(&met, &off, &pt, &btag, &mu_off, &mu, &tr, &w,      \
                        begin, end, out, &in);                              \
  }

#define ANALYSIS(name, KERNEL)                                              \
  KERNEL(name)                                                              \
  void _mlir_ciface_##name##_finalize(flat *out)
ANALYSIS(demo, TOY_KERNEL);
ANALYSIS(edge, TOY_KERNEL);
ANALYSIS(split, TOY_KERNEL);
ANALYSIS(flat, TOY_KERNEL);
ANALYSIS(twice, TOY_KERNEL);
ANALYSIS(jets, JET_KERNEL);
ANALYSIS(coarse, JET_KERNEL);
ANALYSIS(calib, TOY_KERNEL);
ANALYSIS(bound, JET_KERNEL);
ANALYSIS(moved, JET_KERNEL);
ANALYSIS(good, JET_KERNEL);
ANALYSIS(jets3, JET_KERNEL);
ANALYSIS(coarse3, JET_KERNEL);
ANALYSIS(bound3, JET_KERNEL);
ANALYSIS(good3, JET_KERNEL);
ANALYSIS(good7, JET_KERNEL);
ANALYSIS(both, BOTH_KERNEL);

typedef void finalizer(flat *);

typedef void kernel(int64_t, int64_t, flat *);

/* One analysis: its kernel, the reference results and their shapes. */
typedef struct {
  const char *name;
  kernel *run;
  finalizer *finalize;
  const double *hist, *cutflow; /* `cutflow` is NULL if there are no cuts */
  const char *const *cut_paths, *const *cut_conds; /* names of the rows */
  int64_t vars, hists, bins, cuts;
  int copies, cut_copies;
} analysis;

static int compare(const char *name, const double *got, const double *want,
                   size_t cells) {
  size_t filled = 0, bad = 0;
  for (size_t k = 0; k < cells; ++k) {
    if (want[k] != 0.0) ++filled;
    if (!(fabs(got[k] - want[k]) <= 1e-12 * (1.0 + fabs(want[k])))) {
      if (bad++ < 5)
        fprintf(stderr, "FAIL %s: cell %zu got %.17g want %.17g\n", name, k,
                got[k], want[k]);
    }
  }
  if (filled == 0) {
    fprintf(stderr, "FAIL %s: the reference histogram is empty\n", name);
    return 1;
  }
  printf("%s %s: %zu cells (%zu non-zero)\n", bad ? "FAIL" : "ok  ", name, cells,
         filled);
  return bad != 0;
}

static size_t differing(const double *got, const double *want, size_t cells) {
  size_t differ = 0;
  for (size_t k = 0; k < cells; ++k)
    differ += fabs(got[k] - want[k]) > 1e-12 * (1.0 + fabs(want[k]));
  return differ;
}

/* The kernels must leave the slots listed in `nominalCopies` and `cutCopies`
 * empty, and `finalize` must fill them. */
static int finish(const analysis *a, const char *how, double *got,
                  double *got_cuts, size_t cells, size_t cut_cells) {
  char label[64];
  snprintf(label, sizeof label, "%s %s", a->name, how);
  size_t differ = differing(got, a->hist, cells);
  size_t cut_differ = a->cutflow ? differing(got_cuts, a->cutflow, cut_cells) : 0;
  if ((differ != 0) != (a->copies != 0) ||
      (cut_differ != 0) != (a->cut_copies != 0 && a->cutflow != NULL)) {
    fprintf(stderr,
            "FAIL %s: before finalize %zu histogram and %zu cutflow cells "
            "differ, %d and %d slots to copy\n",
            label, differ, cut_differ, a->copies, a->cut_copies);
    return 1;
  }
  flat o = flat_of(got, (int64_t)(cells + cut_cells));
  a->finalize(&o);
  int fails = compare(label, got, a->hist, cells);
  if (a->cutflow != NULL) {
    snprintf(label, sizeof label, "%s %s cutflow", a->name, how);
    int bad = compare(label, got_cuts, a->cutflow, cut_cells);
    for (int64_t k = 0; bad && k < a->cuts; ++k)
      fprintf(stderr, "  cut row %lld: %s %s\n", (long long)k, a->cut_paths[k],
              a->cut_conds[k]);
    fails += bad;
  }
  return fails;
}

static int check(const analysis *a) {
  size_t cells = (size_t)(a->vars * a->hists * a->bins * 3);
  size_t cut_cells = a->cutflow ? (size_t)(a->vars * a->cuts * 4) : 0;
  size_t total = cells + cut_cells;
  double *got = calloc(total + 1, sizeof *got);
  double *got_cuts = got + cells;
  flat o = flat_of(got, (int64_t)total);
  int fails = 0;

  a->run(0, N_EVENTS, &o);
  fails += finish(a, "in one call", got, got_cuts, cells, cut_cells);

  /* Several calls over parts of the events, also of none and of one event.
   * Each call must keep its events apart from the others'. */
  for (size_t k = 0; k < total; ++k) got[k] = 0.0;
  a->run(0, 1, &o);
  a->run(1, 1, &o);
  a->run(1, 400, &o);
  a->run(400, N_EVENTS, &o);
  fails += finish(a, "in parts", got, got_cuts, cells, cut_cells);

  free(got);
  return fails;
}

/* The count of truncated events, in one call and in parts, and that the columns
 * have events with fewer objects than the maximum, exactly it, and more. */
static int check_truncated(const char *name, const int64_t *got,
                           const int64_t *want, const char *const *names,
                           const int64_t *maxima,
                           const int64_t *const *offsets) {
  int fails = 0;
  for (int k = 0; names[k]; ++k) {
    int64_t none = 0, fewer = 0, exact = 0, more = 0;
    for (int64_t i = 0; i < N_EVENTS; ++i) {
      int64_t n = offsets[k][i + 1] - offsets[k][i];
      none += n == 0, fewer += n < maxima[k], exact += n == maxima[k],
          more += n > maxima[k];
    }
    int ok = got[k] == want[k] && got[k] == more && none && fewer && exact && more;
    printf("%s %s truncated %s: %lld (%lld with none, %lld with fewer than %lld, "
           "%lld with as many)\n",
           ok ? "ok  " : "FAIL", name, names[k], (long long)got[k],
           (long long)none, (long long)fewer, (long long)maxima[k],
           (long long)exact);
    fails += !ok;
  }
  return fails;
}

void _mlir_ciface_jets_truncated(hep_col_i64 *, int64_t, int64_t, hep_col_i64 *);
void _mlir_ciface_jets3_truncated(hep_col_i64 *, int64_t, int64_t, hep_col_i64 *);
void _mlir_ciface_good7_truncated(hep_col_i64 *, int64_t, int64_t, hep_col_i64 *);
void _mlir_ciface_both_truncated(hep_col_i64 *, hep_col_i64 *, int64_t, int64_t,
                                 hep_col_i64 *);

static int truncated(void) {
  hep_col_i64 jets = hep_i64(jet_offsets, N_EVENTS + 1),
              muons = hep_i64(muon_offsets, N_EVENTS + 1);
  const int64_t *offsets[] = {jet_offsets, muon_offsets};
  int fails = 0;
#define COUNT(name, K, ...)                                                   \
  {                                                                           \
    int64_t n[K] = {0};                                                       \
    hep_col_i64 counts = hep_i64(n, K);                                       \
    _mlir_ciface_##name##_truncated(__VA_ARGS__, 0, 1, &counts);              \
    _mlir_ciface_##name##_truncated(__VA_ARGS__, 1, 1, &counts);              \
    _mlir_ciface_##name##_truncated(__VA_ARGS__, 1, N_EVENTS, &counts);       \
    fails += check_truncated(#name, n, name##_truncations, name##_collections, \
                             name##_maxima, offsets);                         \
    if (hep_report_truncated(stdout, name##_collections, name##_maxima, n,    \
                             N_EVENTS) != K)                                  \
      ++fails;                                                                \
  }
  COUNT(jets, 1, &jets)
  COUNT(jets3, 1, &jets)
  COUNT(good7, 1, &jets)
  COUNT(both, 2, &jets, &muons)
  return fails;
}

/* The same analysis and columns with two maxima must give different results, or
 * the comparisons above would not see a kernel that ignores the maximum. */
static int maximum_matters(const char *name, const double *a, const double *b,
                           size_t cells) {
  size_t differ = differing(a, b, cells);
  printf("%s %s: the maximum changes %zu cells\n", differ ? "ok  " : "FAIL",
         name, differ);
  return differ == 0;
}

int main(void) {
#define ENTRY(name, NAME, CUTFLOW, PATHS, CONDS)                           \
  {#name, run_##name,                                                      \
   _mlir_ciface_##name##_finalize, name##_expected, CUTFLOW, PATHS, CONDS, \
   NAME##_VARS, NAME##_HISTS, NAME##_BINS, NAME##_CUTS, NAME##_COPIES,     \
   NAME##_CUT_COPIES}
#define WITH_CUTS(name, NAME)                                              \
  ENTRY(name, NAME, name##_cutflow, name##_cut_paths, name##_cut_conds)
  const analysis all[] = {
      WITH_CUTS(demo, DEMO), WITH_CUTS(edge, EDGE), WITH_CUTS(split, SPLIT),
      WITH_CUTS(jets, JETS), WITH_CUTS(coarse, COARSE),
      WITH_CUTS(calib, CALIB), WITH_CUTS(bound, BOUND), WITH_CUTS(moved, MOVED),
      WITH_CUTS(good, GOOD), WITH_CUTS(jets3, JETS3), WITH_CUTS(coarse3, COARSE3),
      WITH_CUTS(bound3, BOUND3), WITH_CUTS(good3, GOOD3), WITH_CUTS(good7, GOOD7),
      WITH_CUTS(both, BOTH),
      ENTRY(flat, FLAT, NULL, NULL, NULL), ENTRY(twice, TWICE, NULL, NULL, NULL)};
  int fails = 0;
  for (size_t k = 0; k < sizeof all / sizeof *all; ++k)
    fails += check(&all[k]);
  fails += truncated();
#define MATTERS(few, many) \
  fails += maximum_matters(#few, few##_expected, many##_expected, \
                           sizeof few##_expected / sizeof *few##_expected);
  MATTERS(jets3, jets) MATTERS(coarse3, coarse) MATTERS(bound3, bound)
  MATTERS(good3, good) MATTERS(good7, good)
  return fails != 0;
}

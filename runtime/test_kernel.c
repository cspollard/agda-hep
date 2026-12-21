/* Differential test: run the compiled kernels on the events in `expected.h`
 * and compare every histogram cell with the `HEP.Backend.Eval` reference.
 * This is testing on finitely many events, not a proof. */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#include "expected.h"
#include "hep_rt.h"

#define KERNEL(name)                                                        \
  void _mlir_ciface_##name(hep_col_f64 *pt, hep_col_f64 *njets,             \
                           hep_col_u8 *pass_trig, hep_col_u8 *is_barrel,    \
                           hep_col_f64 *weight, int64_t begin, int64_t end, \
                           hep_hist *hist)
KERNEL(demo_scalar);
KERNEL(demo_batch);
KERNEL(edge_scalar);
KERNEL(edge_batch);

typedef void kernel(hep_col_f64 *, hep_col_f64 *, hep_col_u8 *, hep_col_u8 *,
                    hep_col_f64 *, int64_t, int64_t, hep_hist *);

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

static int check(const char *name, kernel *scalar, kernel *batch,
                 const double *want, int64_t vars, int64_t hists,
                 int64_t bins) {
  hep_col_f64 pt = hep_f64(ev_pt, N_EVENTS), nj = hep_f64(ev_njets, N_EVENTS),
              w = hep_f64(ev_weight, N_EVENTS);
  hep_col_u8 tr = hep_u8(ev_pass_trig, N_EVENTS),
             br = hep_u8(ev_is_barrel, N_EVENTS);
  size_t cells = (size_t)(vars * hists * bins * 3);
  double *got = calloc(cells, sizeof *got);
  hep_hist h = hep_hist_of(got, vars, hists, bins);
  char label[64];
  int fails = 0;

  scalar(&pt, &nj, &tr, &br, &w, 0, N_EVENTS, &h);
  snprintf(label, sizeof label, "%s scalar", name);
  fails += compare(label, got, want, cells);

  /* Whole chunks with the batched kernel, the remainder with the scalar one,
   * accumulating into the same histogram. */
  for (size_t k = 0; k < cells; ++k) got[k] = 0.0;
  batch(&pt, &nj, &tr, &br, &w, 0, N_EVENTS / 8, &h);
  scalar(&pt, &nj, &tr, &br, &w, N_EVENTS / 8 * 8, N_EVENTS, &h);
  snprintf(label, sizeof label, "%s batch8+tail", name);
  fails += compare(label, got, want, cells);

  free(got);
  return fails;
}

int main(void) {
  int fails = 0;
  fails += check("demo", _mlir_ciface_demo_scalar, _mlir_ciface_demo_batch,
                 demo_expected, DEMO_VARS, DEMO_HISTS, DEMO_BINS);
  fails += check("edge", _mlir_ciface_edge_scalar, _mlir_ciface_edge_batch,
                 edge_expected, EDGE_VARS, EDGE_HISTS, EDGE_BINS);
  return fails != 0;
}

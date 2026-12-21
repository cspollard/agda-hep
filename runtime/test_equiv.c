#include "hep_rt.h"

#include <math.h>
#include <stdio.h>
#include <stdlib.h>

/* Equivalence test mirroring `demoAnalysis` from `exe/Main.agda`:
 *
 *   channelWithCut "signal" (andB varTrig (ge varPt (litN 25)))
 *     (condSF varBarrel 0 (litN 2) (litN 3)
 *       ( hist1D "pt" 30 varPt
 *       ∥ withVar 1 (hist1D "njets" 10 varNJets)
 *       ))
 *
 * On an 8-event synthetic SoA batch, verifies BOTH the scalar path
 * (`hep_hist_accum`) and the width-8 batch path (`hep_hist_accum_batch_8`)
 * match the exact reference semantics of `HEP.Backend.Eval`.
 */

static int approx_eq(double a, double b) {
  return fabs(a - b) < 1e-12;
}

static int assert_bin(const hep_hist_t *h,
                      size_t v, size_t hi, size_t b,
                      double e_sw, double e_sw2, double e_swx,
                      const char *label) {
  const size_t base = hep_hist_offset(h, v, hi, b, 0u);
  const double sw  = h->data[base + 0u];
  const double sw2 = h->data[base + 1u];
  const double swx = h->data[base + 2u];
  if (!approx_eq(sw, e_sw) || !approx_eq(sw2, e_sw2) || !approx_eq(swx, e_swx)) {
    fprintf(stderr,
            "FAIL [%s] (v=%zu,h=%zu,b=%zu): got (%.6f, %.6f, %.6f) expected (%.6f, %.6f, %.6f)\n",
            label, v, hi, b, sw, sw2, swx, e_sw, e_sw2, e_swx);
    return 1;
  }
  return 0;
}

int main(void) {
  /* Synthetic 8-event batch (all weights = 1.0):
   *   0: pt=10, nj=2, trig=1, barrel=1 -> fails pt >= 25
   *   1: pt=30, nj=3, trig=0, barrel=1 -> fails trig
   *   2: pt=30, nj=2, trig=1, barrel=1 -> PASS, SF=2 -> w=2 (pt bin 3, nj bin 2)
   *   3: pt=35, nj=2, trig=1, barrel=0 -> PASS, SF=3 -> w=3 (pt bin 3, nj bin 2)
   *   4: pt=60, nj=5, trig=1, barrel=1 -> PASS, SF=2 -> w=2 (pt bin 6, nj bin 5)
   *   5: pt=20, nj=4, trig=1, barrel=0 -> fails pt >= 25
   *   6: pt=90, nj=1, trig=1, barrel=0 -> PASS, SF=3 -> w=3 (pt bin 9, nj bin 1)
   *   7: pt=25, nj=2, trig=0, barrel=0 -> fails trig
   *
   * Expected (lo=0, hi=300, nBins=30 for pt; lo=0, hi=10, nBins=10 for njets):
   *   signal/pt (var=0, hist=0):
   *     bin 3 (pt in [30, 40)): ev 2 (w=2, x=30) + ev 3 (w=3, x=35)
   *       => sumw=5, sumw2=4+9=13, sumwx=60+105=165
   *     bin 6 (pt in [60, 70)): ev 4 (w=2, x=60)
   *       => sumw=2, sumw2=4, sumwx=120
   *     bin 9 (pt in [90,100)): ev 6 (w=3, x=90)
   *       => sumw=3, sumw2=9, sumwx=270
   *   signal/njets (var=1, hist=1):
   *     bin 1: ev 6 (w=3, x=1) => (3, 9, 3)
   *     bin 2: ev 2 (w=2, x=2) + ev 3 (w=3, x=2) => (5, 13, 10)
   *     bin 5: ev 4 (w=2, x=5) => (2, 4, 10)
   */
  const double  pt[8]        = {10, 30, 30, 35, 60, 20, 90, 25};
  const double  njets[8]     = { 2,  3,  2,  2,  5,  4,  1,  2};
  const uint8_t pass_trig[8] = { 1,  0,  1,  1,  1,  1,  1,  0};
  const uint8_t is_barrel[8] = { 1,  1,  1,  0,  1,  0,  0,  0};

  uint8_t mask[8];
  double  wgt[8];
  for (size_t i = 0u; i < 8u; ++i) {
    mask[i] = (uint8_t)(pass_trig[i] && (pt[i] >= 25.0));
    wgt[i]  = is_barrel[i] ? 2.0 : 3.0;
  }

  /* Allocate [n_vars=2, n_hists=2, n_bins=30, 3]. */
  double buf_batch[2 * 2 * 30 * 3];
  double buf_scalar[2 * 2 * 30 * 3];
  hep_hist_t h_batch  = {2, 2, 30, buf_batch};
  hep_hist_t h_scalar = {2, 2, 30, buf_scalar};
  hep_hist_zero(&h_batch);
  hep_hist_zero(&h_scalar);

  /* Width-8 batch path */
  hep_hist_accum_batch_8(&h_batch, 0u, 0u, mask, wgt, pt,    30u, 0.0, 300.0);
  hep_hist_accum_batch_8(&h_batch, 1u, 1u, mask, wgt, njets, 10u, 0.0,  10.0);

  /* Scalar path */
  for (size_t i = 0u; i < 8u; ++i) {
    const size_t b_pt = hep_bin_index_range(pt[i],    30u, 0.0, 300.0);
    const size_t b_nj = hep_bin_index_range(njets[i], 10u, 0.0,  10.0);
    hep_hist_accum(&h_scalar, 0u, 0u, b_pt, mask[i], wgt[i], pt[i]);
    hep_hist_accum(&h_scalar, 1u, 1u, b_nj, mask[i], wgt[i], njets[i]);
  }

  int fails = 0;
  /* Check batch against Eval oracle */
  fails += assert_bin(&h_batch, 0u, 0u, 3u, 5.0, 13.0, 165.0, "batch pt[3]");
  fails += assert_bin(&h_batch, 0u, 0u, 6u, 2.0,  4.0, 120.0, "batch pt[6]");
  fails += assert_bin(&h_batch, 0u, 0u, 9u, 3.0,  9.0, 270.0, "batch pt[9]");
  fails += assert_bin(&h_batch, 1u, 1u, 1u, 3.0,  9.0,   3.0, "batch nj[1]");
  fails += assert_bin(&h_batch, 1u, 1u, 2u, 5.0, 13.0,  10.0, "batch nj[2]");
  fails += assert_bin(&h_batch, 1u, 1u, 5u, 2.0,  4.0,  10.0, "batch nj[5]");

  /* Check scalar == batch across every cell */
  const size_t total = 2u * 2u * 30u * 3u;
  for (size_t k = 0u; k < total; ++k) {
    if (!approx_eq(buf_batch[k], buf_scalar[k])) {
      fprintf(stderr, "FAIL: scalar != batch at offset %zu (%.6f vs %.6f)\n",
              k, buf_scalar[k], buf_batch[k]);
      fails++;
      break;
    }
  }

  if (fails != 0) {
    return 1;
  }
  printf("PASS: scalar & batch-8 runtime agree with HEP.Backend.Eval oracle on all bins.\n");
  hep_hist_dump_csv(&h_batch, stdout);
  return 0;
}

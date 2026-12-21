#ifndef HEP_RT_H
#define HEP_RT_H

#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Dense histogram buffer laid out as [n_vars][n_hists][n_bins][3] of double,
 * where the innermost axis stores (sumw, sumw2, sumwx). */
typedef struct {
  size_t n_vars;
  size_t n_hists;
  size_t n_bins;
  double *data;
} hep_hist_t;

/* Structure-of-Arrays (SoA) columnar event buffer matching `EventObj`. */
typedef struct {
  size_t n_events;
  const double  *weight;
  const double  *pt;
  const double  *njets;
  const uint8_t *pass_trig;
  const uint8_t *is_barrel;
} hep_events_t;

/* Flat index into `hep_hist_t.data` for moment m in {0: sumw, 1: sumw2, 2: sumwx}. */
static inline size_t hep_hist_offset(const hep_hist_t *h,
                                     size_t var_idx,
                                     size_t hist_idx,
                                     size_t bin_idx,
                                     size_t moment) {
  return (((var_idx * h->n_hists + hist_idx) * h->n_bins) + bin_idx) * 3u + moment;
}

void hep_hist_zero(hep_hist_t *h);

/* Uniform linear binning over [lo, hi], clamped to [0, n_bins - 1]. */
size_t hep_bin_index_range(double obs, size_t n_bins, double lo, double hi);

/* Scalar ABI matching `@hep_bin_index` and `@hep_hist_accum` in `HEP.MLIR.Sig`. */
size_t hep_bin_index(double obs, size_t n_bins);

void hep_hist_accum(hep_hist_t *h,
                    size_t var_idx,
                    size_t hist_idx,
                    size_t bin_idx,
                    uint8_t mask,
                    double weight,
                    double obs);

/* Vectorized width-8 batch ABI matching `@hep_hist_accum_batch_8` in `HEP.MLIR.Sig`. */
void hep_hist_accum_batch_8(hep_hist_t *h,
                            size_t var_idx,
                            size_t hist_idx,
                            const uint8_t mask[8],
                            const double  weight[8],
                            const double  obs[8],
                            size_t n_bins,
                            double lo,
                            double hi);

/* Dump non-empty bins as CSV: var,hist,bin,sumw,sumw2,sumwx. */
void hep_hist_dump_csv(const hep_hist_t *h, FILE *out);

#ifdef __cplusplus
}
#endif

#endif /* HEP_RT_H */

#include "hep_rt.h"

#include <math.h>
#include <string.h>

void hep_hist_zero(hep_hist_t *h) {
  const size_t total = h->n_vars * h->n_hists * h->n_bins * 3u;
  memset(h->data, 0, total * sizeof(double));
}

size_t hep_bin_index_range(double obs, size_t n_bins, double lo, double hi) {
  if (n_bins == 0u) return 0u;
  if (hi <= lo || obs <= lo) return 0u;
  if (obs >= hi) return n_bins - 1u;
  const double frac = (obs - lo) / (hi - lo);
  const double raw  = floor(frac * (double)n_bins);
  if (raw <= 0.0) return 0u;
  const size_t idx = (size_t)raw;
  return idx >= n_bins ? (n_bins - 1u) : idx;
}

size_t hep_bin_index(double obs, size_t n_bins) {
  return hep_bin_index_range(obs, n_bins, 0.0, (double)n_bins);
}

void hep_hist_accum(hep_hist_t *h,
                    size_t var_idx,
                    size_t hist_idx,
                    size_t bin_idx,
                    uint8_t mask,
                    double weight,
                    double obs) {
  if (!mask) return;
  if (var_idx >= h->n_vars || hist_idx >= h->n_hists || bin_idx >= h->n_bins) return;
  const size_t base = hep_hist_offset(h, var_idx, hist_idx, bin_idx, 0u);
  h->data[base + 0u] += weight;
  h->data[base + 1u] += weight * weight;
  h->data[base + 2u] += weight * obs;
}

void hep_hist_accum_batch_8(hep_hist_t *h,
                            size_t var_idx,
                            size_t hist_idx,
                            const uint8_t mask[8],
                            const double  weight[8],
                            const double  obs[8],
                            size_t n_bins,
                            double lo,
                            double hi) {
  for (size_t i = 0u; i < 8u; ++i) {
    if (!mask[i]) continue;
    const size_t bin = hep_bin_index_range(obs[i], n_bins, lo, hi);
    hep_hist_accum(h, var_idx, hist_idx, bin, 1u, weight[i], obs[i]);
  }
}

void hep_hist_dump_csv(const hep_hist_t *h, FILE *out) {
  fprintf(out, "var,hist,bin,sumw,sumw2,sumwx\n");
  for (size_t v = 0u; v < h->n_vars; ++v) {
    for (size_t hi = 0u; hi < h->n_hists; ++hi) {
      for (size_t b = 0u; b < h->n_bins; ++b) {
        const size_t base = hep_hist_offset(h, v, hi, b, 0u);
        const double sw  = h->data[base + 0u];
        const double sw2 = h->data[base + 1u];
        const double swx = h->data[base + 2u];
        if (sw != 0.0 || sw2 != 0.0 || swx != 0.0) {
          fprintf(out, "%zu,%zu,%zu,%.6f,%.6f,%.6f\n", v, hi, b, sw, sw2, swx);
        }
      }
    }
  }
}

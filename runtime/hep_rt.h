/* C view of the kernels emitted by `HEP.MLIR.LowerAnalysis`, after lowering
 * with `llvm.emit_c_interface`: every memref argument is passed as a pointer
 * to a strided descriptor.
 *
 *   void _mlir_ciface_<name>(column_1*, ..., column_n*, hep_col_f64 *weight,
 *                            int64_t begin, int64_t end, hep_hist *hist,
 *                            hep_cutflow *cutflow);
 *
 * Columns follow schema order (hep_col_f64 for num, hep_col_u8 for bool). A
 * collection column is its offsets (hep_col_i64, one more entry than there are
 * events: event i owns [offsets[i], offsets[i+1])) followed by one flat array
 * per field. The offsets must be non-decreasing and within the field arrays.
 * The kernel adds into `hist`, laid out [vars][hists][bins][3] with the last
 * axis (sumw, sumw2, sumwx), and into `cutflow`, laid out [vars][cuts][4] with
 * the last axis (passN, failN, passW, failW). Cut rows are in the order of
 * `HEP.Backend.Cutflow.cutSites`. The two buffers must not overlap.
 * It runs over the events `begin` to `end`, without the last.
 *
 * An event may own any number of objects. The kernel reads the first ones, up to
 * the maximum that the schema gives the collection. How many events have more is
 * counted by
 *   void _mlir_ciface_<name>_truncated(hep_col_i64 *offsets_1, ...,
 *                                      int64_t begin, int64_t end,
 *                                      hep_col_i64 *counts);
 * which takes the offsets of each collection and adds to one count for each, all
 * in schema order. It is there if the schema has a collection, and is the same
 * for all analyses on a schema, so one call for each range of events is enough.
 * `emitCollections` (`HEP.MLIR.Truncated`) gives the names and the maxima as C
 * arrays, for `hep_report_truncated`.
 *
 * After filling and merging, call the analysis's finalize function
 *   void _mlir_ciface_<finalize>(hep_hist *hist, hep_cutflow *cutflow);
 * which copies the nominal slot into the variation slots the kernel skips. */
#ifndef HEP_RT_H
#define HEP_RT_H

#include <stdint.h>
#include <stdio.h>

typedef struct {
  double *allocated, *aligned;
  int64_t offset, size[1], stride[1];
} hep_col_f64;

typedef struct {
  uint8_t *allocated, *aligned;
  int64_t offset, size[1], stride[1];
} hep_col_u8;

typedef struct {
  int64_t *allocated, *aligned;
  int64_t offset, size[1], stride[1];
} hep_col_i64;

typedef struct {
  double *allocated, *aligned;
  int64_t offset, size[4], stride[4];
} hep_hist;

typedef struct {
  double *allocated, *aligned;
  int64_t offset, size[3], stride[3];
} hep_cutflow;

static inline hep_col_f64 hep_f64(const double *data, int64_t n) {
  hep_col_f64 c = {(double *)data, (double *)data, 0, {n}, {1}};
  return c;
}

static inline hep_col_u8 hep_u8(const uint8_t *data, int64_t n) {
  hep_col_u8 c = {(uint8_t *)data, (uint8_t *)data, 0, {n}, {1}};
  return c;
}

static inline hep_col_i64 hep_i64(const int64_t *data, int64_t n) {
  hep_col_i64 c = {(int64_t *)data, (int64_t *)data, 0, {n}, {1}};
  return c;
}

static inline hep_hist hep_hist_of(double *data, int64_t vars, int64_t hists,
                                   int64_t bins) {
  hep_hist h = {data, data, 0,
                {vars, hists, bins, 3},
                {hists * bins * 3, bins * 3, 3, 1}};
  return h;
}

static inline hep_cutflow hep_cutflow_of(double *data, int64_t vars,
                                         int64_t cuts) {
  hep_cutflow c = {data, data, 0, {vars, cuts, 4}, {cuts * 4, 4, 1}};
  return c;
}

/* One line for each collection of which events were truncated. `names` ends with a
 * null pointer. Returns the number of lines. */
static inline int hep_report_truncated(FILE *to, const char *const *names,
                                       const int64_t *maxima,
                                       const int64_t *counts, int64_t events) {
  int lines = 0;
  for (int k = 0; names[k]; ++k)
    if (counts[k] != 0) {
      fprintf(to, "%lld of %lld events have more than %lld %s; the rest of them were not read\n",
              (long long)counts[k], (long long)events, (long long)maxima[k], names[k]);
      ++lines;
    }
  return lines;
}

#endif /* HEP_RT_H */

/* The timings of `trial_kernel.c`, beside today's kernels for the same analysis
 * and maxima. */
#define OLD(name, S)                                                         \
  void _mlir_ciface_##name(S##_TYPES, int64_t, int64_t, hep_hist *, hep_cutflow *); \
  static void old_##name(hep_hist *h, hep_cutflow *c) {                      \
    S##_COLUMNS _mlir_ciface_##name(S##_ARGS, 0, ev.n, h, c);                \
  }
OLD(demo, TOY) OLD(edge, TOY) OLD(split, TOY) OLD(flat, TOY) OLD(twice, TOY)
OLD(calib, TOY) OLD(jets, JET) OLD(coarse, JET) OLD(bound, JET) OLD(moved, JET)
OLD(good, JET) OLD(jets3, JET) OLD(coarse3, JET) OLD(bound3, JET) OLD(good3, JET)
OLD(good7, JET) OLD(both, BOTH)

static const struct {
  const char *name;
  void (*run)(hep_hist *, hep_cutflow *);
} olds[] = {{"demo", old_demo},   {"edge", old_edge},     {"split", old_split},
            {"flat", old_flat},   {"twice", old_twice},   {"calib", old_calib},
            {"jets", old_jets},   {"coarse", old_coarse}, {"bound", old_bound},
            {"moved", old_moved}, {"good", old_good},
            {"jets3", old_jets3}, {"coarse3", old_coarse3}, {"bound3", old_bound3},
            {"good3", old_good3}, {"good7", old_good7},   {"both", old_both}};

static double now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec + 1e-9 * t.tv_nsec;
}

static int by_value(const void *a, const void *b) {
  double x = *(const double *)a, y = *(const double *)b;
  return (x > y) - (x < y);
}

enum { ROUNDS = 15 };

/* `n` events of 0 to `most` jets. The medians of alternating runs. */
static int time_all(int64_t n, int most) {
  srand(7);
  double *pt = malloc(8 * n), *nj = malloc(8 * n), *w = malloc(8 * n), *met = malloc(8 * n);
  uint8_t *trig = malloc(n), *barrel = malloc(n);
  int64_t *off = malloc(8 * (n + 1)), m = 0;
  for (int64_t i = 0; i < n; ++i) {
    pt[i] = (rand() % 1400) * .25, nj[i] = rand() % 12, w[i] = (1 + rand() % 8) * .25;
    met[i] = (rand() % 800) * .25, trig[i] = rand() % 4 != 0, barrel[i] = rand() % 2;
    off[i] = m, m += rand() % (most + 1);
  }
  off[n] = m;
  double *jpt = malloc(8 * m);
  uint8_t *btag = malloc(m);
  for (int64_t j = 0; j < m; ++j) jpt[j] = (rand() % 800) * .25, btag[j] = rand() % 3 == 0;
  ev.n = n, ev.objects = m, ev.pt = pt, ev.njets = nj, ev.toy_weight = ev.jet_weight = w;
  ev.toy_trig = ev.jet_trig = trig, ev.barrel = barrel, ev.met = met, ev.jet_pt = jpt;
  ev.offsets = off, ev.btag = btag;
  int64_t *mu_off = malloc(8 * (n + 1)), mus = 0;
  for (int64_t i = 0; i < n; ++i) mu_off[i] = mus, mus += rand() % 5;
  mu_off[n] = mus;
  double *mu_pt = malloc(8 * mus + 8);
  for (int64_t j = 0; j < mus; ++j) mu_pt[j] = (rand() % 800) * .25;
  ev.muons = mus, ev.muon_offsets = mu_off, ev.muon_pt = mu_pt;

  for (size_t k = 0; k < sizeof trials / sizeof *trials; ++k) {
    const trial *t = &trials[k];
    size_t o;
    for (o = 0; o < sizeof olds / sizeof *olds; ++o)
      if (!strcmp(olds[o].name, t->name)) break;
    int has = o < sizeof olds / sizeof *olds;
    double *out = calloc(t->outs, 8), *old = calloc(t->outs, 8), a[ROUNDS], b[ROUNDS] = {0};
    hep_hist h = hep_hist_of(old, t->vars, t->hists, t->bins);
    hep_cutflow c = hep_cutflow_of(old + t->vars * t->hists * t->bins * 3, t->vars, t->cuts);
    for (int r = 0; r < ROUNDS; ++r) {
      double t0 = now();
      t->run(0, n, out, t->outs, t->inputs);
      double t1 = now();
      if (has) olds[o].run(&h, &c);
      double t2 = now();
      a[r] = (t1 - t0) / n * 1e9, b[r] = (t2 - t1) / n * 1e9;
    }
    qsort(a, ROUNDS, 8, by_value), qsort(b, ROUNDS, 8, by_value);
    printf("%-10s trial %7.1f [%.1f-%.1f]", t->name, a[ROUNDS / 2], a[1], a[ROUNDS - 2]);
    if (has)
      printf("   today %7.1f [%.1f-%.1f]   trial/today %.2f", b[ROUNDS / 2], b[1],
             b[ROUNDS - 2], a[ROUNDS / 2] / b[ROUNDS / 2]);
    printf("  ns/event\n");
    fflush(stdout);
    free(out), free(old);
  }
  return 0;
}

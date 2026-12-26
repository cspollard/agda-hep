/* Timing harness for `trial_kernel.c`. */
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

/* `n` events of 0 to `most` jets. The medians of ROUNDS runs. */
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
    double *out = calloc(t->outs, 8), a[ROUNDS];
    for (int r = 0; r < ROUNDS; ++r) {
      double t0 = now();
      t->run(0, n, out, t->outs, t->inputs);
      double t1 = now();
      a[r] = (t1 - t0) / n * 1e9;
    }
    qsort(a, ROUNDS, 8, by_value);
    printf("%-10s %7.1f [%.1f-%.1f]  ns/event\n", t->name, a[ROUNDS / 2], a[1], a[ROUNDS - 2]);
    fflush(stdout);
    free(out);
  }
  return 0;
}

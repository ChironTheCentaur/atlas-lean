/* Subdivision-tree search of gen_fexcut.py, field by field instead of on packed integers: the box-chart kit's
   scripts/jaswal_ladder/generators/treesearch.c with the `spread` split axis (parameter `spread`)
   and depths above 62 added.
   Same order, same leaves, same box count as the Python `search`; `--engine both` compares the two.
   Coefficients are kept with their offset (z + 2^B >= 0). A child coefficient is floor (up = 0) or ceil (up = 1) of
   sum_i C(k,i) f_i / 2^k, which is what the packed `halve` computes (Cfg.Good: no field overflows).
   Nothing here is trusted: Lean's kernel re-checks every tree with PackedBernstein.check. */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 u128;
typedef __int128 i128;
#ifdef WIDE                     /* coefficients in 128 bits, for B up to 64 */
typedef __int128 V;
#else
typedef int64_t V;
#endif
#define NYMAX 4
#define BMAX (sizeof(V) == 8 ? 60 : 64)
typedef struct {
  int n[3], N, B, W, maxdepth, live[3], nlive, stopfails, spread, deepest;
  int64_t maxboxes, boxes, cP, cG, cM, fail, nf, path, fd[8], fp[8];   /* first failing boxes: depth, turns (bit d = 1: right at depth d; d < 62) */
  V **bx, **by;           /* two child slots per depth; y holds ny nets, one after the other */
  int ny;
  void *w;
  int64_t *out; int64_t len, cap; int err;
} S;

#define HALVE(NAME, T) \
static void NAME(S *s, const V *x, int ax, int up, V *l, V *r) { \
  int n = s->n[ax], st = 1, d = n - 1; for (int a = ax + 1; a < 3; a++) st *= s->n[a]; \
  int blk = n * st; T *w = (T *)s->w; \
  for (int o = 0; o < s->N; o += blk) { \
    for (int i = 0; i < blk; i++) w[i] = (T)x[o + i]; \
    for (int i = 0; i < st; i++) { l[o + i] = x[o + i]; r[o + d * st + i] = x[o + d * st + i]; } \
    for (int k = 1; k <= d; k++) { \
      int m = (n - k) * st; T c = up ? (((T)1 << k) - 1) : 0; \
      for (int i = 0; i < m; i++) w[i] += w[i + st]; \
      for (int i = 0; i < st; i++) { \
        l[o + k * st + i] = (V)((w[i] + c) >> k); \
        r[o + (d - k) * st + i] = (V)((w[(d - k) * st + i] + c) >> k); } } } }
#ifndef WIDE
HALVE(halve64, uint64_t)
#endif
HALVE(halve128, u128)

static void put(S *s, int64_t v) {
  if (s->len == s->cap) { s->cap = s->cap ? 2 * s->cap : 4096; s->out = realloc(s->out, s->cap * sizeof(int64_t)); }
  s->out[s->len++] = v;
}

/* simplest rational in [a/b, c/d], all positive or a = 0 */
static void simplest(i128 a, i128 b, i128 c, i128 d, i128 *p, i128 *q) {
  i128 n = a / b;
  if (a % b == 0) { *p = n; *q = 1; return; }
  if ((n + 1) * d <= c) { *p = n + 1; *q = 1; return; }
  i128 rp, rq; simplest(d, c - n * d, b, a - n * b, &rp, &rq);
  *p = n * rp + rq; *q = rp;
}

/* a * d < c * b for 0 <= a, b, c, d < 2^66: 256-bit products */
static void mul(u128 a, u128 b, u128 *h, u128 *l) {
  const u128 M = ~(uint64_t)0; u128 p = (a & M) * (b & M), q = (a >> 64) * (b & M), r = (a & M) * (b >> 64);
  u128 t = (p >> 64) + (q & M) + (r & M); *l = (t << 64) | (p & M); *h = (a >> 64) * (b >> 64) + (q >> 64) + (r >> 64) + (t >> 64);
}
static int lt(u128 a, u128 b, u128 c, u128 d) {
  if (!((a | b | c | d) >> 63)) return a * d < c * b;
  u128 h, l, H, L; mul(a, d, &h, &l); mul(c, b, &H, &L); return h < H || (h == H && l < L);
}

static int leafM(S *s, const V *x, const V *y, int64_t *num, int64_t *den) {
  i128 O = (i128)1 << s->B; i128 a = 0, b = 1, c = 0, d = 0;     /* lo = a/b, hi = c/d (d = 0: none) */
  for (int i = 0; i < s->N; i++) {
    i128 u = x[i] - O, v = y[i] - O;
    if (v > 0) { if (u < 0) return 0; if (!d || lt(u, v, c, d)) { c = u; d = v; } }
    else if (v < 0) { if (u < 0 && lt(a, b, -u, -v)) { a = -u; b = -v; } }
    else if (u < 0) return 0;
  }
  if (d && lt(c, d, a, b)) return 0;
  if (!d) { c = a + b; d = b; }
  i128 p, q; simplest(a, b, c, d, &p, &q);
  i128 K = (i128)1 << (s->B + 2), lim = (i128)1 << (s->W - 1 < 126 ? s->W - 1 : 126);
  if (p >> 60 || q >> 60) { if (s->W > s->B + 60) s->err = 1; return 0; }   /* else outside lim anyway */
  if (!(q * O + p * (K - O) < lim)) return 0;
  for (int i = 0; i < s->N; i++) if (q * (x[i] - O) - p * (y[i] - O) < 0) return 0;
  *num = (int64_t)p; *den = (int64_t)q; return 1;
}

/* the live axis along which the row's net changes most between neighbours (gen_fexcut.py pick_axis) */
static int spread_axis(S *s, const V *x) {
  int ba = s->live[0]; V best = -1;
  for (int k = 0; k < s->nlive; k++) {
    int a = s->live[k], n = s->n[a], st = 1; V m = 0;
    for (int b = a + 1; b < 3; b++) st *= s->n[b];
    for (int o = 0; o < s->N; o += n * st) for (int i = 0; i < (n - 1) * st; i++) {
      V d = x[o + i + st] - x[o + i]; if (d < 0) d = -d; if (d > m) m = d; }
    if (m > best) { best = m; ba = a; } }
  return ba;
}

/* tokens: 0 P; 1 then, for each constraint net, 0 (does not close the box), 1 (G) or 2 num den (M); 3+ax node.
   The box closes if one net closes it; the others are tried so that whole subtrees can use a single net. */
static void go(S *s, const V *x, const V *y, int depth) {
  V O = (V)1 << s->B; int64_t num, den; int i;
  s->boxes++; if (depth > s->deepest) s->deepest = depth;
  for (i = 0; i < s->N && x[i] >= O; i++) ;
  if (i == s->N) { s->cP++; put(s, 0); return; }
  int64_t kd[NYMAX], nu[NYMAX], de[NYMAX]; int ok = 0;
  for (int e = 0; e < s->ny; e++) {
    const V *ye = y + (int64_t)e * s->N; kd[e] = 0;
    for (i = 0; i < s->N && ye[i] < O; i++) ;
    if (i == s->N) kd[e] = 1; else if (leafM(s, x, ye, &num, &den)) { kd[e] = 2; nu[e] = num; de[e] = den; }
    if (kd[e] && !ok) { ok = 1; if (kd[e] == 1) s->cG++; else s->cM++; } }
  if (ok) {
    put(s, 1);
    for (int e = 0; e < s->ny; e++) { put(s, kd[e]); if (kd[e] == 2) { put(s, nu[e]); put(s, de[e]); } }
    return; }
  if (depth >= s->maxdepth || s->boxes > s->maxboxes) {
    if (s->nf < 5) { s->fd[s->nf] = depth; s->fp[s->nf++] = s->path; }
    s->fail++; put(s, 0); return; }
  int ax = s->spread && s->nlive > 1 ? spread_axis(s, x) : s->live[depth % s->nlive];
  V *xl = s->bx[2 * depth], *xr = s->bx[2 * depth + 1], *yl = s->by[2 * depth], *yr = s->by[2 * depth + 1];
#ifndef WIDE
  if (s->B + 1 + s->n[ax] <= 63) { halve64(s, x, ax, 0, xl, xr); for (int e = 0; e < s->ny; e++) { int64_t q = (int64_t)e * s->N; halve64(s, y + q, ax, 1, yl + q, yr + q); } }
  else
#endif
  { halve128(s, x, ax, 0, xl, xr); for (int e = 0; e < s->ny; e++) { int64_t q = (int64_t)e * s->N; halve128(s, y + q, ax, 1, yl + q, yr + q); } }
  put(s, 3 + ax);
  go(s, xl, yl, depth + 1);
  if (s->stopfails && s->fail >= s->stopfails) return;     /* already a FAIL: no tree is used */
  if (depth < 62) s->path |= (int64_t)1 << depth;
  go(s, xr, yr, depth + 1);
  if (depth < 62) s->path &= ~((int64_t)1 << depth);
}

/* st: boxes P G M fail, number of recorded fails, (depth, turns) of each, st[16] the largest depth; returns the token count, -1 if B is out of range or a multiplier overflowed */
int64_t tree_search(const V *x, const V *y, const int *n, int B, int W, int maxdepth, int64_t maxboxes,
                    int stopfails, int ny, int spread, int64_t *st, int64_t **out) {
  S s; memset(&s, 0, sizeof s);
  if (ny < 1 || ny > NYMAX || maxdepth > 250 || B > BMAX || W > 127 || W < B + 4) return -1;
  s.N = n[0] * n[1] * n[2]; s.B = B; s.W = W; s.maxdepth = maxdepth; s.maxboxes = maxboxes; s.stopfails = stopfails; s.ny = ny; s.spread = spread;
  for (int a = 0; a < 3; a++) { s.n[a] = n[a]; if (n[a] > 1) s.live[s.nlive++] = a; if (B + 1 + n[a] > 127) return -1; }
  if (!s.nlive) return -1;
  int D = 2 * (maxdepth + 1); s.bx = malloc(D * sizeof(void *)); s.by = malloc(D * sizeof(void *));
  for (int i = 0; i < D; i++) { s.bx[i] = malloc(s.N * sizeof(V)); s.by[i] = malloc(ny * (size_t)s.N * sizeof(V)); }
  s.w = aligned_alloc(64, ((size_t)s.N * 16 + 63) / 64 * 64);
  go(&s, x, y, 0);
  for (int i = 0; i < D; i++) { free(s.bx[i]); free(s.by[i]); }
  free(s.bx); free(s.by); free(s.w);
  st[0] = s.boxes; st[1] = s.cP; st[2] = s.cG; st[3] = s.cM; st[4] = s.fail; st[5] = s.nf; st[16] = s.deepest;
  for (int i = 0; i < s.nf; i++) { st[6 + 2 * i] = s.fd[i]; st[7 + 2 * i] = s.fp[i]; }
  if (s.err) { free(s.out); return -1; }
  *out = s.out; return s.len;
}
void tree_free(int64_t *p) { free(p); }

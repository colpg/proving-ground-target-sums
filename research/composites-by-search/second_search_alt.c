/* indep.c: the reviewer's own search, written from scratch, NOT derived from wide_search.c.

   Question: can 1 .. m be 3-coloured so that no colour class holds distinct numbers summing to n?

   Differences in style from wide_search.c, on purpose:
     - the state per colour is the FORWARD set reach[c] = { s in 0..n : some set of distinct numbers of colour c sums to s }
       (shift UP on joining), not the backward "need" set;
     - colour symmetry is broken by first use only (a number may open colour k only when colours 0..k-1 are in use),
       not by comparing states;
     - mode 0: static order m, m-1, ..., 1, no look-ahead at all (the plain search);
       mode 1: static order m, m-1, ..., 1, with the look-ahead "some unplaced number has no colour left";
       mode 2: next number = an unplaced number with the fewest colours left (ties: the largest), with the same look-ahead;
       mode 3: static order 1, 2, ..., m, no look-ahead;
       mode 4: the branching RULE of wide_search.c (a number with one colour left first, the largest such, else the
               largest unplaced), so that node counts can be compared with it; the state is still the forward set,
               the forbidden sets are obtained by MIRRORING it (bit y <- bit n - y) with a bit reversal, and colour
               symmetry is still by first use. Added after the first runs; modes 0..3 are unchanged.
   Usage: indep n m mode [nodelimit]     Output: n m status nodes [colouring]   (1 found, 0 none exists, 2 limit) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
#define MW 65
#define MM 1100
static int n, m, W, mode;
static unsigned long long nodes, limit = ~0ULL;
static u64 reach[MM + 2][3][MW];
static int colr[MM + 2];
static char placed[MM + 2];

static inline int getbit(const u64 *v, int s) { return (int)((v[s / 64] >> (s % 64)) & 1u); }

/* dst = src OR (src shifted up by x), kept to bits 0..n */
static void up_or(u64 *dst, const u64 *src, int x) {
    for (int i = 0; i < W; i++) dst[i] = src[i];
    for (int s = 0; s + x <= n; ) {                    /* word-at-a-time over source bits s.. */
        int sw = s / 64, sb = s % 64;
        int t = s + x, tw = t / 64, tb = t % 64;
        int take = 64 - (sb > tb ? sb : tb);            /* bits that fit both the source word and the target word */
        if (s + take - 1 + x > n) take = n - x - s + 1;
        u64 mask = take == 64 ? ~(u64)0 : ((((u64)1) << take) - 1);
        u64 chunk = (src[sw] >> sb) & mask;
        dst[tw] |= chunk << tb;
        s += take;
    }
}

static u64 fb[MM + 2][3][MW];      /* mode 4: fb[d][c] bit y = reach[d][c] bit n - y */
static u64 unp[MM + 2][MW];        /* mode 4: unplaced numbers */
static inline u64 rev64(u64 x) {
    x = ((x >> 1) & 0x5555555555555555ULL) | ((x & 0x5555555555555555ULL) << 1);
    x = ((x >> 2) & 0x3333333333333333ULL) | ((x & 0x3333333333333333ULL) << 2);
    x = ((x >> 4) & 0x0F0F0F0F0F0F0F0FULL) | ((x & 0x0F0F0F0F0F0F0F0FULL) << 4);
    return __builtin_bswap64(x);
}
static void mirror(u64 *dst, const u64 *src) {           /* dst bit y = src bit n - y, for y in 0..n */
    u64 R[MW + 1];
    for (int i = 0; i < W; i++) R[i] = rev64(src[W - 1 - i]);
    R[W] = 0;
    int sh = 63 - (n % 64);
    for (int i = 0; i < W; i++) dst[i] = sh ? ((R[i] >> sh) | (R[i + 1] << (64 - sh))) : R[i];
}
static int top(const u64 *v) { for (int i = W - 1; i >= 0; i--) if (v[i]) return 64 * i + 63 - __builtin_clzll(v[i]); return -1; }
static int low(const u64 *v) { for (int i = 0; i < W; i++) if (v[i]) return 64 * i + __builtin_ctzll(v[i]); return -1; }
static int go4(int d, int used) {
    if (++nodes > limit) return 2;
    const u64 *f0 = fb[d][0], *f1 = fb[d][1], *f2 = fb[d][2], *u = unp[d];
    u64 one[MW]; int any = 0, anyone = 0;
    for (int i = 0; i < W; i++) if (u[i] & f0[i] & f1[i] & f2[i]) return 0;          /* a number with no colour left */
    for (int i = 0; i < W; i++) {
        one[i] = u[i] & ((f0[i] & f1[i]) | (f0[i] & f2[i]) | (f1[i] & f2[i]));        /* numbers with one colour left */
        any |= u[i] != 0; anyone |= one[i] != 0;
    }
    if (!any) return 1;
    int x = anyone ? low(one) : top(u);      /* indep_alt.c: the SMALLEST number with one colour left first: another tree */
    int maxc = used < 3 ? used + 1 : 3;
    for (int c = 0; c < maxc; c++) {
        if (getbit(reach[d][c], n - x)) continue;
        for (int j = 0; j < 3; j++) if (j != c) { memcpy(reach[d + 1][j], reach[d][j], (size_t)W * sizeof(u64)); memcpy(fb[d + 1][j], fb[d][j], (size_t)W * sizeof(u64)); }
        up_or(reach[d + 1][c], reach[d][c], x); mirror(fb[d + 1][c], reach[d + 1][c]);
        memcpy(unp[d + 1], u, (size_t)W * sizeof(u64)); unp[d + 1][x / 64] &= ~((u64)1 << (x % 64));
        colr[x] = c;
        int r = go4(d + 1, c == used ? used + 1 : used);
        if (r) return r;
    }
    return 0;
}

static int allowed(int d, int c, int x) { return !getbit(reach[d][c], n - x); }

static int go(int d, int used) {
    if (++nodes > limit) return 2;
    if (d == m) return 1;
    int x = -1;
    if (mode == 0) x = m - d;
    else if (mode == 3) x = d + 1;
    else {
        int best = 4;
        for (int y = m; y >= 1; y--) {
            if (placed[y]) continue;
            int t = n - y;
            int cnt = !getbit(reach[d][0], t) + !getbit(reach[d][1], t) + !getbit(reach[d][2], t);
            if (cnt == 0) return 0;                     /* y can never be placed: the sets only grow */
            if (mode == 2 && cnt < best) { best = cnt; x = y; }
        }
        if (mode == 1) x = m - d;
    }
    int maxc = used < 3 ? used + 1 : 3;
    for (int c = 0; c < maxc; c++) {
        if (!allowed(d, c, x)) continue;
        for (int j = 0; j < 3; j++) if (j != c) memcpy(reach[d + 1][j], reach[d][j], (size_t)W * sizeof(u64));
        up_or(reach[d + 1][c], reach[d][c], x);
        colr[x] = c; placed[x] = 1;
        int r = go(d + 1, c == used ? used + 1 : used);
        placed[x] = 0;
        if (r) return r;
    }
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: indep n m mode [limit]\n"); return 2; }
    n = atoi(argv[1]); m = atoi(argv[2]); mode = atoi(argv[3]); if (argc > 4) limit = strtoull(argv[4], 0, 10);
    if (n < 1 || n > 4095 || m < 0 || m > 1024 || m >= n || mode < 0 || mode > 4) { fprintf(stderr, "out of range\n"); return 2; }
    W = n / 64 + 1;
    for (int c = 0; c < 3; c++) reach[0][c][0] = 1;      /* the empty sum */
    int r;
    if (mode == 4) { for (int c = 0; c < 3; c++) mirror(fb[0][c], reach[0][c]); for (int x = 1; x <= m; x++) unp[0][x / 64] |= (u64)1 << (x % 64); r = go4(0, 0); }
    else r = go(0, 0);
    printf("%d %d %d %llu", n, m, r, nodes);
    if (r == 1) { printf(" "); for (int x = 1; x <= m; x++) printf("%d", colr[x]); }
    printf("\n");
    return 0;
}

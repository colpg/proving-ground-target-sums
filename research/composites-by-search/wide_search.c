/* wide_search.c: the exhaustive search of prefix_search.c for targets of any size up to 4095, with bitsets of several words.

   Question: can the numbers 1 .. m be given 3 colours so that no colour class holds DISTINCT numbers summing to n?

   For colour c, need[c] is the set of t in 0 .. n such that the class of c already holds distinct numbers summing to
   n - t (it starts as {n}: the empty sum). A number x may join colour c exactly when x is not in need[c]. Joining:
   need[c] becomes need[c] together with need[c] shifted down by x.

   Search, depth first, each pruning exact:
     P1  an unplaced number that is in need[] of all three colours has no colour left: no completion.
     P2  two colours with the same need[] are interchangeable for what is still to be placed: try one of them.
   Order: a number with exactly one colour left first (the largest such), else the largest unplaced number.

   Usage: wide_search n m [nodelimit [trace]]
   Output: n m status nodes [colouring]     status 1 = a colouring (digit i = colour of i), 0 = exhausted, none
                                            exists, 2 = node limit reached.
   Build: cc -O2 -o wide_search wide_search.c */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define MAXW 64                                 /* 64 words: targets up to 4095 */
#define MAXM 1024
static int n, m, W;
static unsigned long long nodes, limit;
static int col[MAXM + 1];
static uint64_t trace = 1469598103934665603ULL;      /* a hash of every choice made, in order: for comparing two implementations */
static uint64_t st[MAXM + 2][3][MAXW];          /* need[] at each depth */
static uint64_t un[MAXM + 2][MAXW];             /* unplaced numbers at each depth */

static inline int test(const uint64_t *v, int x) { return (v[x >> 6] >> (x & 63)) & 1; }
static void shr_or(uint64_t *dst, const uint64_t *src, int x) {          /* dst = src | (src >> x) */
    int ws = x >> 6, bs = x & 63;
    for (int i = 0; i < W; i++) {
        uint64_t lo = (i + ws < W) ? src[i + ws] : 0, hi = (i + ws + 1 < W) ? src[i + ws + 1] : 0;
        dst[i] = src[i] | (bs ? ((lo >> bs) | (hi << (64 - bs))) : lo);
    }
}
static int highest(const uint64_t *v) {                                   /* the largest member, or -1 */
    for (int i = W - 1; i >= 0; i--) if (v[i]) return 64 * i + 63 - __builtin_clzll(v[i]);
    return -1;
}

static int dfs(int d) {
    if (++nodes > limit) return 2;
    uint64_t (*need)[MAXW] = st[d]; uint64_t *u = un[d];
    uint64_t two[MAXW]; int any = 0, anytwo = 0;
    for (int i = 0; i < W; i++) {
        uint64_t a = need[0][i], b = need[1][i], c = need[2][i];
        if (u[i] & a & b & c) return 0;                                  /* P1 */
        two[i] = ((a & b) | (a & c) | (b & c)) & u[i];
        any |= (u[i] != 0); anytwo |= (two[i] != 0);
    }
    if (!any) return 1;
    int x = anytwo ? highest(two) : highest(u);
    for (int k = 0; k < 3; k++) {
        if (test(need[k], x)) continue;                                   /* x would complete n in colour k */
        int dup = 0;
        for (int j = 0; j < k; j++) if (!memcmp(need[j], need[k], W * sizeof(uint64_t))) dup = 1;   /* P2 */
        if (dup) continue;
        for (int j = 0; j < 3; j++) if (j != k) memcpy(st[d + 1][j], need[j], W * sizeof(uint64_t));   /* only the W words in use */
        shr_or(st[d + 1][k], need[k], x);
        memcpy(un[d + 1], u, W * sizeof(uint64_t)); un[d + 1][x >> 6] &= ~((uint64_t)1 << (x & 63));
        col[x] = k; trace = (trace ^ (uint64_t)(4 * x + k)) * 1099511628211ULL;
        int r = dfs(d + 1);
        if (r) return r;
    }
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: wide_search n m [nodelimit]\n"); return 2; }
    n = atoi(argv[1]); m = atoi(argv[2]); limit = argc > 3 ? strtoull(argv[3], 0, 10) : ~0ULL;
    if (n < 1 || n > 64 * MAXW - 1 || m < 0 || m > MAXM || m >= n) { fprintf(stderr, "out of range\n"); return 2; }
    W = n / 64 + 1;
    memset(st[0], 0, sizeof st[0]); memset(un[0], 0, sizeof un[0]);
    for (int k = 0; k < 3; k++) st[0][k][n >> 6] |= (uint64_t)1 << (n & 63);
    for (int x = 1; x <= m; x++) un[0][x >> 6] |= (uint64_t)1 << (x & 63);
    int r = dfs(0);
    printf("%d %d %d %llu", n, m, r, nodes);
    if (r == 1) { printf(" "); for (int x = 1; x <= m; x++) printf("%d", col[x]); }
    if (argc > 4) printf(" trace %llu", (unsigned long long)trace);          /* a fourth argument, whatever it is, asks for the hash */
    printf("\n");
    return 0;
}

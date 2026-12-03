/* prefix_search.c: an exhaustive search, no SAT solver. Written by a reviewing agent during the review of the note
   research/prefix-criterion.md, to check the boundaries of its table by other means than the solver that found them.

   Question: can 1..m be given 3 colours so that no colour class holds DISTINCT numbers summing to n?

   Representation.  For colour c, need[c] is a set of numbers t in 0..n: t is in need[c] exactly when the class
   of c already holds distinct numbers summing to n - t  (so need[c] starts as {n}: the empty sum).
   A number x may join colour c exactly when x is not in need[c]  (otherwise n - x is a sum of the class, and
   x is new to the class, so the class would sum to n).  Joining: every sum s becomes also s + x, that is
   every t in need[c] gives also t - x when t - x >= 0; t - x = 0 cannot happen, since x was not in need[c].

   Search: depth first over ALL ways to place the unplaced numbers.  Prunings, each exact:
     P1  an unplaced number that is in need[] of all three colours has no colour: this branch has no completion.
     P2  two colours with the same need[] are interchangeable for everything still to be placed: try one.
   Order (argument `order`):
     0  always the smallest unplaced number                      (static order 1,2,3,...)
     1  first a number with exactly one colour left (smallest such), else the smallest unplaced
     2  first a number with exactly one colour left (largest such), else the LARGEST unplaced
   Build: cc -O2 -o prefix_search prefix_search.c        (needs a compiler with unsigned __int128, such as gcc or clang)
   Usage: prefix_search n m order [nodelimit [K]]        (targets up to 126)
   Output: n m order status nodes [colouring]    status 1 = a colouring (printed, digit i = colour of i),
                                                 status 0 = exhausted, none exists, status 2 = node limit hit. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 u128;

static int n, m, order;
static unsigned long long nodes, limit;
static int col[130];

static inline int lowbit(u128 v) {
    unsigned long long lo = (unsigned long long)v;
    if (lo) return __builtin_ctzll(lo);
    return 64 + __builtin_ctzll((unsigned long long)(v >> 64));
}
static inline int highbit(u128 v) {
    unsigned long long hi = (unsigned long long)(v >> 64);
    if (hi) return 127 - __builtin_clzll(hi);
    return 63 - __builtin_clzll((unsigned long long)v);
}

/* returns 1 if a full colouring was found (col[] filled), 0 if none, 2 if limit */
static int dfs(u128 a, u128 b, u128 c, u128 un) {
    if (++nodes > limit) return 2;
    if (!un) return 1;
    if (un & a & b & c) return 0;                                   /* P1 */
    u128 need[3] = {a, b, c};
    int x;
    if (order == 0) x = lowbit(un);
    else {
        /* numbers blocked in exactly two colours */
        u128 two = ((a & b) | (a & c) | (b & c)) & un;              /* blocked in >= 2; none is blocked in 3 here */
        if (two) x = (order == 1) ? lowbit(two) : highbit(two);
        else x = (order == 1) ? lowbit(un) : highbit(un);
    }
    u128 bit = (u128)1 << x;
    for (int k = 0; k < 3; k++) {
        if (need[k] & bit) continue;                                /* x would complete n in colour k */
        int dup = 0;
        for (int j = 0; j < k; j++) if (need[j] == need[k]) dup = 1; /* P2 */
        if (dup) continue;
        u128 nk = need[k] | (need[k] >> x);
        u128 s[3] = {a, b, c}; s[k] = nk;
        col[x] = k;
        int r = dfs(s[0], s[1], s[2], un & ~bit);
        if (r) return r;
    }
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: prefix_search n m order [nodelimit [K]]\n"); return 2; }
    n = atoi(argv[1]); m = atoi(argv[2]); order = atoi(argv[3]);
    limit = argc > 4 ? strtoull(argv[4], 0, 10) : ~0ULL;
    if (n < 1 || n > 126 || m < 0 || m > 126) { fprintf(stderr, "out of range\n"); return 2; }
    u128 start = (u128)1 << n, un = 0;
    for (int x = 1; x <= m; x++) un |= (u128)1 << x;
    int K = argc > 5 ? atoi(argv[5]) : 3;                           /* K = 2: the third colour is closed to every number */
    if (K != 2 && K != 3) { fprintf(stderr, "K is 2 or 3\n"); return 2; }
    int r = dfs(start, start, K == 3 ? start : ~(u128)0, un);
    printf("%d %d %d %d %llu", n, m, order, r, nodes);
    if (r == 1) { printf(" "); for (int x = 1; x <= m; x++) printf("%d", col[x]); }
    printf("\n");
    return 0;
}

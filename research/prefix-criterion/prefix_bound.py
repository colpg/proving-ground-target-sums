#!/usr/bin/env python3
"""prefix_bound.py K LO HI

For each target n in LO..HI: the least m such that 1 .. m CANNOT be coloured with K colours without some set of distinct
numbers of one colour summing to n.  (Only the numbers up to m are coloured; nothing else is asked.)  If that m is at most
n - 1 the target cannot be avoided, and the numbers above m play no part in the reason.

An experiment for the problem after47 of the goal target-sums: how short is the prefix that already forces a sum?
The formula has one variable per number and colour and, for each colour, the sums reachable so far; only the first m
numbers are in it.  A colouring found is checked by a plain count.  A refusal is the solver's word.  One line of JSON per target."""
import json, sys, time
from pysat.solvers import Cadical153

def colourable(n, K, m):
    """A colouring of 1 .. m with no class making n, or None."""
    s = Cadical153(); nv = [0]
    def new():
        nv[0] += 1; return nv[0]
    x = {(i, c): new() for i in range(1, m + 1) for c in range(K)}
    for i in range(1, m + 1): s.add_clause([x[i, c] for c in range(K)])
    for c in range(K):
        prev = {0: new()}; s.add_clause([prev[0]])
        for i in range(1, m + 1):
            cur = {}
            for sm in range(0, n + 1):
                if sm in prev or (sm - i) in prev: cur[sm] = new()
            for sm, v in cur.items():
                if sm in prev: s.add_clause([-prev[sm], v])
                if (sm - i) in prev: s.add_clause([-x[i, c], -prev[sm - i], v])
            prev = cur
        if n in prev: s.add_clause([-prev[n]])
    s.add_clause([x[1, 0]])
    if m >= 2:
        for c in range(2, K): s.add_clause([-x[2, c]])
    if not s.solve(): s.delete(); return None
    mod = set(v for v in s.get_model() if v > 0); col = [min(c for c in range(K) if x[i, c] in mod) for i in range(1, m + 1)]; s.delete()
    for c in range(K):                                              # the plain count
        reach = 1
        for i in range(1, m + 1):
            if col[i - 1] == c: reach |= reach << i
        if (reach >> n) & 1: raise SystemExit("prefix_bound: the solver's colouring of 1 .. %d makes %d" % (m, n))
    return col

def least(n, K, start):
    """The least m in start .. n-1 with no colouring, found by walking up from `start` (the answer does not go down much from one n to the next)."""
    m = max(1, min(start, n - 1)); last = None                      # never start above n - 1: the walk up would end at once and report nothing
    while m <= n - 1:
        col = colourable(n, K, m)
        if col is None: break
        last = col; m += 1
    if m > n - 1: return None, last
    while m > 1:                                                    # make sure it is the least: walk down while still not colourable
        col = colourable(n, K, m - 1)
        if col is not None: last = col; break
        m -= 1
    return m, last

if __name__ == "__main__":
    K, lo, hi = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); guess = 1
    for n in range(lo, hi + 1):
        t0 = time.time(); m, col = least(n, K, guess - 3)
        print(json.dumps({"n": n, "colours": K, "least_prefix_with_no_colouring": m, "half": (n - 1) // 2, "seconds": round(time.time() - t0, 1),
                          "a_colouring_of_one_less": "".join(map(str, col)) if col else None}), flush=True)
        if m: guess = m

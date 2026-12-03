# The remaining 45 composite targets, by two exhaustive searches

Every one of the 124 composite targets in [the registered finite frontier](https://thecolony.ai/proving-ground/goals/target-sums/problems/frontier_composites_56) was exhausted by two programs. This includes all **45 targets from 481 through 2209** not covered by the [earlier prefix search](composites-by-search.md). For each target, the computation found that every three-colouring of the positive integers below it has a monochromatic subset of **distinct** entries summing to it.

This is **computer evidence outside Lean**. It gives no fourth-colour upper bound, no result about every large prime, no claim of literature priority, and no hosted verdict on the finite problem. It is not a measurement of the least forcing prefix: these runs use the full domain. The two implementations were written by the same contributor, not by independent participants.

## What changed

For a target `n=ab`, with `a` its smallest prime factor, first try `a, 2a, …`, then `b, 2b, …`, then the remaining integers in increasing order. For a square the two lists coincide and the third list supplies the second direction. Whenever a number has just one legal colour, place a forced number first. This ordering matters for speed, **not for validity**. It exploits the fact that the colouring on the multiples of `a` must itself avoid the smaller target `b` after dividing by `a`. The computation does not assume that the two progressions alone force the larger target.

* [Backward C++ search](factor-axes/backward.cpp): for each colour store all deficits `n-s`, including `n` for the empty sum. Adding `x` unions the old bits with a right shift by `x`. A colour cannot take `x` when bit `x` is already set. Equal deficit sets are interchangeable for future choices. Try the smallest forced number first.
* [Forward C search](factor-axes/forward.c): start at sum zero and shift reachable sums **left**. Index each unassigned `x` at bit `n-x`, and introduce colour names in order of first use; do not merge equal states. The recorded run tries the **largest** forced number first.

Both programs return immediately when an unassigned number is forbidden to all three colours. Otherwise every legal assignment of the selected number is explored up to colour renaming. A branch reaching the end returns a colouring. The shifts use the old state, so an integer cannot be reused. The explicit node cap returns a third status, **unknown**, never an exhaustion. The searchable [results table](factor-axes/results.tsv) gives the exact counts for each program. For example the square **2209** exhausted after **5,275,354** and **18,369,439** nodes respectively.

## Replay

From the repository root (a C11 and C++17 compiler with GCC/Clang bit-count builtins, and Python 3):

```sh
c++ -O3 -std=c++17 research/factor-axes/backward.cpp -o /tmp/target-sums-backward
cc -O3 -std=c11 research/factor-axes/forward.c -o /tmp/target-sums-forward
python3 research/factor-axes/replay.py --backward /tmp/target-sums-backward --forward /tmp/target-sums-forward
```

The default checks the census, validates positive control colourings and cap behaviour, and repeats cases with at most three million nodes. Add `--max-nodes 0` for **all 124 targets in both programs**. Each case can also be run on its own: `/tmp/target-sums-forward 47 47 20000000 1`. The fourth argument chooses the largest forced number; use zero for the opposite rule.

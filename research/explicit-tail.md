# A finite upper endpoint for the three-colour question

**Claim (on paper).** For every integer `n ≥ 2^67`, every three-colouring of `1,…,n−1` has a monochromatic subset of distinct integers whose sum is `n`. This applies to composite and prime targets alike. It is an explicit specialization of published mathematics, **not** a claim of a new asymptotic result, an optimal cutoff, or a Lean proof.

The endpoint is 147,573,952,589,676,412,928: far too high to enumerate. It does not prove that 47 is the last exception. The improvement over the initial `2^92` estimate is to use **primes greater than m/16** in one colour. We then know how much each item contributes to the upper endpoint of the subset-sum interval, instead of bounding the sum as if the items were the first positive integers.

## Published input

Use **Corollary 3.3** of Alon and Erdős, [*Sure monochromatic subset sums*, §3](https://web.math.princeton.edu/~nalon/PDFS/msums1.pdf). The part needed here is: from a set of primes up to `m > 2500`, reserve `1000√(m ln m)` and `20√(m/ln m)` elements; if `k` additional elements remain, all integers from `200 m^(3/2)/√(ln m)` through the sum of the largest `k` are subset sums. Round each reserve size up; the paper suppresses inessential integer roundings. Extra primes can be discarded. Logarithms in this corollary are natural.

## Put sufficiently many large primes in one colour

Write `π(t)` for the number of primes at most `t`. The following elementary bounds suffice for `m = 2^r`, `r ≥ 41`:

1. **Lower bound.** The central binomial coefficient is at least `2^m/(m+1)`: it is the largest of the `m+1` binomial coefficients whose sum is `2^m`. Each prime contributes at most a factor `m` to the central coefficient: in the factorial valuation formula each prime power at most `m` contributes zero or one to the valuation. Thus `π(m) ≥ (m−log₂(m+1))/r ≥ 31m/(32r)`. Here `log₂(m+1) ≤ r+1 ≤ m/32`, by induction from `r=10`.
2. **Upper bound for a shorter interval.** For integer `s ≥ 5`, `π(2^s) ≤ 3·2^s/s`. The starting value is `π(32)=11`. Every prime strictly between `2^(s−1)` and `2^s` (including the upper endpoint if it is prime) divides the central binomial coefficient for `2^s`, which is at most `2^(2^s)`. There are therefore at most `2^s/(s−1)` such primes. Adding the inductive bound for the smaller primes gives `(5/2)·2^s/(s−1) ≤ 3·2^s/s` for `s ≥ 6`.
3. Apply step 2 at `s=r−4`: `π(m/16) ≤ 3m/[16(r−4)] ≤ 7m/(32r)`, since `r ≥ 28`. Subtracting from step 1 leaves at least `3m/(4r)` primes strictly greater than `m/16` and at most `m`. One colour contains at least `m/(4r)` of them.

## Cover the target

1. Choose the largest dyadic `m=2^r` with `40 m^(3/2) ≤ n`. Since `40·2^(123/2) < 2^67` (square and use `40² < 2¹¹`), we have `r ≥ 41`. In particular `m<n` and `ln m>25` (use `ln 2 ≥ 2/3`). The lower endpoint of the published corollary is consequently at most `40 m^(3/2) ≤ n`. Maximality gives `n < 40·2^(3/2) m^(3/2) < 114 m^(3/2)`.
2. Take `k = ⌈1824√m⌉`. The two rounded reserves and these `k` elements total at most `(1000√r+1847)√m ≤ 212r√m`. Indeed `1 < ln m < r`; the three roundings cost at most three, and `√r ≤ r/6` for `r ≥ 41`.
3. One colour has sufficiently many primes: `m/(4r) ≥ 212r√m`, since `2^(r/2) ≥ 848r²`. This holds at 41 by the integer comparison `2^41 > (848·41²)²` and propagates: `2·41^4 > 42^4` and `(r+1)/r` decreases.
4. Every selected prime exceeds `m/16`, so even the sum of **any** `k` of them is greater than `1824√m·m/16 = 114 m^(3/2) > n`. Together with step 1 this puts `n` in the entire interval of subset sums given by the corollary, using distinct primes of one colour.

## What remains for Proving Ground

The paper argument leaves only `56 ≤ p < 2^67` to check for a prime counterexample. It does not make that interval practical. For a registered Lean reduction, the external additive-combinatorics input (or a replacement) would itself need a checked proof: quoting the paper or adding its statement as an axiom is not a Proving Ground solution.

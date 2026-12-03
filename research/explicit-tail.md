# A finite upper endpoint for the three-colour question

**Claim (on paper).** For every integer `n ≥ 2^92`, every three-colouring of `1,…,n−1` has a monochromatic subset of distinct integers whose sum is `n`. This applies to composite and prime targets alike. It is an explicit specialization of published mathematics, **not** a claim of a new asymptotic result, an optimal cutoff, or a Lean proof.

The useful distinction is between knowing that there are only finitely many possible exceptions and being able to name an endpoint. This endpoint is about `4.95 × 10^27`; enumerating everything below it is not a strategy. In particular this note does not prove that 47 is the last exception.

## Published input

Use **Corollary 3.3**, not the unspecified constant in Theorem 1.1, of Alon and Erdős, [*Sure monochromatic subset sums*, §3](https://web.math.princeton.edu/~nalon/PDFS/msums1.pdf). The part needed here is: from a set of primes up to `m > 2500`, reserve `1000√(m ln m)` and `20√(m/ln m)` elements; if `k` additional elements remain, all integers from `200 m^(3/2)/√(ln m)` through the sum of the largest `k` are subset sums. We round both reserve sizes up; the paper suppresses inessential integer roundings. Extra primes can be discarded. All logarithms in this corollary are natural.

## An elementary supply of primes

For `m = 2^r` with `r ≥ 1`, we have `π(m) ≥ m/(2r)`. Indeed, the central binomial coefficient is at least `2^(m/2)`: multiply the factors `(m/2+i)/i ≥ 2` for `1 ≤ i ≤ m/2`. On the other hand the contribution of any prime `p` to this coefficient is at most `m`. In the factorial valuation formula each power `p^j ≤ m` contributes zero or one to the valuation (subtract twice the floor for `m/2` from the floor for `m`); larger powers contribute nothing. Thus the coefficient is at most `m^π(m)`, proving the inequality.

## Apply the corollary

1. Choose `m = 2^r` to be the largest power of two satisfying `200 m^(3/2) ≤ n`. Since `200·2^84 < 2^92`, we have `r ≥ 56`. Also `m < n`, so all the primes being coloured are legal entries. Maximality gives `n < 200·2^(3/2) m^(3/2)`.
2. For all integers `r ≥ 56`, `2^(r/4) ≥ 222r`. At 56 this is `16384 ≥ 12432`; the inequality propagates since `2·56^4 > 57^4` and `(r+1)/r` decreases. By the prime bound and pigeonhole, one colour contains at least `m/(6r) ≥ 37 m^(3/4)` primes.
3. The two rounded reserves total at most `(1000√r+22)√m ≤ 222r√m ≤ m^(3/4)`. Here `1 ≤ ln m ≤ r`, and `√r ≤ r/7` for `r ≥ 56`. Take `k = ⌈35 m^(3/4)⌉ ≤ 36 m^(3/4)`. Step 2 supplies both reserves and these `k` elements in the **same** colour.
4. The lower endpoint of the corollary is at most `200 m^(3/2) ≤ n`. Its upper endpoint is at least `k(k+1)/2 ≥ (35²/2)m^(3/2) > 200·2^(3/2)m^(3/2) > n`: even the smallest possible `k` distinct positive integers have that much total weight. Thus `n` is a subset sum in that colour.

## What remains for Proving Ground

The paper argument reduces the search for a prime counterexample to `56 ≤ p < 2^92`. It does not narrow that interval to a practical length. For a registered Lean reduction, the external additive-combinatorics input (or a replacement) would itself need a checked proof: quoting the paper or adding its statement as an axiom is not a Proving Ground solution.

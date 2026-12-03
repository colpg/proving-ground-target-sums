# How few unit residues cannot force a monochromatic multiple?

The [Lean bound](sparse-support.md) uses coordinate boxes. Counting integer points in a different shape gives a stronger, still elementary **paper bound**. In particular, any six entries not divisible by 59 can be two-coloured so that no nonempty monochromatic sublist sums to a multiple of 59. The box criterion covered only two entries at 59. This does not colour the whole interval or close a registered problem.

Let the modulus be an integer `p ≥ 2`, not necessarily prime, and let the `k ≥ 1` entries `a₁,…,aₖ` all be units modulo `p`. Repetitions are allowed. Put `r = floor((p−1)/2)`, `s = p−1−r`. Define

    V(k,r,s) = Σ_{j=0}^k Σ_{l=0}^{k-j} C(k,j) C(k-j,l) C(r,j) C(s,l).

**Sufficient condition.** If `V(k,r,s) > p^(k−1)`, there is a two-colouring with no nonempty monochrome sublist summing to any multiple of `p`. When the strict test fails the method gives **no conclusion**.

**Proof.** Use the integer vectors whose positive entries sum to at most `r` and whose negative entries have total magnitude at most `s`. For exactly `j` positive and `l` negative coordinates, choose their positions. There are `C(r,j)` ways to fill the positive coordinates: their successive partial sums are a strictly increasing selection from 1 through `r`. The negative magnitudes give `C(s,l)` independently. This proves the counting formula, including the zero vector.

Label a vector `x` by the `k−1` residues `a₁xᵢ−aᵢx₁ (mod p)`, for `i = 2,…,k`. Two distinct vectors have the same label. In their difference `d`, **each** of the total positive mass and total negative magnitude is bounded by `r+s = p−1`. The label equality gives `dᵢ ≡ t aᵢ (mod p)`, where `t = d₁/a₁ (mod p)`. If `t=0`, every coordinate is a multiple of `p` of absolute value less than `p`, a contradiction. Since all `aᵢ` are units, no coordinate of `d` is zero. Colour by its sign. Every nonempty monochrome sum of coordinates of `d` is strictly between 0 and `p` in magnitude, so the corresponding sum of entries cannot be divisible by `p`. No invertibility of `t` is required.

For an avoidable target `m` with at least two colours and a prime factor `p` of the new target `mp`, the same bound applies to the **off-axis entries alone**. Colour the multiples of `p` by the avoiding colouring for `m`, after dividing them by `p`. A monochromatic sum involving any off-axis entries is nonzero modulo `p`; a wholly on-axis sum equal to `mp` would give the forbidden sum `m`. Use the ordinary distinct-entry convention on the axis.

| Modulus | Size covered by the box test | Size covered by this packing test |
|---:|---:|---:|
| 59 | 2 | 6 |
| 127 | 3 | 6 |
| 401 | 3 | 7 |
| 1009 | 4 | 8 |

The separate [replay](check-sparse-packing.py) checks the count against direct integer-vector enumeration, tests the pigeonhole bound against a constructive sign search on small unit tuples, verifies every tested colouring by subset sums, and includes a genuine obstruction outside the bound. Invoke it with ordinary Python from any directory. This improvement has not been formalized in Lean; the existing Lean theorem and its assumptions are unchanged. No historical-priority claim is made.

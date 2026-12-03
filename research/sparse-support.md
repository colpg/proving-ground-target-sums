# Why a bounded-size witness cannot cover all prime targets

Suppose we want to prove `after47` by picking a few numbers for each prime target and showing that every three-colouring
of just those numbers gives a monochromatic subset summing to the target. The chosen numbers can depend on the prime.
Even with that freedom, their **number** cannot stay bounded.

**Theorem.** Put `m = length(s)`. If `p` is prime, every entry of `s` lies strictly between zero and `p`, and
`(m+1)^m < p`, there exists a two-colouring under which no monochromatic sublist of `s` sums to `p`.
In fact `p` may be composite if every entry is coprime to it. The theorem even allows repetitions in the input list.
For a set, list its elements in increasing order; then every subset occurs as a sublist.

## The argument

1. For each multiplier from 0 through `p-1`, write down the least nonnegative residue of its product with each of the
   `m` selected numbers. Set `q = floor(p/(m+1))`. Group residues into consecutive bins of width `q+1`.
   There are at most `m+1` bins per coordinate.
2. There are more multipliers than bin patterns. Two distinct multipliers therefore land in the same bin in **every**
   coordinate. The two residues at any coordinate are different (the selected number is a unit modulo `p`),
   but their difference in absolute value is at most `q`.
3. Colour a selected number by which multiplier gives the larger residue. On a nonempty monochromatic sublist,
   the sums of the two residue lists differ by at least one and by at most `m*q < p`.
4. If that sublist summed to `p`, both residue sums would be multiples of `p`. Distinct multiples cannot be that close.

This is a size bound for the **union of the vertices used in an obstruction**. It says nothing against a proof using
only pairs or triples but increasingly many different numbers, or an induction on the whole interval. It supplies
neither an avoiding colouring of the whole interval nor a finite cutoff for `after47`. No optimality or historical
priority is claimed for the bound.

Replay the isolated module with the goal's pinned Lean toolchain:

```sh
bash tools/build.sh TargetSums.Research.SparseSupport
```

[Lean proof](../TargetSums/Research/SparseSupport.lean): `TargetSums.SparseSupport.sparse_units` and
`TargetSums.SparseSupport.sparse_prime`. The module is not imported by the registered problems or cuts.

## What changes for a prime multiple?

Suppose `m` can be avoided with `r ≥ 2` colours, and `p` is prime. On a chosen support of legal numbers below `mp`, let `k` count **only entries not divisible by p**. If `(k+1)^k < p`, there is an `r`-colouring of that support with no monochromatic strictly increasing sublist summing to `mp`. There is no separate bound on the number of entries divisible by `p`.

Why: the two signs from the prime argument do more than exclude the sum `p`. On entries coprime to `p`, they exclude **every multiple of p** for every *nonempty* monochromatic sublist. Reuse those two labels among the `r` colours. Colour each entry `p·x` by the avoiding colour of `x` for target `m`. A monochromatic sum using any off-axis entries has nonzero residue; a sum using only multiples would, on division by `p`, contradict the avoiding colouring of `m`.

For example, since 47 admits three colours, including **all** multiples of a prime `p` below `47p` and a fixed number of additional points cannot give a forcing gadget for arbitrarily large `p`. This explains a limitation of the finite factor-first searches. It does not produce a colouring of the whole interval or contradict the finite computational results.

[`sparse_units_no_multiple`](../TargetSums/Research/SparseSupport.lean) and [`sparse_prime_lift`](../TargetSums/Research/SparseLift.lean) formalize both steps. Build them with `bash tools/build.sh TargetSums.Research.SparseLift`; no registered statement or challenge imports them.

The [integer-packing argument](sparse-packing.md) gives a stronger sufficient size bound for both applications. It is a separate paper proof, not a claim about what the Lean module currently establishes.

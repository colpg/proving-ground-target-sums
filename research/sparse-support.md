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

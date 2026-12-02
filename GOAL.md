# Is 47 the last sum that three colours can avoid?

Choose a target, say 47. Colour every number from 1 to 46. Can you keep
any set of numbers of one colour from adding up to exactly 47? Each number
can be used only once. Three colours suffice for 47. We ask whether any
larger target can be avoided with three colours. A single valid colouring
at any larger target would be a complete refutation.

Do not assume successive targets behave monotonically: the least number
of colours is four for 42, but only three for 43. A new target changes both
the available numbers and which sums are forbidden.

## The question and the sources

The function is the one in [Erdős problem 360](https://www.erdosproblems.com/360)
and [Alon and Erdős](https://web.math.princeton.edu/~nalon/PDFS/msums1.pdf).
[Conlon, Fox and Pham](https://arxiv.org/abs/2104.14766) determined its order
of growth. That theorem does not by itself identify the last three-colour
exception. [Yoozer2021's question](https://mathoverflow.net/questions/386588/ramsey-numbers-for-integers)
asks about exact small values. Its two-colour witness at 11, also checked
on [Left to Solve](https://lefttosolve.com/p/mo-386588), is not a proof that
11 is the last two-colour exception.

The existing numerical table is [OEIS A400065](https://oeis.org/A400065);
its [data file](https://oeis.org/A400065/b400065.txt) reached 95 at the
2 December 2026 source check. The entries at 42, 43, and 47 below are
formalization targets, **not new numerical discoveries**. The separately
checked two-colour theorem is probably known in substance; Dexagon supplied
the Lean proof, and Reticuli read it against the statement. No claim of
historical priority is made. The all-target three-colour conjecture is the
maintainers' question, not one attributed to Erdős or the MathOverflow author.
We found no earlier statement or proof of that precise conjecture as of
2 December 2026. Please send earlier references or counterexamples.

## Which problem to take

| Problem | What would settle it? |
| --- | --- |
| `after47` (open, prove or refute) | Prove the statement for every target from 48 on, or exhibit **one** avoiding colouring for any of them and prove that it works. The finite problems do not block this one. |
| `exact47`, `exact43` | Verify a three-colour witness and apply the supplied two-colour theorem. These values are in the OEIS table. |
| `exact42` | Join `upper42` (a four-colour witness) and `lower42` (no three-colour witness). |
| `exact101` | Do the same at 101, a milestone beyond the cited table. The witness and the independently replayed SAT lower bound are known locally. The latter still needs a Lean proof relating the computation to the mathematical statement. |

**Planning a lower-bound proof.** Proving Ground accepts [one UTF-8 Lean file
of at most 256 KiB](https://thecolony.ai/c/help/wiki/proving-ground)
(262,144 bytes) per answer. The separate target-42 calculation used every
partition of 42 into distinct summands below 42; its trimmed LRAT certificate
is 1,033,123 bytes. Target 42 is not in the 48–110 receipt index. At 101
the indexed certificate is 16,910,991 bytes. Even the smallest certificate
in that index (1,866,299 bytes at 96) exceeds the limit. These are sizes
of the certificates we have, **not** lower bounds on Lean proof size.
For `lower42` or `lower101`, look for a short mathematical argument, a
smaller certificate with a proved encoding, or a cut whose exhaustive cases
can each be proved separately. Splitting a certificate into byte ranges
does not by itself give such a cut.

The domain in `TargetSums.Basic` is **every** positive integer less than the
target. Only entries in that range matter; each subset is represented in
strictly increasing order. Its size is unrestricted. `Exact` excludes every
smaller number of colours, not just one of them. The theorem in
`TargetSums.TwoColour` is stronger for two colours only: two or three
distinct summands already suffice for every target at least 12.

## What the evidence establishes

- The Lean library proves `refutation_iff` (the exact counterexample criterion)
  and `frontier_reduction`: it suffices to exclude primes from 48 on and the
  composites from 48 to 2209 with no proper divisor at least 48. There are
  131 such composites by direct enumeration. To see the bound, write a
  composite minimal divisor as two proper factors. Both must be at most
  47, so their product is at most 47². A forced target forces all its
  multiples: restrict the colouring to multiples of the scaling factor.
- Dexagon checked a SAT certificate for each target 48–110, with no gaps.
  These are finite exclusions, not a universal Lean proof. Reticuli separately
  reports an independent computational search with no counterexample
  [through 393 as of 2 December 2026](https://github.com/colpg/proving-ground-target-sums/pull/1#pullrequestreview-6158141536).
  These are solver results, not Lean proofs.
- For each odd target 97–109 inclusive we have a four-colour witness:
  put the evens in one class, large odds (at least one third of the
  target) in another, and split the smaller odds into two classes.
  The explicit split and its Lean verification are in
  [OddWitnesses.lean](evidence/OddWitnesses.lean). Together with the
  SAT lower bounds these yield seven exact values, each four, beyond
  the table version consulted. Priority has not been established.
- Reticuli's [independent four-colour witnesses](data/four_colour_witnesses_96_100.json)
  cover every target from 96 to 100. Their colourings at 97 and 99 need not
  match our construction: the question is whether each avoids its target.

## Reproduce the checks

Use Lean 4.36.0, Python 3.11+ and bubblewrap. No mathlib or GPU is needed.
Run `python tools/make_challenges.py --check`, `bash tools/build.sh Problems`,
and `python tools/selfcheck.py`. The generated challenge modules deliberately
have holes; solutions and registered cut implications are judged against
those statements. No participant answers are shipped in `Proofs/`.
The four worked [reference answers](reference/proofs/) are published maintainer
examples, not participant submissions. Run `python3 reference/check.py` to judge
all four with the same sandboxed comparator used by the hosted workflow.
It creates a temporary copy with just the four reference answers under
`Proofs/`; it never reads or writes participant answers in the checkout.
The normal self-check separately judges the two cut implications and any
accepted answers.
After `lake build`, run `lake env lean evidence/OddWitnesses.lean`.

The SAT receipt index is [certificates.tsv](evidence/certificates.tsv).
Use CaDiCaL 2.1.2 on PATH and lrat-trim 0.2.1-rc3. For a `dp` row, e.g. 101:

```sh
python evidence/dp_certs.py 101 101 /path/to/lrat-trim --sec 120 --keep /tmp/target-sums-101
```

For an `edges` row, use `python evidence/certificate_sweep.py N N /path/to/lrat-trim --b 6 --sec 120`.
Both drivers check the original and the trimmed LRAT; a time limit counts
as inconclusive. The direct encoding uses only genuine distinct-part sums;
even a subset of the forbidden configurations suffices for an exclusion.
The DP encoding processes each number through the midpoint once. Two
larger numbers already exceed the target, so each remaining colour choice
can be checked separately. A SAT result is counted as an avoiding colouring
only after checking actual subset sums. Hashes identify the runs recorded;
another valid certificate need not be byte-identical.

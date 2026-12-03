#!/usr/bin/env python3
"""check_table.py [--search BINARY] [--compare FILE.tsv]

Reads least_prefix_3_40_117.jsonl beside this file. Three colours throughout. Without an option it checks what
needs neither a solver nor a compiler:

  - a row with a least prefix m: its colouring of 1 .. m-1 has no set of distinct numbers of one colour that sums
    to the target (a plain count of reachable sums), and m is at most n - 1;
  - a row without one: its colouring of 1 .. n-1 has no such set, so three colours avoid that target;
  - every target from 48 on has a least prefix.

--search BINARY   BINARY is prefix_search.c of this directory, compiled. For every row with a least prefix m it is
                  asked about 1 .. m (it must find no colouring, by exhausting them) and about 1 .. m-1 (it must find
                  one, which is then checked by the plain count). This is the check that m is the boundary, and it
                  uses no SAT solver.
--compare FILE    a table whose first line begins `target<TAB>` and whose other lines are
                  `target<TAB>least prefix<TAB>...`: it must give the same least prefix at every target both hold.

Then it prints the table of research/prefix-criterion.md and the figures under it. A check that fails ends the
program with a message and a nonzero exit; none of them is an `assert`, so `python3 -O` changes nothing."""
import json, os, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
def fail(msg): sys.exit("check_table: " + msg)
def option(name): return sys.argv[sys.argv.index(name) + 1] if name in sys.argv else None

rows = [json.loads(l) for l in open(os.path.join(HERE, "least_prefix_3_40_117.jsonl"), encoding="utf-8")]
if [r["n"] for r in rows] != list(range(rows[0]["n"], rows[-1]["n"] + 1)) or any(r["colours"] != 3 for r in rows): fail("the rows are not consecutive targets with three colours")

def makes(colouring, n):
    """Does some colour class of this colouring of 1 .. len(colouring) hold distinct numbers that sum to n?"""
    for c in "012":
        reach = 1                                    # bit s is set when some set of distinct numbers of colour c sums to s
        for i, ch in enumerate(colouring, 1):
            if ch == c: reach |= reach << i
        if (reach >> n) & 1: return True
    return False

for r in rows:
    n, m, col = r["n"], r["least_prefix_with_no_colouring"], r["a_colouring_of_one_less"]
    if not set(col) <= set("012") or makes(col, n): fail("the colouring in the row of %d is not one, or makes %d" % (n, n))
    if m is None and len(col) != n - 1: fail("the row of %d has no least prefix and its colouring is not of 1 .. n-1" % n)
    if m is not None and not (len(col) == m - 1 and m <= n - 1): fail("the row of %d: the colouring is not of 1 .. m-1, or m is above n-1" % n)
    if m is None and n >= 48: fail("target %d has no least prefix" % n)

forced = [r for r in rows if r["least_prefix_with_no_colouring"] is not None]
free = [r["n"] for r in rows if r["least_prefix_with_no_colouring"] is None]

searched = 0
if option("--search"):
    def ask(n, m):
        out = subprocess.run([option("--search"), str(n), str(m), "2"], capture_output=True, text=True, timeout=600)
        f = out.stdout.split()
        if out.returncode != 0 or len(f) < 5 or f[:3] != [str(n), str(m), "2"]: fail("the search gave no answer for %d %d" % (n, m))
        return f[3], (f[5] if len(f) > 5 else "")
    for r in forced:
        n, m = r["n"], r["least_prefix_with_no_colouring"]
        status, _ = ask(n, m)
        if status != "0": fail("the search does not exhaust 1 .. %d for target %d" % (m, n))
        status, col = ask(n, m - 1)
        if status != "1" or len(col) != m - 1 or not set(col) <= set("012") or makes(col, n): fail("the search finds no good colouring of 1 .. %d for target %d" % (m - 1, n))
        searched += 1
    for n in free:
        status, col = ask(n, n - 1)
        if status != "1" or len(col) != n - 1 or makes(col, n): fail("the search finds no good colouring of 1 .. %d for target %d" % (n - 1, n))

other = None
if option("--compare"):
    lines = open(option("--compare"), encoding="utf-8").read().split("\n")
    if not lines[0].startswith("target\t"): fail("the table to compare with has no header line beginning `target<TAB>`")
    other = {int(l.split("\t")[0]): int(l.split("\t")[1]) for l in lines[1:] if l.strip()}
    for r in forced:
        if r["n"] in other and other[r["n"]] != r["least_prefix_with_no_colouring"]: fail("the two tables differ at %d" % r["n"])

print("| Target n | Least prefix m that cannot be coloured | (n - 1) div 2 |%s" % (" Same boundary in the other table |" if other is not None else ""))
print("| ---: | ---: | ---: |%s" % (" :---: |" if other is not None else ""))
for r in forced:
    n, m = r["n"], r["least_prefix_with_no_colouring"]
    print("| %d | %d | %d |%s" % (n, m, (n - 1) // 2, (" %s |" % ("yes" if n in other else "")) if other is not None else ""))
late = [r for r in forced if r["n"] >= 48]; ms = [r["least_prefix_with_no_colouring"] for r in late]
above = [r["n"] for r in late if r["least_prefix_with_no_colouring"] > (r["n"] - 1) // 2]
print()
print("rows: %d, targets %d to %d; every colouring in the file checked by a plain count" % (len(rows), rows[0]["n"], rows[-1]["n"]))
print("targets that three colours avoid (a colouring of 1 .. n-1 is in the file): %s" % ", ".join(map(str, free)))
print("targets with a least prefix: %d; of them from 48 to %d: %d, where it lies between %d and %d" % (len(forced), rows[-1]["n"], len(late), min(ms), max(ms)))
print("targets from 48 on whose least prefix is above (n - 1) div 2: %s; the last of them is %d" % (", ".join(map(str, above)), max(above)))
print("largest least prefix from 48 on: %d, at target %s" % (max(ms), ", ".join(str(r["n"]) for r in late if r["least_prefix_with_no_colouring"] == max(ms))))
print("boundaries confirmed by the exhaustive search, on both sides: %s" % (("%d of %d" % (searched, len(forced))) if option("--search") else "not run (give --search)"))
if other is not None:
    both = [r["n"] for r in forced if r["n"] in other]; only = [r["n"] for r in forced if r["n"] not in other]
    print("targets in both tables: %d; the least prefix is the same at every one" % len(both))
    print("targets with a least prefix in this file only: %d (%s)" % (len(only), ", ".join(map(str, only))))

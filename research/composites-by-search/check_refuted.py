#!/usr/bin/env python3
"""check_refuted.py [--search BINARY] [--second BINARY] [--second-alt BINARY] [--max-nodes N]

Checks refuted_79.jsonl, the list of targets n with a prefix 1 .. m that has NO three-colouring without a one-colour
set of distinct numbers summing to n, and prints the table and the facts that the note beside it quotes.

Always, and in a second or two:
  - the list of targets of the open problem is computed again from its definition (composite, from 56 to 2209, no
    divisor m with 48 <= m < n) and the file's targets must be the first ones of it, in order, with none left out;
  - every prefix is the one the driver chose, round(4.5 * sqrt(n)), and is below its target.

With --search BINARY (wide_search.c compiled: cc -O2 -o wide_search wide_search.c):
  each row whose recorded node count is at most --max-nodes (default 2,000,000) is run again; the answer must be
  "exhausted" with the recorded number of nodes. With --max-nodes 0 every row is run; most of that time goes to the
  last few targets.

With --second BINARY (second_search.c compiled the same way), the same rows are run by the second program:
  in its mode 4, which follows the same branching rule by other means, the node count must equal the first program's;
  where the row names second_search.c mode 2 as its other tree, that mode must exhaust it with the recorded count.
With --second-alt BINARY (second_search_alt.c compiled), the rows that name it are run in its mode 4.

A failure is said in words and ends the run with exit code 1. Needs Python 3.8 or later and nothing else."""
import json, math, os, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
def fail(msg): print("FAILED: " + msg); sys.exit(1)
def opt(name, default=None):
    if name not in sys.argv: return default
    i = sys.argv.index(name)
    if i + 1 >= len(sys.argv): fail("%s needs a value" % name)
    return sys.argv[i + 1]
known = {"--search", "--second", "--second-alt", "--max-nodes"}
for a in sys.argv[1:]:
    if a.startswith("--") and a not in known: fail("unknown option %s" % a)
search, second, second_alt = opt("--search"), opt("--second"), opt("--second-alt"); cap = int(opt("--max-nodes", "2000000"))

rows = [json.loads(l) for l in open(os.path.join(HERE, "refuted_79.jsonl"), encoding="utf-8") if l.strip()]
composite = lambda n: any(n % a == 0 for a in range(2, int(math.isqrt(n)) + 1))
primitive = lambda n: not any(n % m == 0 for m in range(48, n))
targets = [n for n in range(56, 2210) if composite(n) and primitive(n)]
mine = [r["n"] for r in rows]
if mine != targets[:len(mine)]: fail("the file's targets are not the first %d of the problem's list, in order" % len(mine))
for r in rows:
    if not (r["prefix"] < r["n"] and r["prefix"] == round(4.5 * math.sqrt(r["n"]))): fail("the prefix of %d is not round(4.5 * sqrt(n))" % r["n"])
    if r["second_same_rule_nodes"] != r["nodes"]: fail("the two programs' node counts differ at %d" % r["n"])

def run(binary, n, m, *more):
    f = subprocess.run([binary, str(n), str(m)] + [str(x) for x in more], capture_output=True, text=True).stdout.split()
    if len(f) < 4 or f[:2] != [str(n), str(m)]: fail("%s gave no answer for %d %d" % (os.path.basename(binary), n, m))
    return int(f[2]), int(f[3])
todo = [r for r in sorted(rows, key=lambda r: r["nodes"]) if cap == 0 or r["nodes"] <= cap]
ran = {"search": 0, "second": 0, "other": 0, "alt": 0}
for r in todo:
    n, m = r["n"], r["prefix"]
    if search:
        if run(search, n, m) != (0, r["nodes"]): fail("the search does not exhaust %d at prefix %d with %d nodes" % (n, m, r["nodes"]))
        ran["search"] += 1
    if second:
        if run(second, n, m, 4) != (0, r["nodes"]): fail("the second program, mode 4, does not exhaust %d at prefix %d with %d nodes" % (n, m, r["nodes"]))
        ran["second"] += 1
        o = r["other_tree"]
        if o["program"] == "second_search.c":
            if run(second, n, m, o["mode"]) != (0, o["nodes"]): fail("the second program, mode %d, does not exhaust %d at prefix %d with %d nodes" % (o["mode"], n, m, o["nodes"]))
            ran["other"] += 1
    if second_alt and r["other_tree"]["program"] == "second_search_alt.c":
        o = r["other_tree"]
        if run(second_alt, n, m, o["mode"]) != (0, o["nodes"]): fail("the second program's variant does not exhaust %d at prefix %d with %d nodes" % (n, m, o["nodes"]))
        ran["alt"] += 1

print("| Target | Prefix | Nodes, first program | Nodes, another tree | Also by SAT |")
print("| ---: | ---: | ---: | ---: | :---: |")
for r in rows:
    print("| %d | %d | %s | %s%s | %s |" % (r["n"], r["prefix"], format(r["nodes"], ","), format(r["other_tree"]["nodes"], ","), "" if r["other_tree"]["program"] == "second_search.c" else " (variant)", "yes" if r["sat_unsat"] else ""))
print()
below = [n for n in mine if n <= 400]; above = [n for n in mine if n > 400]
print("targets of the open problem: %d, from %d to %d; in this file: the first %d" % (len(targets), targets[0], targets[-1], len(rows)))
print("of them at most 400: %d, which is every target of the problem up to 400; above 400: %s" % (len(below), ", ".join(str(n) for n in above)))
print("targets of the problem not in this file: %d, from %d to %d" % (len(targets) - len(rows), targets[len(rows)], targets[-1]))
print("prefixes: from %d to %d; nodes of the first program: from %s (target %d) to %s (target %d), %s in all" % (
    min(r["prefix"] for r in rows), max(r["prefix"] for r in rows), format(min(r["nodes"] for r in rows), ","), min(rows, key=lambda r: r["nodes"])["n"],
    format(max(r["nodes"] for r in rows), ","), max(rows, key=lambda r: r["nodes"])["n"], format(sum(r["nodes"] for r in rows), ",")))
print("another tree by the second program's mode 2: %d targets, up to %d; by its variant: %d targets, from %d" % (
    sum(r["other_tree"]["program"] == "second_search.c" for r in rows), max(r["n"] for r in rows if r["other_tree"]["program"] == "second_search.c"),
    sum(r["other_tree"]["program"] != "second_search.c" for r in rows), min(r["n"] for r in rows if r["other_tree"]["program"] != "second_search.c")))
print("also unsatisfiable by the SAT encoding: %d targets, up to %d" % (sum(r["sat_unsat"] for r in rows), max(r["n"] for r in rows if r["sat_unsat"])))
print("run again here: first program %d of %d rows; second program, same rule %d; second program, mode 2 %d; variant %d" % (ran["search"], len(rows), ran["second"], ran["other"], ran["alt"]))

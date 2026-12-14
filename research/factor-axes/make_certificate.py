"""Emit a standalone Lean target-sum proof candidate to stdout. No files are changed.

    python3 research/factor-axes/make_certificate.py 481 > /tmp/composite_481.lean

The schedule only selects branches. Lean checks every arithmetic premise and leaf.
"""
import argparse
import hashlib
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
CORE_HASH = "3f30fc583825cdafbe648fc1e71f23b93021d67530cd3ccfb3d8db5e096e45bf"


def soundness_core(n, axis, order):
    src = (HERE.parents[1] / "Proofs" / "lower42.lean").read_bytes()
    if hashlib.sha256(src).hexdigest() != CORE_HASH:
        raise ValueError("Unexpected lower42 source. Review any changes before generating proofs.")
    core = src.decode().split("namespace KardashevTarget42")[0]
    core = core.replace("KardashevSum", f"DxAxis{n}")
    core = core.replace("import TargetSums.Statements", "import TargetSums.Statements\n\n"
                        "-- Soundness core: Kardashev, lower42, goal commit 9bdef7e, Apache-2.0.\n"
                        "-- Factor-first mask tiers, branch schedule and certificate: Dexagon.")
    start = core.index("  let one := left &&& (a ||| b ||| c)")
    end = core.index("\ntheorem split", start)
    pick = "  if pair != 0 then (pair ^^^ (pair-1)).log2 else\n"
    pick += "".join(f"  if left.testBit {x} then {x} else\n" for x in order)
    pick += (f"  let axis := left &&& {hex(axis)}\n  let mask := if axis != 0 then axis else left\n"
             "  (mask ^^^ (mask-1)).log2\n")
    return core[:start] + pick + core[end:]


def generate(row, chunk):
    n, factor, expected = (row[k] for k in ("n", "factor", "nodes"))
    if not (56 <= n <= 2209 and 1 < factor < n and n % factor == 0 and 0 < expected <= 3000000):
        raise ValueError("Out-of-scope schedule")
    order = list(dict.fromkeys(row["priority"]))
    if any(x <= 0 or x >= n for x in order):
        raise ValueError("Priority outside the legal interval")
    axis = sum(1 << x for x in range(factor, n, factor))
    start = 1 << n
    domain = start - 2
    seen = 0

    def visit(left, v):
        nonlocal seen
        seen += 1
        if seen > expected:
            raise ValueError("Search exceeded the published count")
        if left & v[0] & v[1] & v[2]:
            return 1, 1, None, None
        if not left:
            raise ValueError("Found a colouring: no certificate will be emitted.")
        pair = left & ((v[0] & v[1]) | (v[0] & v[2]) | (v[1] & v[2]))
        mask = pair or next((1 << x for x in order if (left >> x) & 1), 0) or (left & axis) or left
        bit = mask & -mask
        p = bit.bit_length() - 1
        size = depth = 1
        kids = []
        for j, old in enumerate(v):
            if bit & old or old in v[:j]:
                kids.append(None)
                continue
            new = v.copy()
            new[j] |= old >> p
            child = visit(left ^ bit, new)
            kids.append(child)
            size += child[0]
            depth = max(depth, child[1] + 1)
        return size, depth, p, kids if size > chunk else None

    root = visit(domain, [start] * 3)
    if root[0] != expected:
        raise ValueError("Schedule did not reproduce its exact node count")
    names = {domain: "dl", start: "st"}
    defs, statements = [], []

    def name(value):
        if value not in names:
            names[value] = f"v{len(names)}"
            defs.append(f"private abbrev {names[value]} : Nat := {hex(value)}")
        return names[value]

    def emit(node, left, v):
        _, depth, pivot, kids = node
        label, masks = names[left], [names[x] for x in v]
        if kids is None:
            lines = [f"  exact closes_sound {depth+1} _ _ _ _ (by decide +kernel) {n}"]
        else:
            lines = [f"  apply split (p:={pivot}) (by decide)"]
            child_left = left ^ (1 << pivot)
            name(child_left)
            for j, child in enumerate(kids):
                args = [f"e{i}" for i in range(j)] + ["bit"]
                if child:
                    new = v.copy()
                    new[j] |= v[j] >> pivot
                    name(new[j])
                    tail = f"h{emit(child, child_left, new)}"
                elif v[j] in v[:j]:
                    tail = f"(e{v.index(v[j])} rfl).elim"
                else:
                    tail = "Bool.noConfusion bit"
                lines.append("  · intro " + " ".join(args) + "; exact " + tail)
        idx = len(statements)
        statements.append(f"private theorem h{idx} : ¬Fits {n} {label} " +
                          " ".join(masks) + " := by\n" + "\n".join(lines))
        return idx

    last = emit(root, domain, [start] * 3)
    ns = f"DxCert{n}"
    text = (soundness_core(n, axis, order) + f"\nnamespace {ns}\nopen DxAxis{n}\n"
            "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
            f"private abbrev dl : Nat := domain {n}\nprivate abbrev st : Nat := 2^{n}\n" +
            "\n".join(defs) + "\n" + "\n".join(statements) +
            f"\ntheorem result : ¬TargetSums.Avoidable {n} 3 := initial h{last}\nend {ns}\n\n"
            f"theorem TargetSums.composite_{n} : TargetSums.composite_{n}.Statement := {ns}.result\n")
    if len(text.encode()) > 262144:
        raise ValueError("Source exceeds the hosted 256 KiB limit; change the schedule or chunk size.")
    return text


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("target", type=int)
    cli.add_argument("--chunk", type=int, help="override the recorded maximum reflected nodes per leaf")
    cli.add_argument("--job", action="store_true", help="emit the comparator job JSON instead of the Lean file")
    args = cli.parse_args()
    if args.chunk is not None and args.chunk <= 0:
        cli.error("--chunk must be positive")
    records = json.loads((HERE / "schedules.json").read_text())
    rows = [r for r in records if r["n"] == args.target]
    if len(rows) != 1:
        cli.error("No unique recorded schedule for this target")
    if args.job:
        name = f"composite_{args.target}"
        print(json.dumps(dict(challenge_module=f"Problems.{name}", solution_module=f"Proofs.{name}",
                              theorem_names=[f"TargetSums.{name}"],
                              permitted_axioms=["propext","Quot.sound","Classical.choice"])))
    else:
        sys.stdout.write(generate(rows[0], args.chunk or rows[0].get("chunk",1200)))

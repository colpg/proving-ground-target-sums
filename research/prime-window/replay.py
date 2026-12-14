"""Verify the six recorded prime supports, optionally judging one archived proof in a disposable tree."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

DATA = Path(__file__).resolve().parent


def replay(n, support, cap):
    if not (0 < support < 1 << n) or support & 1:
        raise ValueError("support includes an illegal entry")
    left = sum(1 << (n - x) for x in range(1, n) if support >> x & 1)
    top = (1 << (n + 1)) - 1
    nodes = 0

    def visit(left, masks, used):
        nonlocal nodes
        nodes += 1
        if nodes > cap:
            raise TimeoutError("node budget reached, not an exhaustion")
        a, b, c = masks
        if left & a & b & c:
            return False
        if not left:
            return True
        candidates = (left & ((a & b) | (b & c) | (a & c))) or (left & (a | b | c)) or left
        bit = candidates & -candidates
        # The mask index is the complementary sum, not the as-yet uncoloured entry.
        x = n - (bit.bit_length() - 1)
        for i in range(min(3, used + 1)):
            if masks[i] & bit:
                continue
            new = list(masks)
            new[i] |= (masks[i] << x) & top
            if visit(left ^ bit, new, max(used, i + 1)):
                return True
        return False

    possible = visit(left, [1, 1, 1], 0)
    return possible, nodes


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--judge", choices=["128_140", "140_160"], help="also run the six-kernel judge for a half-open interval")
    args = cli.parse_args()
    data = json.loads((DATA / "supports.json").read_text())
    primes = [n for n in range(128, 160) if all(n % d for d in range(2, n) if d*d <= n)]
    if [r["target"] for r in data] != primes:
        raise ValueError("wrong prime census")
    if not replay(8, (1 << 8)-2, 100000)[0]:
        raise ValueError("positive control failed")
    try:
        replay(48, (1 << 48)-2, 0)
    except TimeoutError:
        pass
    else:
        raise ValueError("budget control failed")
    for row in data:
        mask = int(row["mask"], 16)
        n = row["target"]
        if mask.bit_count() != row["vertices"] or replay(n, mask, row["nodes"]) != (False, row["nodes"]):
            raise ValueError(f"inconsistent replay at {n}")
        print(f"{n}: {row['vertices']} entries, {row['nodes']} nodes, exhausted", flush=True)
    if args.judge:
        root = DATA.parents[1]
        problem = "prime_window_" + args.judge
        with tempfile.TemporaryDirectory(prefix="target-sums-prime-window-") as d:
            run = Path(d)
            for f in ("lakefile.toml", "lake-manifest.json", "lean-toolchain", "TargetSums.lean"):
                shutil.copy2(root / f, run / f)
            for directory in ("TargetSums", "tools"):
                shutil.copytree(root / directory, run / directory)
            for dst, src in (("Problems", "challenges"), ("Proofs", "proofs")):
                (run / dst).mkdir()
                shutil.copy2(DATA / src / (problem + ".lean"), run / dst)
            shutil.copy2(DATA / "jobs" / (problem + ".json"), run / "judge-window.json")
            subprocess.run(["bash", "tools/build.sh", "--judge", "judge-window.json"], cwd=run, check=True)


if __name__ == "__main__":
    main()

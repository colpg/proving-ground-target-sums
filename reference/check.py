"""Judge maintainer examples without writing to the platform's Proofs/ tree."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ("upper42", "exact43", "exact47", "upper101")


def main():
    with TemporaryDirectory(prefix="target-sums-reference-") as directory:
        work = Path(directory)
        for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain", "TargetSums.lean"):
            shutil.copy2(ROOT / name, work / name)
        # No real Proofs/, Cuts/, build cache, or repository credentials are copied.
        for name in ("TargetSums", "Problems", "proving-ground", "tools"):
            shutil.copytree(ROOT / name, work / name)
        (work / "Proofs").mkdir()
        for name in EXAMPLES:
            shutil.copy2(ROOT / "reference" / "proofs" / f"{name}.lean", work / "Proofs")

        subprocess.run([sys.executable, "tools/selfcheck.py"], cwd=work, check=True)
        jobs = json.loads((work / "judge_jobs.json").read_text())
        if sorted(j["solution_module"] for j in jobs) != sorted("Proofs." + n for n in EXAMPLES):
            raise SystemExit("The judged modules do not match the four reference answers")


if __name__ == "__main__":
    main()

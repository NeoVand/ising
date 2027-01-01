"""Verify the review snapshot with Python's standard library. No writes to source files."""
from __future__ import annotations

import argparse
import csv
import hashlib
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "numerics"


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def manifest(folder):
    lines = (folder / "SHA256SUMS").read_text().splitlines()
    for line in lines:
        expected, name = line.split("  ", 1)
        path = folder / name
        require(path.is_file() and hashlib.sha256(path.read_bytes()).hexdigest() == expected,
                f"Checksum mismatch or missing file: {path}")
    print(f"PASS  {folder.name}  {len(lines)} SHA-256 checks")


def check(args, work):
    def run(*cmd):
        result = subprocess.run(cmd, cwd=work, stdout=subprocess.PIPE, text=True)
        if result.returncode:
            raise SystemExit(result.stdout + f"Failed: {cmd}")
        return result.stdout

    def python(*cmd):
        return run(sys.executable, "-B", *cmd)

    def exact(script, expected, *opts):
        actual = python(script, *opts)
        require(actual == (DATA / expected).read_text(), f"Different result for {script} {opts}")

    python("tests/counts.py")
    require((work / "tests/counts.csv").read_bytes() == (DATA / "tests/counts.csv").read_bytes(),
            "Sector intervals changed")
    print("PASS  75 sectors from 225 recorded trace enclosures")
    python("layers/diagnose.py")
    with (work / "layers/diagnostics.csv").open() as f:
        rows = [r for r in csv.DictReader(f) if float(r["n"]) == 5 and float(r["h"]) == .042]
    require(len(rows) == 1 and float(rows[0]["r_lo"]) == float(rows[0]["r_hi"]) == 43,
            "Unexpected crossover at width five")
    print("PASS  spin crossover at layer 43")
    python("planes.py")
    require((work / "planes.csv").read_text() == (DATA / "planes.csv").read_text(),
            "Plane comparison changed")
    print("PASS  56 plane comparisons")
    print("PASS ", python("switch_test.py").strip())
    exact("pairs.py", "pairs.txt")
    print("PASS  174 additional return coefficients and three leading determinants")
    if args.integer:
        run("sh", "tests/reproduce.sh")
        print("PASS  integer trace reconstruction from C++")
    if args.extended:
        for f in ["1", "2"]:
            for direction in [[], ["--reverse"]]:
                exact("series.py", f"series-{f}.txt", "--order", "4", "--f", f, *direction)
        print("PASS  bulk coefficients in two traversal orders")
        calc = run("uv", "run", "elliptic.py").splitlines()
        ref = (DATA / "elliptic.txt").read_text().splitlines()
        require(len(calc) == len(ref) == 15, "Wrong count of walk tests")
        for a, b in zip(calc, ref):
            require(a.split()[:3] == b.split()[:3], "Elliptic evaluation changed")
        print("PASS  15 elliptic evaluations and lattice walks to length 132")
        run("uv", "run", "pair_check.py")
        print(run("uv", "run", "pair_precision.py").strip())
        print("PASS  high-precision comparison of pair and residual weights")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--integer", action="store_true", help="Recompute raw traces with C++17")
    parser.add_argument("--extended", action="store_true", help="Run bulk and precision tests with uv")
    args = parser.parse_args()
    require(sys.version_info >= (3, 11), "Please use Python 3.11 or newer")
    manifest(ROOT / "proofs")
    manifest(DATA)
    require(sum(row.endswith(".lean") for row in (ROOT / "proofs/SHA256SUMS").read_text().splitlines()) == 652, "Missing Lean sources")
    for name in ["pair", "delay", "counts"]:
        require((DATA / "figures" / (name + ".pdf")).read_bytes()
                == (ROOT / "manuscript" / (name + ".pdf")).read_bytes(),
                f"Source figure mismatch: {name}")
    with tempfile.TemporaryDirectory(prefix="ising-") as tmp:
        work = Path(tmp) / "numerics"
        shutil.copytree(DATA, work)
        check(args, work)
    print("Checks complete. To compile the Lean proofs separately, see proofs/README.md.")


if __name__ == "__main__":
    main()

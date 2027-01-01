"""Build the six earlier IsingBounds dependencies from source, in isolation."""
from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory
from shutil import copy2
import os
import re
import subprocess

root = Path(__file__).resolve().parents[3]
project = root / "lean"
parser = ArgumentParser(description=__doc__)
parser.add_argument("--out", type=Path, default=root / "tmp/field/oleans",
                    help="destination for the IsingBounds package directory")
args = parser.parse_args()
out = args.out.resolve() / "IsingBounds"
modules = ("Basic", "Circle", "Spectrum", "Roots", "SharpSum", "SharpBox")
reports = ("IsingBounds.Ferro.disk", "IsingBounds.partitionPoly_circle",
           "IsingBounds.boxOfDisk", "IsingBounds.Sharp.box_sum")
env = os.environ.copy()
env["PATH"] = str(Path.home() / ".elan/bin") + os.pathsep + env["PATH"]
libraries = [p / ".lake/build/lib/lean"
             for p in sorted((project / ".lake/packages").iterdir()) if p.is_dir()]


def run(*flags):
    proc = subprocess.run(["lean", "-j2", "-DwarningAsError=true", *flags],
                          cwd=project, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True)
    if proc.returncode:
        raise SystemExit(proc.stdout or f"Lean failed with status {proc.returncode}")
    return proc.stdout


with TemporaryDirectory(prefix="lee-") as tmp:
    stage = Path(tmp)
    # Deliberately omit the local .lake/build and all previous replay caches.
    env["LEAN_PATH"] = os.pathsep.join(map(str, [stage, *libraries]))
    print(run("--version").strip(), flush=True)
    dest = stage / "IsingBounds"
    dest.mkdir()
    for name in modules:
        src = project / "IsingBounds" / (name + ".lean")
        if re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b", src.read_text()):
            raise SystemExit(f"Forbidden declaration in {src}")
        output = run("-R", project, "-o", dest / (name + ".olean"), src)
        if output:
            raise SystemExit(output)
        print("PASS", "IsingBounds." + name, flush=True)
    audit = stage / "Inspect.lean"
    audit.write_text("import IsingBounds.Circle\nimport IsingBounds.SharpBox\n" +
                     "".join(f"#print axioms {name}\n" for name in reports))
    output = run("-R", stage, audit)
    if len(output.splitlines()) != len(reports):
        raise SystemExit(output)
    for name, line in zip(reports, output.splitlines()):
        match = re.fullmatch(re.escape(f"'{name}' depends on axioms: ") + r"\[(.+)\]", line)
        if not match or set(match[1].split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
            raise SystemExit(line)
    print(output, end="")
    out.mkdir(parents=True, exist_ok=True)
    for obj in dest.iterdir():
        copy2(obj, out / obj.name)

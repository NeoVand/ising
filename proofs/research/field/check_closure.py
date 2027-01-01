"""After verify.py, import all modules together and compare every recorded report."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import subprocess

here = Path(__file__).resolve().parent
root = here.parents[1]
project = root / "lean"
field = root / "tmp/field/oleans"
push = root / "tmp/push/17"
loops = root / "tmp/closure/replay"
twist = root / "research/push/twists/ThresholdTest.lean"
sources = [*here.rglob("*.lean"), *(root / "research/loops").glob("*.lean"),
           *(root / "research/frontier").glob("*.lean"), twist]
sources += [root / "unified" / (s + ".lean") for s in ("Diagonal", "Sides")]
sources += [root / "research/push/17" / (s + ".lean") for s in
            ("BulkBridge", "Directional", "Stable", "Homogeneous", "PhysicalCell", "CubicTorus")]
prior = ("Basic", "Circle", "Spectrum", "Roots", "SharpSum", "SharpBox")
modules = [p.stem for p in sorted(sources)] + ["IsingBounds." + s for s in prior]
if len(set(modules)) != len(modules):
    raise SystemExit("Duplicate module names")
targets, expected = [], []
for p in sorted(sources):
    names = re.findall(r"^#print axioms (\S+)", p.read_text(), re.M)
    lines = p.with_suffix(".txt").read_text().splitlines()
    if not names or len(names) != len(lines):
        raise SystemExit(f"Missing reports in {p}")
    targets.extend(names)
    expected.extend(lines)
for s in ("Ferro.disk", "partitionPoly_circle", "boxOfDisk", "Sharp.box_sum"):
    targets.append("IsingBounds." + s)
    expected.append(None)
with TemporaryDirectory() as temp:
    out = Path(temp)
    paths = [out, field, push, loops, project / ".lake/build/lib/lean"]
    paths += [p / ".lake/build/lib/lean" for p in sorted((project / ".lake/packages").iterdir())
              if p.is_dir()]
    env = os.environ.copy()
    env["PATH"] = str(Path.home() / ".elan/bin") + os.pathsep + env["PATH"]
    env["LEAN_PATH"] = os.pathsep.join(map(str, paths))

    def check(src, flags=()):
        r = subprocess.run(["lean", "-j2", "-DwarningAsError=true", *flags, src],
                           env=env, cwd=project, text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if r.returncode:
            raise SystemExit(r.stdout[:4000])
        return r.stdout.splitlines()

    # The standalone twist verifier checks its reports without retaining an object.
    check(twist, ["-R", twist.parent, "-o", out / "ThresholdTest.olean"])
    audit = out / "Together.lean"
    audit.write_text("".join(f"import {name}\n" for name in modules) +
                     "".join(f"#print axioms {name}\n" for name in targets))
    reports = check(audit, ["-R", out])
if len(reports) != len(targets):
    raise SystemExit(f"Got {len(reports)} lines for {len(targets)} targets")
for name, line, recorded in zip(targets, reports, expected):
    if recorded is not None and line != recorded:
        raise SystemExit(f"Report changed for {name}\n{line}\n{recorded}")
    if line == f"'{name}' does not depend on any axioms":
        continue
    match = re.fullmatch(re.escape(f"'{name}' depends on axioms: ") + r"\[(.+)\]", line)
    if not match or set(match[1].split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit(f"Unexpected dependencies in {line}")
print(f"PASS joint import of {len(modules)} Lean modules")
print(f"PASS {len(targets)} dependency reports for {len(set(targets))} distinct declaration names")
print("PASS allowed dependencies only: propext, Classical.choice, Quot.sound")

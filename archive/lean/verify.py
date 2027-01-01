#!/usr/bin/env python3
"""Rebuild only this project in a fresh directory and replay it with Lean's kernel."""
import concurrent.futures as cf
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

BASE = Path(__file__).resolve().parent
os.chdir(BASE)
os.environ["PATH"] = str(Path.home()/".elan/bin") + os.pathsep + os.environ["PATH"]
ROOT = "IsingBounds"
N = int(os.environ.get("JOBS", 3))
files = {p.stem: p for p in sorted(Path(ROOT).glob("*.lean"))}
files[ROOT] = Path(ROOT+".lean")
imports = re.compile(r"^import IsingBounds\.(\w+)", re.M)
allowed = {"propext", "Classical.choice", "Quot.sound"}


def call(*args, env=None):
    out = subprocess.run(args, text=True, env=env, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT)
    if out.returncode:
        raise RuntimeError(" ".join(map(str, args)) + "\n" + out.stdout)
    return out.stdout.strip()


def check_sources():
    deps = {}
    h = hashlib.sha256()
    for mod, path in files.items():
        data = path.read_text()
        if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|sorryAx)\b", data):
            raise ValueError("Unexpected token in "+str(path))
        deps[mod] = set(imports.findall(data))
        h.update(str(path).encode() + b"\0" + data.encode() + b"\0")
    seen = set()

    def walk(mod):
        if mod not in seen:
            seen.add(mod)
            for dep in deps[mod]:
                walk(dep)

    walk(ROOT)
    if seen != set(deps):
        raise ValueError("Not imported by IsingBounds.lean: "+str(set(deps)-seen))
    print(f"Source set SHA-256  {h.hexdigest()}")
    print(f"Checked import coverage for {len(deps)} project modules.")
    return deps


def run(tmp, deps):
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = str(N)
    packages = [BASE/".lake/packages"/d["name"]/".lake/build/lib/lean"
                for d in json.loads(Path("lake-manifest.json").read_text())["packages"]]
    env["LEAN_PATH"] = os.pathsep.join(map(str, [tmp, *packages]))
    (tmp/ROOT).mkdir()

    def compile_one(mod):
        path = files[mod]
        log = call("lean", "-j2", "-o", tmp/path.with_suffix(".olean"), path, env=env)
        if "sorry" in log:
            raise RuntimeError(log)
        return mod

    with cf.ThreadPoolExecutor(max_workers=N) as pool:
        running = {}
        done = set()
        while deps or running:
            for key in sorted(deps):
                if deps[key] <= done:
                    running[pool.submit(compile_one, key)] = key
                    del deps[key]
            if not running:
                raise ValueError("Cyclic imports: "+str(deps))
            for f in cf.wait(running, return_when=cf.FIRST_COMPLETED).done:
                done.add(f.result())
                del running[f]
    print(f"Fresh local Lean compilation passed for {len(done)} modules.")
    out = call("lean", "-j2", "Audit.lean", env=env)
    names = re.findall(r"^#print axioms (\S+)", Path("Audit.lean").read_text(), re.M)
    if not names or len(set(names)) != len(names):
        raise ValueError("Missing or duplicate audit targets")
    for name in names:
        line = re.search(re.escape("'"+name+"' depends on axioms:") + r"\s*\[([^\]]*)\]", out)
        if not line or not set(re.split(r",\s*", line[1].strip())) <= allowed:
            raise ValueError(name+"\n"+out)
    print(out)
    print(f"Checked axiom reports for {len(names)} named declarations.")
    replay = call("leanchecker", "-v", ROOT, env=env)
    modules = {str(p.with_suffix("")).replace(os.sep, ".") for p in files.values()}
    seen = set(re.findall(r"^replaying (\S+)", replay, re.M))
    if seen != modules:
        raise ValueError("Replay coverage mismatch: "+str(seen ^ modules))
    print("Lean kernel replay from imports passed for all project modules.")
    print(" ".join(sorted(seen)))


if __name__ == "__main__":
    print(call("lean", "--version"))
    print("mathlib", call("git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD"))
    paths = list(files.values()) + [Path("Audit.lean")]
    initial = [p.read_bytes() for p in paths]
    with tempfile.TemporaryDirectory(dir=BASE/".lake") as td:
        run(Path(td), check_sources())
    if initial != [p.read_bytes() for p in paths]:
        raise ValueError("Source changed during verification")
    print("All sources remained unchanged during verification.")

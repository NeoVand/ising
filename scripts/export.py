"""Build artifacts in a separate directory without changing the reference data."""
import argparse
from pathlib import Path
import shutil
import subprocess
from zipfile import ZipFile, ZIP_DEFLATED

ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT / "build"


def source():
    manuscript = ROOT / "manuscript"
    sources = sorted(manuscript.glob("*.tex"))
    sources += [manuscript / name for name in ("counts.pdf", "delay.pdf", "pair.pdf")]
    # Do not include the compiled manuscript, compiler logs or auxiliary files.
    out = BUILD / "ising-source.zip"
    with ZipFile(out, "w", compression=ZIP_DEFLATED, compresslevel=9) as z:
        for path in sources:
            z.write(path, path.name)
    print(out)


def stage(folder, target):
    """Copy exactly the files covered by an online resource manifest."""
    src = ROOT / folder
    for line in (src / "SHA256SUMS").read_text().splitlines():
        _, name = line.split("  ", 1)
        dest = target / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src / name, dest)


def figures():
    work = BUILD / "numerics"
    stage("numerics", work)
    subprocess.run(["uv", "run", "plots.py"], cwd=work, check=True)
    print(work / "figures")


def history():
    work = BUILD / "history"
    stage("proofs", work)
    shutil.copytree(ROOT / "archive", work, dirs_exist_ok=True,
                    ignore=shutil.ignore_patterns("__pycache__", ".lake", "tmp"))
    print(work)


if __name__ == "__main__":
    choices = {"source": source, "figures": figures, "history": history}
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifact", choices=choices)
    BUILD.mkdir(exist_ok=True)
    choices[parser.parse_args().artifact]()

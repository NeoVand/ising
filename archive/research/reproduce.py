"""Recreate all tables and compare with the supplied snapshots. Use plain Python 3.11+."""
import hashlib
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
PRL = ROOT/"prl"
TABLE = ROOT/"references/ising-lean/data/b_nk_n1_to_34.csv"

def run():
    if not __debug__:
        raise RuntimeError("Use standard Python with assertions enabled.")
    sha = hashlib.sha256(TABLE.read_bytes()).hexdigest()
    if sha != "0d96202bbdc5ed90d2a3b55c3bda7b519380f7eed95b51a73ca820c3696310e5":
        raise ValueError("The cubic coefficient file has changed.")
    print("Cubic input SHA-256",sha,flush=True)
    files = sorted(PRL.glob("*.dat")) + sorted(PRL.glob("*-moments.txt"))
    before = {p:p.read_bytes() for p in files}
    for program in ("check_coefficients", "local_rows", "pressure", "letter_figure",
                    "square", "anisotropic", "compare", "baselines", "sharp_kernel", "sharp"):
        print(f"\nRunning research/{program}.py",flush=True)
        subprocess.run([sys.executable,"-I","-c",
                        "import sys,runpy; sys.path.insert(0,'research'); "
                        f"runpy.run_path('research/{program}.py',run_name='__main__')"],
                       cwd=ROOT, check=True)
    for p in files:
        if before[p] != p.read_bytes():
            raise ValueError(f"Regenerated table changed: {p.name}")
    print(f"\nAll numerical checks passed. Reproduced {len(files)} tables byte for byte.")

if __name__ == "__main__":
    run()

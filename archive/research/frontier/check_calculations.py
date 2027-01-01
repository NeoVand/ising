"""Compare the independent finite calculations against all recorded outputs."""
from pathlib import Path
import difflib
import os
import subprocess
import sys

here = Path(__file__).resolve().parent
env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1')

def check(path, expected, *args, use_uv=False):
    cmd = (['uv', 'run'] if use_uv else [sys.executable]) + [path, *args]
    out = subprocess.check_output(cmd, text=True, cwd=here, env=env)
    reference = (here / expected).read_text()
    if reference != out:
        diff = difflib.unified_diff(reference.splitlines(True), out.splitlines(True),
                                    fromfile=expected, tofile='computed')
        raise RuntimeError(''.join(diff))
    print('PASS', expected, flush=True)

if __name__ == '__main__':
    check('alternate/check.py', 'alternate/check.txt')
    for name in ('cycle', 'branches', 'numeric'):
        check(f'closed/{name}.py', f'closed/{name}.txt', use_uv=True)
    check('crosscheck/convex.py', 'crosscheck/convex.txt')
    for n in (8, 10, 12):
        check('crosscheck/boxes.py', 'crosscheck/boxes' + (str(n) if n>8 else '') + '.txt', str(n))


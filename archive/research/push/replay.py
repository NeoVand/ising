"""Run from any directory. Non-Lean checks with saved transcripts."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from subprocess import check_output
import os,sys
root=Path(__file__).resolve().parent
def run(p):
    command=['uv','run'] if '# /// script' in p.read_text() else [sys.executable,'-B']
    record=p.with_suffix('.txt')
    out=check_output(command+[p.name],cwd=p.parent,text=True,
        env={**os.environ,'PYTHONDONTWRITEBYTECODE':'1','OPENBLAS_NUM_THREADS':'1','OMP_NUM_THREADS':'1'})
    if out.strip()!=record.read_text().strip():
        print(p,'first divergence',next(((x,y) for x,y in zip(out.splitlines(),record.read_text().splitlines()) if x!=y),None))
        raise ValueError('Inspect transcript mismatch '+str(p))
    print('PASS',p.relative_to(root),'matching transcript',flush=True)
tests=sorted(p for p in root.glob('*/*.py') if p.name not in ['build.py','verify.py'] and p.with_suffix('.txt').exists())
with ThreadPoolExecutor(3) as pool:
    list(pool.map(run,tests))
print('PASS',len(tests),'transcripts')


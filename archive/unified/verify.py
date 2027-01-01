"""Replay the archive's standard-library checks without modifying any input."""
from pathlib import Path
from csv import DictReader
import difflib
import re
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
for name in ['winding/disagreement', 'winding/replicas', 'unified/shape',
             'unified/joint', 'unified/slopes', 'unified/fcc', 'unified/three_seams',
             'unified/opus_checks/run']:
    saved = (root / (name + '.txt').replace('opus_checks/run.txt','opus_checks/checks.txt')).read_text()
    new = subprocess.check_output([sys.executable, '-B', name + '.py'], cwd=root, text=True)
    if saved != new:
        sys.exit(''.join(difflib.unified_diff(saved.splitlines(True), new.splitlines(True),
                                             fromfile=name+'.txt', tofile='recomputed')))
    print('PASS', name)

def rows(path):
    with path.open() as f:
        yield from DictReader(f)

grid = [r for group in ['unified/shape*.csv', 'winding/replicas*.csv']
        for path in root.glob(group) for r in rows(path)]
joint = list(rows(root/'unified/joint.csv'))
assert len(grid) == 1408 and len(joint) == 160
assert sum(int(r['steps']) for r in grid) == 11534336
assert sum(int(r['steps']) for r in joint) == 14155776
seeds = [r['seed'] for r in grid]
seeds.extend(r[key] for r in joint if r['half']=='0'
             for key in ('seed_s','seed_t','seed_bonds'))
assert len(seeds) == len(set(seeds))
print('PASS sample totals and distinct seeds')

tex = (root/'unified/manuscript.tex').read_text()
for label, refs in [('label','(?:ref|eqref|pageref)'), ('bibitem','cite')]:
    ids = re.findall(r'\\'+label+r'\{([^}]+)\}', tex)
    used = {x for s in re.findall(r'\\'+refs+r'\{([^}]+)\}',tex) for x in s.split(',')}
    assert len(set(ids))==len(ids) and used.issubset(ids), (label, used-set(ids))
    print('PASS',len(ids),label,'targets')
checks=0
for name in ['winding/Limit','winding/Magnetic','unified/Sides', 'unified/Diagonal']:
    src=(root/(name+'.lean')).read_text()
    log=(root/(name+'.txt')).read_text().splitlines()
    assert len(log)==src.count('#print axioms ')
    identifiers = re.findall(r'^#print axioms (\S+)',src,re.M)
    assert len(identifiers) == len(log)
    for theorem, line in zip(identifiers,log):
        allowed = '[propext]' if theorem in {'IsingDiagonal.detect_type','IsingDiagonal.total_implies_union'} else '[propext, Classical.choice, Quot.sound]'
        assert line == f"'{theorem}' depends on axioms: {allowed}", (theorem, line)
    checks+=len(log)
assert checks==66
print('PASS recorded outputs of 66 Lean axiom checks. Use the Lean commands to recompile.')


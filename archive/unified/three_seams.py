"""Analyze the three-seam indicator and its difference from the union using paired chains."""
from pathlib import Path
from csv import DictReader
from statistics import mean,stdev
from math import sqrt
from collections import defaultdict

root = Path(__file__).resolve().parent
counts = defaultdict(lambda:defaultdict(lambda:[0,0,0]))
with (root/'joint.csv').open() as inp:
    for row in DictReader(inp):
        n, chain, samples, union, signature, xy, yz, xz = [
            int(row[k]) for k in 'n chain steps any xor_xyz both_xy both_yz both_xz'.split()]
        assert 0 <= union-signature <= xy+yz+xz
        block = counts[n][chain]
        block[0] += samples
        block[1] += signature
        block[2] += union-signature
def summary(x):
    return (mean(x),stdev(x)/sqrt(len(x)))
print('K=0.221654626 h=0.10; 16 chains per n. Paired difference uses the same bonds.')
print(' n      q_123           SE    union-q_123        SE    missed samples')
pressures = {int(row.split()[0]):float(row.split()[2]) for row in (root/'cylinder.txt').read_text().splitlines()[1:] if row.split()[1]=='0.10'}
for n,blocks in sorted(counts.items()):
    assert len(blocks)==16
    q,eq = summary([t/s for s,t,d in blocks.values()])
    delta,ed = summary([d/s for s,t,d in blocks.values()])
    print(f'{n:2}  {q:.9f}  {eq:.9f}  {delta:.9f}  {ed:.9f}   {sum(d for s,t,d in blocks.values()):7d}')
    if n in pressures:
        plus,ep = summary([pressures[n]-(2*t+d)/(6*s*n**3) for s,t,d in blocks.values()])
        print(f'    improved estimate {plus:.10f} paired SE {ep:.3e}; shift {delta/(6*n**3):.3e} SE {ed/(6*n**3):.3e}')
    if n==3:
        ref = float(next(l.split()[-1] for l in (root/'fcc.txt').read_text().splitlines()
                         if l.split()[:2]==['0.10','3']))
        assert abs(ref-q)<5*eq
        print(f'    n=3 exact histogram reference {ref:.13f}; difference {(q-ref)/eq:+.3f} SE')
print('A zero count cannot resolve the corresponding probability or its uncertainty.')

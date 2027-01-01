"""Independent-chain standard errors. Requires only the standard library."""
from pathlib import Path
from collections import defaultdict
from csv import DictReader
from statistics import mean, stdev
from math import sqrt, expm1, log, log1p
here = Path(__file__).resolve().parent
baseline = {}
for s in (here.parent/"critical/spectrum.txt").read_text().splitlines():
    if s[0:2] in ['3 ','4 ']:
        t=s.split()
        baseline[int(t[0]),0] = -expm1(-2*float(t[3]))
for s in (here/'box_test.txt').read_text().splitlines():
    if s.startswith("3 "):
        t=s.split()
        g=float(t[2])
        for j in range(2):
            baseline[int(t[1]),2**j*g] = -expm1(-2*float(t[4+j]))
def stats(x):
    return mean(x), stdev(x)/sqrt(len(x))
data=defaultdict(list)
splits=defaultdict(list)
import sys
runs = sorted(here.glob('replicas*.csv')) if len(sys.argv)==1 else [Path(p) for p in sys.argv[1:]]
seen=set()
for path in runs:
    with path.open() as f:
        rows=list(DictReader(f))
    for row in rows:
        n,g,steps,a,b,c = (int(row[k]) for k in ('n','g','steps','first','second','repeat'))
        assert row['seed'] not in seen
        seen.add(row['seed'])
        assert a<=steps//2 and b<=steps//2 and c<=steps
        data[n,g].append((a+b+c)/(2*steps))
        splits[n,g].append((a-b)/(steps/2))
assert len(data)==20
print('chains per point:',len(runs)*8)
print("K=0.221654626 literal. Uniform h=g/n^2.48. P is odd z winding in the disagreement bonds.")
print("Each chain averages two conditional bond draws per retained spin pair. SE across independent chains.")
print(" n g       P        SE    exact     z       W      SE(W)   half diff/SE")
W={}
for (n,g),obs in sorted(data.items()):
    assert len(obs)==8*len(runs)
    p,se=stats(obs)
    w=-.5*log1p(-p)
    sw=.5*se/(1-p)
    W[n,g]=w,sw
    dh,sh=stats(splits[n,g])
    exact = baseline.get((n,g))
    compare = f"{exact:.6f} {(p-exact)/se:5.2f}" if exact else "       -     -"
    print(f"{n:2} {g}  {p:.6f}  {se:.6f} {compare}  {w:.6f} {sw:.6f} {dh/sh:7.2f}")

print(" n g   -log[W(g)-W(2g)]  SE   result/g^(1/2.48)   SE")
for n in sorted({i for i,_ in W}):
    for g in [1,2]:
        if (n,g*2) not in W: continue
        a,u=W[n,g]
        b,v=W[n,2*g]
        r=-log(a-b)
        s=sqrt(u*u+v*v)/(a-b)
        y=g**(1/2.48)
        print(f"{n:2} {g}  {r:12.6f}    {s:.6f}    {r/y:.6f}     {s/y:.6f}")
print("Propagation of probability errors uses the delta method. Finite-size and equilibration bias are excluded.")

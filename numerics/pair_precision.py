# /// script
# dependencies = ["mpmath>=1.3"]
# ///
"""High-precision check of all plotted small spectral weights on the 3 by 3 section."""
from planes import orbits, inside
from pathlib import Path
from csv import DictReader
import mpmath as m
m.mp.dps=55
n=len(orbits)
occ=[o[0].bit_count() for o in orbits]
edges=[inside(o[0]) for o in orbits]
rows=list(DictReader(Path(__file__).with_name("pair_check.csv").open()))
for f in range(1,4):
    b=f+1
    def entry(i,j):
        return sum(b**(orbits[i][0]&x).bit_count() for x in orbits[j])*m.sqrt(m.mpf(len(orbits[i]))/len(orbits[j]))
    A=[[entry(i,j) for j in range(n)] for i in range(n)]
    errors=[m.mpf(0)]*2
    for row in rows:
        if int(row['f'])!=f or float(row['h'])>3.05: continue
        z=m.exp(-2*m.mpf(row['h']))/b**3
        D=[m.sqrt(z**a*b**e) for a,e in zip(occ,edges)]
        L=m.matrix([[D[i]*v*D[j] for j,v in enumerate(r)] for i,r in enumerate(A)])
        eig,V=m.eigsy(L)
        coords=V.T*m.matrix([a*V[i,n-1] for i,a in enumerate(occ)])
        weights=[x**2 for x in coords][:n-1]
        for j,(label,num) in enumerate([('weight',weights[-2]),('residual',sum(weights[:-2]))]):
            errors[j]=max(errors[j],abs(num/sum(weights)/m.mpf(row[label])-1))
    print('f',f,'max relative errors:',*[m.nstr(x,6) for x in errors],flush=True)
    assert max(errors)<m.mpf('0.0001')

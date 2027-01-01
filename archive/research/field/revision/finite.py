# /// script
# dependencies = ["numpy>=2.0", "threadpoolctl"]
# ///
"""Independent finite spin calculation for a 3x3 square section.
The uniform weights are integers times one common factor per site.
All interval endpoints for normalized sector powers are outward rational.
Only the comparison eigenvalues and plotted decimals are floating point.
"""
import csv
from math import log, isqrt, sqrt
from itertools import product
from pathlib import Path
from fractions import Fraction as F
import numpy as np
from threadpoolctl import threadpool_limits
here=Path(__file__).resolve().parent
side=3
n=side
sites=list(product(range(n),repeat=2))
N=2**len(sites)
def sh(i,w):
    a,b=sites[i]
    return ((a+w[0])%n)*n+(b+w[1])%n
move={w:[sum(((x>>i)&1)<<sh(i,w) for i in range(9)) for x in range(N)] for w in sites}
orbits={x: {move[w][x]:w for w in sites} for x in range(N) if x==min(move[w][x] for w in sites)}
order=list(orbits)
images=list(orbits.values())
zero=(0,0)
reps=[zero,(1,0),(1,1)]
nc=[1,4,4]
def phase(q,w): return (q[0]*w[0]+q[1]*w[1])%n
def parity(x):return (x^move[(0,1)][x]).bit_count()+(x^move[(1,0)][x]).bit_count()
walls=[parity(x) for x in range(N)]
def radical(x,up):
    scale=10**48
    v=isqrt((x.numerator*scale**2)//x.denominator)
    return F(v+int(up),scale)
def bounds(z):
    L=F(z[0,12],z[0,6])
    U=radical(F(z[0,12]),True)
    result=[]
    for i in range(3):
        b=int(i==0)
        sm=max(0,z[i,3]/radical(U,True)-b)
        sp=z[i,3]/radical(L,False)-b
        tm=max(0,z[i,6]/U-b)
        tp=z[i,6]/L-b
        low=tm/sp
        high=min(sp,radical(tp,True))
        assert 0<low<=high and sm>0
        result.append((low,high,sm,sp))
    return L,U,result
def contract(p,b,r,d):
    D=[p**(18-u)*b**u*r**x.bit_count()*d**(9-x.bit_count()) for x,u in enumerate(walls)]
    vals={(w,k):0 for w in sites for k in (3,6,12)}
    for x,img in orbits.items():
        row=[0]*N
        row[x]=1
        for t in range(1,13):
            for j in (1,2,4,8,16,32,64,128,256):
                for start in range(0,N,2*j):
                    for u in range(start,start+j):
                        a,c=row[u],row[u+j]
                        row[u]=p*a+b*c
                        row[u+j]=b*a+p*c
            row=[a*c for a,c in zip(row,D)]
            if t in (3,6,12):
                for w in sites: vals[w,t]+=len(img)*row[move[w][x]]
    z={}
    for t in (3,6,12):
        for j,q in enumerate(reps):
            a=sum((2 if phase(q,w)==0 else -1)*vals[w,t] for w in sites)
            assert a%18==0 and a>0
            z[j,t]=a//18
        for w in sites:
            assert sum((2 if phase(q,w)==0 else -1)*z[sum(i!=0 for i in q),t] for q in sites)==2*vals[w,t]
    return z,D,vals
def check(p,b,r,d):
    z,D,vals=contract(p,b,r,d)
    L,U,ranges=bounds(z)
    spectra=[]
    ph=np.exp(2j*np.pi*np.arange(3)/3)
    for q in reps:
        basis=[s for s in order if all(phase(q,w)==0 for w in sites if move[w][s]==s)]
        m=np.zeros((len(basis),len(basis)),dtype=complex)
        for i,s in enumerate(basis):
            for j,v in enumerate(basis):
                h=0j
                for y,w in orbits[v].items():
                    diff=(s^y).bit_count()
                    h+=ph[phase(q,w)]*p**(9-diff)*b**diff
                m[i,j]=sqrt(D[s]*D[v]*len(orbits[s])/len(orbits[v]))*h
        assert np.max(abs(m-m.T.conj()))<2e-14*np.max(abs(m))
        spectra.append(np.linalg.eigvalsh(m)[::-1])
    top=spectra[0][0]
    assert all(min(spec)>0 for spec in spectra)
    assert abs(float(F(z[0,12])/F(float(top))**12) - sum((spectra[0]/top)**12))<1e-12
    band=0.
    fields=[.5*log(p/b), .5*log(r/d)]
    for i,spec in enumerate(spectra):
        s=spec[int(i==0):]/top
        a=s[0]**3
        band+=a*nc[i]
        total=sum(s**3)
        lo,hi,sm,sp=ranges[i]
        assert float(lo)-1e-12<a<float(hi)+1e-12
        assert float(sm)-1e-12<total<float(sp)+1e-12
        fields.extend([float(lo/sp),a/total,float(min(1,hi/sm)),float(lo),a,float(hi),-log(s[0]),-log(s[1])])
    lower=sum(nc[j]*ranges[j][0] for j in range(3))
    upper=sum(nc[j]*ranges[j][1] for j in range(3))
    pwidth=(log(float(U/L))/6/9+2*float(upper-lower)/27)
    fields.extend([float(lower),band,float(upper),pwidth,
        1-float(F(vals[zero,6],vals[zero,3]**2)),
        1-float(F(vals[(2,0),6],vals[(1,0),3]**2))])
    print('e2K',p,b,'e2h',r,d,'band powers',*[f'{a:.7g}' for a in fields[-6:-3]],flush=True)
    raw=[p,b,r,d]+[z[i,t] for i in range(3) for t in (3,6,12)]
    return fields,raw
if __name__=='__main__':
    with threadpool_limits(limits=1):
        header=['K','h']+[f'{name}{typ}' for typ in ['00','10','11'] for name in ['frac_lo','frac','frac_hi','lo','power','hi','E1','E2']]+['band_lo','band','band_hi','pressure_width','deficit0','deficit1']
        raw=['p','b','r','d']+[f'Z{typ}_{t}' for typ in ['00','10','11'] for t in (3,6,12)]
        rows=[]
        for p,b in [(3,2),(7,4)]:
            for u in [1,2,3,4,5,6,7,8,10,12,14,16,20,24,28,32,40,48,56,64,80,96,112,128,144,160,192,224,256,320,384,448,512]:
                ratio=F(128+u,128)
                rows.append(check(p,b,ratio.numerator,ratio.denominator))
        for i,(file,hdr) in enumerate([('sectors.csv',header),('integers.csv',raw)]):
            with open(here/file,'w') as f:
                wr=csv.writer(f)
                wr.writerow(hdr)
                for x in rows: wr.writerow(x[i])
        print('Verified',len(rows),'models.')


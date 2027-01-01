# /// script
# dependencies = ["python-flint>=0.8"]
# ///
"""Quadrature and convexity certificates. Reproduce with uv run pressure.py.
The CSV supplies exact input rows. Arb balls enclose the subsequent operations.
"""
from pathlib import Path
import csv,math
from flint import arb,arb_mat,acb_poly,ctx
ctx.prec=640
def rows():
    tab=[[] for _ in range(35)]
    path=Path(__file__).resolve().parents[2]/'references/ising-lean/data/b_nk_n1_to_34.csv'
    with path.open() as f:
        for row in csv.DictReader(f):
            n,k,b=(int(row[v]) for v in ['n','k','b_nk'])
            assert k==len(tab[n])
            tab[n].append(b)
    return tab

def moments(K,tab):
    y=(-4*K).exp()
    E=[arb(1)]
    for n,B in enumerate(tab[1:],1):
        p=arb(0)
        for b in reversed(B): p=p*y+b
        E.append(2*((1-y)/4)**n*p)
    return E # E[(1-s)^j]

def radau(E,endpoint):
    # Node variable v = 1-s. Integrate (v-endpoint) p(v), with monic
    # orthogonal p of degree n for that fixed endpoint.
    n=(len(E)-1)//2
    f=[E[j+1]-endpoint*E[j] for j in range(2*n)]
    c=arb_mat([[f[i+j] for j in range(n)] for i in range(n)]).solve(
        arb_mat([[-f[n+i]] for i in range(n)]))
    poly=acb_poly([c[j,0] for j in range(n)]+[1])
    rr=poly.roots(tol=1e-90,maxprec=640)
    assert len(rr)==n and all(z.imag.contains(0) for z in rr)
    nodes=[r.real for r in rr]+[arb(endpoint)]
    assert all(0<v<1 for v in nodes[:-1])
    assert all(not v.overlaps(u) for i,v in enumerate(nodes) for u in nodes[:i])
    w=arb_mat([[v**i for v in nodes] for i in range(n+1)]).solve(
        arb_mat([[e] for e in E[:n+1]]))
    assert all(w[j,0]>0 for j in range(n+1))
    for i in range(2*n+1):
        assert sum(w[j,0]*v**i for j,v in enumerate(nodes)).overlaps(E[i])
    return [(1-v,w[j,0]) for j,v in enumerate(nodes)]

def pressure(Q,H):
    return sum(w*(s+H.sinh()**2).log() for s,w in Q)/2
def tangent(Q,H):
    t=H.sinh()**2
    return pressure(Q,H)-H*(t*(1+t)).sqrt()*sum(w/(s+t) for s,w in Q)

def bound(E):
    L,U=radau(E,1),radau(E,0)
    # Floating point selects a trial h only. The inequality holds for any h>0.
    p=[(float(s),float(w)) for s,w in L]
    def deriv(h):
        t=math.sinh(h)**2
        return sum(w*((1+2*t)*s-t)/(s+t)**2 for s,w in p)
    left,right=-1100,0
    while left+1<right:
        mid=(left+right)//2
        if deriv(2**(mid/10))>0:right=mid
        else:left=mid
    a,b=2**(left/10),2**(right/10)
    for _ in range(60):
        m=(a+b)/2
        if deriv(m)>0:b=m
        else:a=m
    H=arb(a)
    lower=tangent(L,H)
    upper=pressure(U,arb(0))
    assert lower<upper
    return lower,upper,H,L[-1][1]

def trunc(E):
    from math import comb
    g=[arb(1)]
    for n in range(1,len(E)):
        g.append((4**n*E[n]-comb(2*n,n))/2-sum(comb(2*n,n+j)*g[j] for j in range(1,n)))
    return -sum(a/j for j,a in enumerate(g[1:],1))
def enclosing(x,y,digits=21):
    def decimal(v):return str(v//10**digits)+'.'+str(v%10**digits).zfill(digits)
    return decimal(int((x*10**digits).lower().floor().unique_fmpz())),decimal(int((y*10**digits).upper().ceil().unique_fmpz()))
if __name__=='__main__':
    tab=rows()
    print('K rows lower upper width raw_series trial_field endpoint_weight')
    for k in ('0.10','0.15','0.18','0.20','0.2043803','0.21','0.221654626','0.23','0.25','0.30','0.5'):
        K=arb(k)
        E=moments(K,tab)
        for n in (8,16,24,34):
            L,U,H,w=bound(E[:n+1])
            a=trunc(E[:n+1])+3*K
            lo,hi=enclosing(3*K+arb(2).log()+L,3*K+arb(2).log()+U)
            print(k,n,lo,hi,'%.5e'%float(U-L),a.str(18,radius=False),'%.4g'%float(H),'%.4g'%float(w),flush=True)


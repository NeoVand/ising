"""Independent pressure comparisons using only the leading cylinder eigenvalue.
Run with uv run --with numpy --with scipy python unified/compare.py
"""
from pathlib import Path
from statistics import mean
from joint import read,se
import numpy as np
from scipy.linalg import eigh
from bulk import K,coeffs,bulk
home=Path(__file__).resolve().parent

def radau(G,h):
    # T_i T_j=(T_{i+j}+T_{i-j})/2. With t=+1 or -1,
    # compute multiplication by x in the norm (1-t*x)dmu.
    g=np.array([1.]+[float(G[k]) for k in range(1,35)])
    i,j=np.indices((17,17))
    def shifted(k):
        return .5*(g[abs(i-j+k)]+g[abs(i+j+k)])
    def gram(k):
        return .5*(shifted(k)+shifted(-k))
    A,B,C=gram(0),gram(1),.5*(gram(0)+gram(2))
    q=np.exp(-2*h)
    for t in [1,-1]:
        a,b=A-t*B,B-t*C
        x,v=eigh(b,a)
        assert np.all(abs(x)<1)
        weights=(a[0]@v)**2/(1-t*x)
        x=np.r_[x,t]
        weights=np.r_[weights,1-weights.sum()]
        assert np.all(weights>0)
        err=max(abs(weights@np.polynomial.chebyshev.chebvander(x,34)-g))
        assert err<2.e-12
        val=3*K+h+.5*(weights@np.log(1+q*q-2*q*x))
        print(f'endpoint {t:+d}  Radau pressure {val:.12f}  maximum moment error {err:.3g}')

def main():
    G=coeffs()
    lines=[line.split() for line in (home/'cylinder.txt').read_text().splitlines()[1:]]
    cyl={(float(h),int(n)):(float(p),float(gap)) for n,h,p,gap,*_ in lines}
    assert len(cyl)==16
    for line in (home/'transfer.txt').read_text().splitlines():
        n,gap,q,p=map(float,line.split())
        assert abs(cyl[.1,int(n)][1]-gap)<1.e-10
    print('h n      cylinder - P34      gap')
    for h in [.25,.5,1.]:
        p,b=bulk(h,G)
        for n in range(2,6):
            x,y=cyl[h,n]
            print(f'{h:.2f} {n}    {x-p:.9g}   {y:.10f}')
    print('h=0.10. P34 and its absolute tail bound:',*bulk(.1,G))
    radau(G,.1)
    print('n   cylinder       q_union/(3n^3)     estimate       sampling SE')
    for n,rr in read().items():
        if n>5: continue
        u=[sum(rr[j,k][1][3] for k in (0,1))/32768 for j in range(16)]
        est=cyl[.1,n][0]
        y=mean(u)/(3*n**3)
        print(f'{n}  {est:.10f}   {y:.10f}    {est-y:.10f}     {se(u)/(3*n**3):.4g}')
    print('Sampling SE excludes finite-size bias, transfer errors and errors in the input moments.')
if __name__=='__main__':
    main()


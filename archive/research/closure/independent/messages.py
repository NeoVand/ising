# /// script
# dependencies = ["numpy>=1.26"]
# ///
"""Real link integral with a finite message budget, by direct tree recursion.
The Fourier/Legendre quadratures and the comparison series are diagnostics.
"""
from pathlib import Path
from fractions import Fraction
from collections import Counter
from math import log,tanh,cosh
import itertools,sys
import numpy as np
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from check_coefficients import HIGH_T

def run(x,Lmax,N,M):
    zero=(0,0,0)
    points=sorted([z for z in itertools.product(range(-Lmax,Lmax+1),repeat=3)
                   if sum(map(abs,z))<=Lmax],key=lambda z:sum(map(abs,z)))
    moves={i:[p for p in points[1:] if sum(map(abs,p))<=i] for i in range(Lmax+1)}
    nodes,weights=np.polynomial.legendre.leggauss(M)
    nodes=(nodes+1)*.5
    p=2*np.pi*np.arange(N)/N
    A=2*np.cos(p)
    W=1/(1-x*(A[:,None,None]+A[None,:,None]+A[None,None,:]))
    b=W.mean();K=b*x
    a=W/b-1
    det=-.5*np.log1p(a).mean()
    g=np.fft.ifftn(a).real
    pg=log(2)+.5*(b-1-log(b)+np.log(W).mean())
    ref=log(2)+3*log(cosh(K))+sum(float(Fraction(t))*tanh(K)**(2*j) for j,t in enumerate(HIGH_T,1))
    idx=np.array(list(itertools.product(range(-2*Lmax,2*Lmax+1),repeat=3)),int).T
    u=np.array([np.fft.ifftn(lam*a/(1+lam*a)).real[tuple(idx)] for lam in nodes])
    du=np.array([np.fft.ifftn(a/(1+lam*a)**2).real[tuple(idx)] for lam in nodes])
    U={tuple(z):v for z,v in zip(idx.T,u.T)}
    dU={tuple(z):v for z,v in zip(idx.T,du.T)}
    V={z:np.tanh(v) for z,v in U.items()}
    def sub(a,b):return (a[0]-b[0],a[1]-b[1],a[2]-b[2])
    def add(a,b):return (a[0]+b[0],a[1]+b[1],a[2]+b[2])
    print('x',x,'K %.12f'%K,'34th-degree comparison P-Pg %.12g'%(ref-pg),flush=True)
    for L in range(1,Lmax+1):
        # For each pinned-site orbit use the orientation of its representative.
        mult=Counter(tuple(sorted(map(abs,z))) for z in moves[L])
        pins={w:np.array([U[sub(w,z)] for z in mult]) for w in points}
        mask={w:np.array([w!=z for z in mult])[:,None] for w in points}
        coeff=np.array([m*dU[z] for z,m in mult.items()])
        def rec(path,budget):
            i=path[-1]
            H=pins[i].copy()
            for y,next_child in zip(path[:-2],path[1:-1]):
                if i<next_child: H+=U[sub(i,y)]
                else: H-=U[sub(i,y)]
            for z in moves[budget]:
                j=add(i,z)
                if j not in path:
                    H+=np.arctanh(V[z]*rec(path+(j,),budget-sum(map(abs,z))))
            return np.tanh(H)*mask[i]
        corr=rec((zero,),L)
        correction=det+.25*weights@(dU[zero]+(coeff*corr).sum(axis=0))
        gaussian=np.array([g[z]*nodes for z in mult])
        shifted=.25*weights@(coeff*(corr-gaussian)).sum(axis=0)
        print('budget %d  direct %.12g  shifted %.12g  shifted minus comparison %+.5g'%
              (L,correction,shifted,pg+shifted-ref),flush=True)

if __name__=='__main__':
    M,N,Lmax=map(int,sys.argv[1:]) if len(sys.argv)>1 else (32,48,5)
    print('Quadrature nodes',M,'grid',N,'budget',Lmax)
    for x in (.10,.159):
        run(x,Lmax,N,M)

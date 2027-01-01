"""Compare box pressures against the 34 bulk fugacity coefficients, Li et al., arXiv:2612.31314v1."""
from decimal import Decimal as D, localcontext
from math import comb,log,log1p
from csv import DictReader
from pathlib import Path
from hashlib import sha256
import numpy as np
root=Path(__file__).resolve().parents[1]
from field_spectrum import spectrum,K

def coeffs():
    src=root/'references/ising-lean/data/b_nk_n1_to_34.csv'
    # The archive supplies evaluated moments at this K only. The external
    # integer polynomials, when available, enable an independent inversion.
    cache=Path(__file__).with_name('G34.txt')
    assert str(K)=='0.221654626'
    cached={int(i):D(t) for i,t in (row.split() for row in cache.read_text().splitlines())}
    assert list(cached)==list(range(1,35)) and all(abs(x)<=1 for x in cached.values())
    if not src.exists():
        return cached
    assert sha256(src.read_bytes()).hexdigest()=='0d96202bbdc5ed90d2a3b55c3bda7b519380f7eed95b51a73ca820c3696310e5'
    b={n:[] for n in range(1,35)}
    with src.open() as f:
        for row in DictReader(f):
            n=int(row['n'])
            assert int(row['k'])==len(b[n])
            b[n].append(int(row['b_nk']))
    with localcontext() as ctx:
        ctx.prec=100
        y=(-4*D(str(K))).exp()
        G={}
        for n in range(1,35):
            a=sum(D(v)*y**j for j,v in enumerate(b[n]))
            G[n]=(1-y)**n*a-comb(2*n,n)//2-sum(comb(2*n,n+j)*G[j] for j in range(1,n))
            assert abs(G[n])<=1
        assert G==cached
        return G

def bulk(h,G):
    with localcontext() as ctx:
        ctx.prec=80
        q=(-2*D(str(h))).exp()
        p=3*D(str(K))+D(str(h))-sum(G[j]*q**j/j for j in G)
        return float(p),float(q**35/(35*(1-q)))

if __name__=='__main__':
    G=coeffs()
    print(f'K={K}; ordinary fugacity series through 34 (table assumed correct). Tail excludes roundoff.')
    print('h   n  p_bulk34          tail       p_n-p34      p_n,n,2n-p34  corrected-p34     abs_gain   W/(n^3*raw)')
    for h in [.25,.5,1.]:
        p,b=bulk(h,G)
        for n in [2,3,4]:
            w=spectrum(n,field=h,return_eigenvalues=True)
            t=(np.maximum(w[1:]/w[0],0))**n
            x=log1p(t.sum())
            z=.5*log1p(t@t)
            raw=(n*log(w[0])+x)/n**3-p
            twice=(n*log(w[0])+z)/n**3-p
            delta=(x-z)/n**3
            correct=raw-3*delta
            assert abs(correct-(3*twice-2*raw)) < 2e-15
            print(f'{h:4.2f} {n} {p:.14f} {b:.3e} {raw:.9e} {twice:.9e} {correct:+.9e} {raw/abs(correct):8.2f} {delta/raw:.8f}',flush=True)

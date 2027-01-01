"""Independent high-temperature jet of the pinned checkerboard formula.

Only Python's standard library. Supply the desired even order on the command
line, e.g. python3 jets.py 10. No external tabulated values enter the algorithm.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
from math import comb
from fractions import Fraction
import sys

def tanh(n, order):
    """tanh(n arctanh(t)), Taylor coefficients"""
    if n < 0: return [-x for x in tanh(-n,order)]
    a = [0]*(order+1)
    for i in range(1,order+1,2):
        a[i] = comb(n,i)-sum(comb(n,j)*a[i-j] for j in range(2,min(i,n+1),2))
    return a

def local(order):
    powers = {}
    for k in [1,3,5]:
        a = [0]*(order+1)
        for neg in range(7):
            mult = sum((-1)**j*comb(k,j)*comb(6-k,neg-j)
                       for j in range(max(0,neg-6+k),min(k,neg)+1))
            for i,v in enumerate(tanh(6-2*neg,order)):
                a[i] += mult*v
        assert all(x%64 == 0 for x in a)
        powers[k] = {i:x//64 for i,x in enumerate(a) if x}
        assert min(powers[k])==k
    return powers

origin = (0,0,0)
directions = [(i,s) for i in range(3) for s in [-1,1]]
@lru_cache(None)
def neighbors(x):
    out=[]
    for i,s in directions:
        y=list(x); y[i]+=s
        out.append(tuple(y))
    return out

def jets(order):
    assert order >= 2
    coeff = local(order)
    @lru_cache(None)
    def terms(x):
        # Pinned variables have value +1. Each term is a Walsh monomial.
        grouped = defaultdict(int)
        for k,c in coeff.items():
            for group in combinations(neighbors(x),k):
                B=frozenset(y for y in group if y>=origin)
                for i,w in c.items():
                    grouped[B,i]+=w
        return sorted((i,B,w) for (B,i),w in grouped.items() if w)
    # State (A,j,r) records the active parity set, power of t and maximum
    # number of active sites on any completed layer after the initial one.
    empty=frozenset()
    now={(frozenset({origin}),0,0):1}
    final=defaultdict(int)
    for step in range(1,order+1):
        nxt=defaultdict(int)
        for (A,j,r),w in now.items():
            if not w: continue
            layer={(empty,j):w}
            for remaining,x in enumerate(sorted(A),1):
                new=defaultdict(int)
                L=len(A)-remaining
                for (B,i),v in layer.items():
                    if not v: continue
                    for k,C,u in terms(x):
                        if i+k+L>order: break
                        D=B^C
                        # Subsequent factors must pay at least one order each.
                        # Each existing site also costs one to cancel or absorb.
                        if i+k+len(D)>order: continue
                        new[D,i+k]+=u*v
                layer=new
            for (B,i),v in layer.items():
                if B:
                    nxt[B,i,max(r,len(B))]+=v
                else:
                    final[step,i,r]+=v
        now={k:v for k,v in nxt.items() if v}
    assert not now
    return final

def pressure(m):
    """F(t)=3 log(1+t)-log(1+m(t)), via its logarithmic derivative."""
    assert not m[0]
    d=[0]*len(m)
    for n in range(1,len(m)):
        d[n]=n*m[n]-sum(m[j]*d[n-j] for j in range(1,n))
    return [Fraction(3*(-1)**(n+1)-d[n],n) for n in range(1,len(m))]

if __name__=='__main__':
    order=int(sys.argv[1]) if len(sys.argv)>1 else 10
    z=jets(order)
    M=[0]*(order+1)
    for r in range(order//2+1):
        for (step,j,b),c in z.items():
            if r==b: M[j]+=c
        print('cap', r, 'F[t^1..t^%d]' %order, *pressure(M))
    print('m[t^1..t^%d]' %order, *M[1:])
    print('peak contributions to m at order 8 by depth (rows) and peak (cols)')
    if order>=8:
        for i in range(1,9):
            print(i, *[z[i,8,r] for r in range(5)])
    # Tabulated values used only for comparison.
    ref=['0','0','0','3','0','22','0','375/2','0','1980','0','24044','0','319170']
    assert list(map(str,pressure(M)))[:len(ref)]==ref[:order]

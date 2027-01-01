"""Check the first two fully resummed interaction coefficients by two routes.
Only Python's standard library is needed. w = exp(-4K) is an exact rational.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from functools import lru_cache

theta = F(8,17)
r = F(1,4)
def make(w):
    a,b,c=((1-w**j)/(1+w**j) for j in [1,2,3])
    walsh={1:(c+4*b+5*a)/32,3:(c-3*a)/32,5:(c-4*b+5*a)/32}
    # A pair (q,A) means q off-line variables and a tuple of line heights.
    def dG(q, A):
        z=1-c**q
        for j,h in enumerate(A):
            z+=(1-c)*c**(q+len(A)-j-1)*(1-r**(1+h))
        return z/(1-theta)
    @lru_cache(None)
    def D(k):
        row=defaultdict(F)
        for j,u in walsh.items():
            # Two permanent pins, two off-line neighbors, two along the line.
            for mask in combinations(range(6),j):
                q=sum(i in mask for i in [2,3])
                A=tuple(k+step for i,step in [(4,-1),(5,1)] if i in mask and k+step>=0)
                row[q,A]+=u
        for i in [-1,1]:
            if k+i>=0: row[0,(k+i,)]-=theta/2
        return [(q,A,x) for (q,A),x in row.items() if x and (q or A)]
    def H(k):
        return sum(x*dG(q,A) for q,A,x in D(k))
    # For k>=1 H(k)=A+B*4^(-k). The root reflection weight is 17/16*4^(-k).
    B=(H(1)-H(2))/(r-r*r)
    A=H(1)-B*r
    assert H(3)==A+B*r**3
    h1=dG(0,(0,))
    h2=F(17,16)*(H(0)+A*r/(1-r)+B*r*r/(1-r*r))

    # Independently truncate both free runs, using only one-step shifts.
    # Here S shifts the whole group, dropping sites at their first killing.
    @lru_cache(None)
    def iterate(n,q,L):
        if not q and not L: return 0
        d=1-c**(q+len(L))
        if not n: return d
        return d+theta/2*sum(iterate(n-1,q,tuple(j+i for j in L if j+i>=0))
                             for i in [-1,1])
    N=22
    dist={0:F(1)}
    truncated=0
    for step in range(N+1):
        new=defaultdict(F)
        for k,p in dist.items():
            truncated+=p*sum(x*iterate(N,q,L) for q,L,x in D(k))
            for u in [k-1,k+1]:
                if u>=0: new[u]+=p*theta/2
        dist=new
    # Quotient norm bound, ||d||<=2, ||D||<=1+theta.
    err=4*(1+theta)*theta**(N+1)/(1-theta)**2
    assert abs(iterate(N,0,(0,))-h1)<=2*theta**(N+1)/(1-theta)
    assert abs(h2-truncated)<=err
    print('w', w, 'h1',h1,'h2',h2)
    print('  h2 direct truncation difference %.4g < %.4g' % (abs(h2-truncated),err))
    return h1,h2

if __name__=='__main__':
    for w in [F(1),F(1,2),F(1,3),F(1,10)]:
        h1,h2=make(w)
        if w==1: assert h1==F(17,12)

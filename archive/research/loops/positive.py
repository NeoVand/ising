"""Rigorous critical point of the resummed alternating family by lower walks.
All operations use integers and fractions, including output enclosures.
"""
from itertools import combinations_with_replacement
from fractions import Fraction as Q
from math import factorial
from collections import Counter

def check(x, width=48, steps=530, continuation=False):
    pts=list(combinations_with_replacement(range(width+1),3))
    ind={v:i for i,v in enumerate(pts)}
    n=len(pts)
    def orbit(v):
        multiplicity=6
        for m in Counter(v).values():
            multiplicity//=factorial(m)
        return multiplicity*2**sum(a!=0 for a in v)
    size=[orbit(v) for v in pts]
    assert sum(size)==(2*width+1)**3
    def neighbors(v):
        for i in range(3):
            for s in (-1,1):
                a=list(v)
                a[i]=abs(a[i]+s)
                yield ind.get(tuple(sorted(a)),n)
    edges=[tuple(neighbors(v)) for v in pts]
    scale=1<<88
    p,q=x.numerator,x.denominator
    u=[0]*(n+1)
    for _ in range(steps):
        u=[(u[a]+u[b]+u[c]+u[d]+u[e]+u[f])*p//q for a,b,c,d,e,f in edges]+[0]
        u[0]+=scale
    # u/scale is a lower bound pointwise for R=(I-xA)^{-1} delta_0.
    mass=1/(1-6*x)
    delta=mass-Q(sum(i*w for i,w in zip(u,size)),scale)
    assert 0<=delta<Q(1,10**7)
    b=Q(u[0],scale)
    m=Q(max(u[1:]),scale)
    cube=Q(sum(w*i**3 for w,i in zip(size[1:],u[1:])),scale**3)
    lo=Q(2,3)*(mass-b-delta)*cube/(b+delta)**4
    hi=Q(2,3)*(mass-b)*(cube+3*(m+delta)**2*delta)/b**4
    def box(a,c):
        return (int(a*10**10),-((-c*10**10)//1))
    print('x',x,'times 10^10 intervals for K',box(x*b,x*(b+delta)),
          'Q(0)',box(lo,hi),'missing mass ceiling',box(0,delta)[1],flush=True)
    if continuation:
        assert b+delta<Q(4,3)
        if x==Q(159,1000):
            # Bounds for the whole interval by first-hit monotonicity.
            assert x*b>Q(20796,100000)
            assert mass/b-1 < Q(1564,100)
            assert Q(2,3)*(cube+3*(m+delta)**2*delta)/b**3 < Q(819,10000)
            square=Q(sum(w*i*i for w,i in zip(size,u)),scale**2)
            assert (square+2*(b+delta)*delta)/b**2-1 < Q(81,100)
        else:
            # The next lower iterate bounds R*R from below.
            assert x==Q(1578,10000)
            v=[0]*(n+1)
            for _ in range(160):
                v=[y+(v[a]+v[b]+v[c]+v[d]+v[e]+v[f])*p//q
                    for y,(a,b,c,d,e,f) in zip(u,edges)]+[0]
            # g*g at a nonzero site is (R*R)/b^2 - 2R/b.
            lower=Q(0)
            for i,t,w in zip(u[1:],v[1:],size[1:]):
                if i==0:continue
                lower+=w*(Q(i,scale)/(b+delta))**3*max(0,Q(t,scale)/(b+delta)**2-2*(Q(i,scale)+delta)/b)
            assert 2*lower/3 > Q(37,1000)
    return x*b,x*(b+delta),lo,hi
if __name__=='__main__':
    l=check(Q(15780054,10**8))
    h=check(Q(15780056,10**8))
    assert l[3]<1<h[2]
    assert Q(2043802,10**7)<l[0]<h[1]<Q(2043804,10**7)
    k=Q(2045,10000)
    assert 121*(k-k**3/3+2*k**5/15)**3<1
    print('PASS 0.2043802 < K0 < 0.2043804')


    check(Q(1578,10000),continuation=True)
    check(Q(159,1000),continuation=True)
    v=Q(18,1000)
    assert Q(1564,100)*(Q(819,10000)-v)<1
    assert Q(37,1000)-v*Q(81,100)-Q(5,8)**3*Q(1,10)**2/(1-Q(5,8)*Q(1,10))>v
    print('PASS uniform continuation through x=0.159, K>0.20796')

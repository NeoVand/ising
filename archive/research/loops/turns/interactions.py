"""All-order implementation of the return resummation, with exact tails.
Usage: python3 interactions.py 3 1/2
The time and memory costs increase rapidly with the interaction order.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import comb
import sys

theta, r, G = F(8,17), F(1,4), F(17,15)
zero = (0,0,0)
root = frozenset({zero})

def shift(C,u):
    return frozenset((x,y,z+u) for x,y,z in C if (x,y,z+u)>=zero)

def on_line(x):
    return x[:2]==(0,0)

def tail(j, f):
    # f(n) = a r^n + b(n) r^(2n), n>=0, deg b <= j-2.
    # Annihilator in the forward shift E is (E-r)(E-r^2)^(j-1).
    p=[-r,F(1)]
    for _ in range(j-1):
        p=[a-r*r*b for a,b in zip([0]+p,p+[0])]
    vals = [f(n) for n in range(j+2)]
    for i in range(2):
        assert sum(x*y for x,y in zip(p,vals[i:]))==0
    return sum(c*sum(vals[:k]) for k,c in enumerate(p))/sum(p)

def solve(order,w):
    t2,t4,t6=((1-w**j)/(1+w**j) for j in [1,2,3])
    c={1:(t6+4*t4+5*t2)/32,3:(t6-3*t2)/32,5:(t6-4*t4+5*t2)/32}
    @lru_cache(None)
    def local(x):
        near=[]
        for i in range(3):
            for step in (1,-1):
                y=list(x); y[i]+=step
                near.append(tuple(y))
        terms=defaultdict(F)
        for j,coef in c.items():
            if coef:
                for group in combinations(near,j):
                    terms[frozenset(y for y in group if y>=zero)]+=coef
        return [(A,v) for A,v in terms.items() if v]

    @lru_cache(None)
    def H(j,C):
        # dG(DG)^(j-2) D applied to sigma_C
        if not C: return F(0)
        layer={frozenset():F(1)}
        ordered=sorted(C)
        for idx,x in enumerate(ordered):
            nxt=defaultdict(F)
            # For the last interaction, sites off the line that cannot
            # appear again can already contribute their factor t6.
            pending = set().union(*(A for z in ordered[idx+1:] for A,w in local(z))) if j==2 else None
            for B,v in layer.items():
                if not v: continue
                for A,u in local(x):
                    E=A^B
                    if j==2:
                        keep=frozenset(z for z in E if on_line(z) or z in pending)
                        nxt[keep]+=v*u*t6**(len(E)-len(keep))
                    else:
                        nxt[E]+=v*u
            layer=nxt
        if j==2:
            # L(1,C) = (1-E[t6^survivors])/(1-theta).
            # The 1 uses the sum of original coefficients, before dropping.
            val=(t6**len(C)-sum(layer.values()))/(1-theta)
        else:
            val=F(0)
        val+=sum(wj*L(j-1,A) for A,wj in layer.items() if wj)
        return val-theta/2*(L(j-1,shift(C,-1))+L(j-1,shift(C,1)))

    @lru_cache(None)
    def L(j,C):
        # dG(DG)^(j-1) applied to sigma_C
        if not C: return F(0)
        B=frozenset(x for x in C if not on_line(x))
        heights=sorted(x[2] for x in C-B)
        if j==1:
            t=1-t6**len(B)
            t+=sum((1-t6)*t6**(len(C)-i-1)*(1-r**(1+a)) for i,a in enumerate(heights))
            return t/(1-theta)
        def at(k):
            M=B
            v=H(j,shift(M,k))
            total=G*r**abs(k)*v
            for a in reversed(heights):
                if k < -a: break
                M=M|{(0,0,a)}
                new=H(j,shift(M,k))
                total+=G*(r**abs(k)-r**abs(k+2*a+2))*(new-v)
                v=new
            return total
        edge=j+1+max(abs(x[2]) for x in C)
        return sum(at(k) for k in range(1-edge,edge))+tail(j,lambda n:at(edge+n)+at(-edge-n))

    h=[F(0)]
    for j in range(1,order+1):
        h.append(L(j,root))
        print('h',j,h[-1],flush=True)
    # Compose with L(u)=1-(1-u)^(1/8).
    for n in range(1,order+1):
        b=F(0)
        for j in range(1,n+1):
            for k in range(1,j+1):
                value=h[j]*(-1)**k*comb(j,k)
                for l in range(n):
                    value*=F(8*l-k,8*l+8)
                b+=value
        print('b',n,b,flush=True)
    return h

if __name__=='__main__':
    order=int(sys.argv[1]) if len(sys.argv)>1 else 3
    w=F(sys.argv[2]) if len(sys.argv)>2 else F(1,2)
    h=solve(order,w)
    if w==F(1,2) and order>=2:
        assert h[1:3]==[F(17,54),F(10040761,637729200)]

    # At K=0, T kills every nonempty spin monomial. Reflection gives
    # H(lambda)=lambda*(1-rho)/(1-x), x=theta*(1-lambda),
    # rho=(1-sqrt(1-x*x))/x. Check the equivalent quadratic identity.
    if w==1:
        Y=h[1:]
        Z=[Y[j]*(1-theta)+(theta*Y[j-1] if j else 0) for j in range(order)]
        rho=[int(j==0)-Z[j] for j in range(order)]
        Q=[int(j==0)+sum(rho[i]*rho[j-i] for i in range(j+1)) for j in range(order)]
        assert rho[0]==r
        for j in range(order):
            assert 2*rho[j]==theta*(Q[j]-(Q[j-1] if j else 0))

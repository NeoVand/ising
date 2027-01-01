"""Finite checks of (1)–(4), (9) using integers and rational numbers only.

Two-site transverse layers, periodic in the long direction. exp(K)=A on
axial edges, exp(K)=B on rungs and exp(h)=H on sites.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import prod
from collections import Counter


def test(n, A, B, H):
    V = frozenset(range(2*n))
    E = [(2*t+i, 2*((t+1) % n)+i,A,t==n-1) for t in range(n) for i in (0,1)]
    E += [(2*t,2*t+1,B,False) for t in range(n)]
    v0,v1=0,2
    @lru_cache(None)
    def Z(S,src=()):
        edges=[e for e in E if e[0] in S and e[1] in S]
        s=0
        for row in product((-1,1),repeat=len(S)):
            a=dict(zip(sorted(S),row))
            s+=prod(a[i] for i in src)*prod(k*k if a[i]==a[j] else 1 for i,j,k,_ in edges)*H**(2*row.count(1))
        return F(s,(2*H)**len(S)*prod(k for _,_,k,_ in edges))

    def cover(m):
        rows=list(product((-1,1),repeat=2))
        T=[[prod(A*A if u[i]==v[i] else 1 for i in (0,1))*(B*B if u[0]==u[1] else 1)*
            H**(2*u.count(1)) for v in rows] for u in rows]
        M=T
        for _ in range(m-1):
            M=[[sum(a*b for a,b in zip(row,col)) for col in zip(*T)] for row in M]
        return F(sum(M[i][i] for i in range(4)),((2*H)**2*A**2*B)**m)
    assert cover(n)==Z(V)

    @lru_cache(None)
    def internal(sites,S,odd):
        """Single total current by three states. Return mass by support vertex set."""
        edges=[e for e in E if e[0] in sites and e[1] in sites]
        src=sum(1<<i for i in S)
        denom=prod(2*k*k for _,_,k,_ in edges)
        contrib=Counter()
        for mask in range(1<<len(edges)):
            d=0
            parity=False
            w=1
            active=[]
            rest=[]
            for u,(i,j,k,seam) in enumerate(edges):
                if mask>>u&1:
                    d^=(1<<i)|(1<<j)
                    parity^=seam
                    w*=k**4-1
                    active.append((i,j))
                else:
                    rest.append((i,j,k))
            if d!=src or (odd and not parity): continue
            for mask2 in range(1<<len(rest)):
                wt=w
                bonds=active.copy()
                for u,(i,j,k) in enumerate(rest):
                    if mask2>>u&1:
                        bonds.append((i,j))
                        wt*=(k*k-1)**2
                    else: wt*=2*k*k
                D=frozenset(i for e in bonds for i in e)
                parent=list(range(2*n))
                for i,j in bonds:
                    a,b=parent[i],parent[j]
                    if a!=b: parent=[b if p==a else p for p in parent]
                if len({parent[i] for i in D})==1: contrib[D]+=wt
        return {d:F(w,denom*2**(len(d)-1)) for d,w in contrib.items()}

    pair=internal(V,(v0,v1),False)
    cov=Z(V,(v0,v1))/Z(V)-Z(V,(v0,))*Z(V,(v1,))/Z(V)**2
    assert sum(w*(Z(V-d)/Z(V))**2 for d,w in pair.items())==cov

    marked=internal(V,(),True)
    first=sum(w*(Z(V-d)/Z(V))**2 for d,w in marked.items())
    second=sum(w*t*(Z(V-d-e)/Z(V))**2 for d,w in marked.items()
               for e,t in marked.items() if e.isdisjoint(d))
    # There are at most two distinct vertically odd clusters in width two.
    q=first-second/2
    assert q==1-cover(2*n)/Z(V)**2
    assert 0<q<first and second<=len(V)*F(2*H,H**2+1)**(2*n)*first

    checks=curved=0
    for d,w in marked.items():
        levels=[d&{2*i,2*i+1} for i in range(n)]
        cuts=[i for i,row in enumerate(levels) if len(row)==1]
        # With >=3 singleton cuts, no piece acquires an extra seam edge.
        if len(cuts)<3: continue
        expected=F(2)
        for s,t in zip(cuts,cuts[1:]+[cuts[0]+n]):
            piece=frozenset(x for x in d if (x//2-s)%n<=t-s)
            ends=tuple(sorted(levels[s]|levels[t%n]))
            expected*=internal(piece,ends,False)[piece]
        assert expected==w
        checks+=1
        curved+=len(d)>n
    assert checks>=2
    print(n,A,B,H,'pair OK, cover OK, rings',checks,'nonstraight',curved,
          'Pr(N>=1)',str(q),'Pr(N=2)',str(second/2))

if __name__=='__main__':
    for n in (3,4,5):
        for a,b,h in ((2,2,2),(2,3,4)):
            test(n,a,b,h)

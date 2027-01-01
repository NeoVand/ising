"""Exact finite-torus test of the all-chain partial fractions, no truncation."""
from fractions import Fraction as F
from itertools import combinations,product
from collections import Counter
for N,levels in [(4,[2,0,-2,0]),(6,[2,1,-1,-2,-1,1])]:
    X=list(product(range(N),repeat=2))
    O=X[0]
    R=X[1:]
    def diff(r,s):return tuple((x-y)%N for x,y in zip(r,s))
    dirs=[(0,1),(1,0),(N-1,0),(0,N-1)]
    edges=[frozenset((r,diff(r,d))) for r in X for d in dirs[:2]]
    T=Counter(a^b for a,b in combinations(edges,2))
    def orb(r):return tuple(sorted(min(x,N-x) for x in r))
    reps=sorted(set(map(orb,R)))
    for t,z in [(F(1,4),F(8)),(F(1,5),F(9)),(F(1,3),F(6))]:
        x=(1-t*t-2*t**3*z)/(t**4*(3*z*z-8))
        w=-z-2/(3*t*x)
        def H(v):
            g=sum(1/(v-a-b) for a,b in product(levels,repeat=2))/N**2
            return v-1/g
        def u(v):return t+x*t*t*v
        def Lp(v):return -2*t**3-6*x*t**4*v
        def bracket(j):
            c=-4*x/3 if j==2 else F(0)
            return c-sum(u(v)**j*H(v)/Lp(v) for v in [z,w])
        h=x*t**4/2
        expected=bracket(2)-h*bracket(1)**2/(1+h*bracket(0))
        # Independent row by row from the elementary edge products.
        M=[]; E={}
        for r in reps:
            a=frozenset((O,r))
            E[r]=t*(a in edges)+x*t*t*T[a]
            row=Counter()
            for b in map(frozenset,combinations(X,2)):
                s=orb(diff(*b))
                row[s]+=(a==b)+t*((a^b) in edges)+x*t*t*(T[a^b]-(a in edges)*(b in edges))
            M.append([(r==s)-t*t*row[s] for s in reps]+[E[r]])
        for j in range(len(reps)):
            d=M[j][j]
            M[j]=[F(v)/d for v in M[j]]
            for i in range(len(reps)):
                if i==j:continue
                M[i]=[a-M[i][j]*b for a,b in zip(M[i],M[j])]
        got=sum(E[orb(r)]*M[reps.index(orb(r))][-1] for r in R)
        assert got==expected
        print(N,t,x,z,w,'difference',got-expected)

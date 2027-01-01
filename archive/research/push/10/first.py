"""Integer checks for the contact reduction and all thin first-order chains."""
from itertools import combinations
from collections import defaultdict, Counter
from fractions import Fraction as F
from math import comb
def check(n):
    dirs=((1,0),(0,1),(-1,0),(0,-1))
    sites=[(i,j) for i in range(n) for j in range(n)]
    def add(x,y):return ((x[0]+y[0])%n,(x[1]+y[1])%n)
    def neg(x):return (-x[0]%n,-x[1]%n)
    o=(0,0)
    edges=[frozenset([r,add(r,d)]) for r in sites for d in dirs[:2]]
    T=Counter(a^b for a,b in combinations(edges,2))
    A=Counter(add(u,v) for u in dirs for v in dirs)
    e=Counter(add(o,v) for v in dirs)
    def orbit(x): return tuple(sorted(min(u,n-u) for u in x))
    orbs=set(map(orbit,sites))-{(0,0)}
    verified=0
    for r in sites[1:]:
        a=frozenset([o,r])
        direct=Counter()
        formula=Counter()
        for b in map(frozenset,combinations(sites,2)):
            u,v=b
            s=add(u,neg(v))
            direct[orbit(s)]+=2*(T[a^b]-e[r]*e[s])
        for s in sites[1:]:
            formula[orbit(s)]+=6*(A[add(s,neg(r))]-e[r]*e[s])-16*(s==r)-e[r]*e[s]
        for h in orbs:
            assert direct[h]==formula[h],(n,r,h,direct[h],formula[h])
            verified+=1
        assert T[a]==sum(e[add(r,neg(x))] for x in sites[1:] if e[x])
    print('torus',n,'D1 contact matrix entries',verified,'passed')
for n in [4,5,6,7,8]:check(n)
N=48
# Compute e^T B^k e on the punctured plane directly.
dirs=[(1,0),(0,1),(-1,0),(0,-1)]
v=Counter(dirs); M=[]
for k in range(N):
    M.append(sum(v[d] for d in dirs))
    w=Counter()
    for (i,j),m in v.items():
        for x,y in dirs:
            if (i+x,j+y)!=(0,0):w[i+x,j+y]+=m
    v=w
# Evaluate corrected chains directly as series using R=(1-t²-2t³ B)^(-1).
def mul(a,b):
    z=[0]*N
    for i,x in enumerate(a):
        for j,y in enumerate(b[:N-i]):z[i+j]+=x*y
    return z
def moment(i,p):
    z=[0]*N
    for k in range(N):
        for h in range(N):
            if 3*k+2*h>=N:break
            z[3*k+2*h]+=M[i+k]*2**k*comb(k+h,k)*comb(k+h+p-1,p-1)
    return z
def shift(z,k):return ([0]*k+z)[:N]
def minus(a,b):return [x-y for x,y in zip(a,b)]
def inv(a):
    b=[1]
    for k in range(1,N):b.append(-sum(b[i]*a[k-i] for i in range(k)))
    return b
S=moment(0,1)
T=moment(0,2)
P=shift(moment(1,1),5)
for i,(u,v,w) in enumerate(zip(shift(moment(2,2),8),shift(T,8),shift(mul(S,S),8))):
    P[i]+=F(6*u-16*v-w,4)
# Independent planar evaluation with unpunctured moments, differentiate in a.
G=[0]*N; J=[0]*N
for k in range(N):
    for h in range(N):
        n=6*k+2*h
        if n>=N:break
        c=comb(2*k,k)**2*4**k*comb(2*k+h,h)
        G[n]+=c
        J[n]+=(2*k+h+1)*c
a=[1,0,-1]+[0]*(N-3)
Sinv=inv(G)
S2=minus(a,Sinv)
T2=minus(mul(J,mul(Sinv,Sinv)),[1]+[0]*(N-1))
assert S2[6:]==[4*v for v in S[:-6]]
assert T2[6:]==[4*v for v in T[:-6]]
U=minus(mul(a,S),[4]+[0]*(N-1))
V=minus(minus(mul(a,mul(a,T)),mul(a,S)),U)
P2=[F(4*x+3*y-32*z-2*w,8) for x,y,z,w in zip(shift(U,2),shift(V,2),shift(T,8),shift(mul(S,S),8))]
assert P==P2
print('two chain formulas agree through t^47')
print('P1',[(k,str(v)) for k,v in enumerate(P[:31]) if v])

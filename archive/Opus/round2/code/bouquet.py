"""Exact polynomial check of Eq. (31) at n=3: [q^5](Phat-P) = -3 a0^5 u^6 = -3 y^9 (1-y)^6, y=e^{-4K}."""
import subprocess,sys,csv
from fractions import Fraction as F
from math import comb
from collections import defaultdict
def mul(a,b):
    c=defaultdict(F)
    for i,x in a.items():
        for j,y in b.items(): c[i+j]+=x*y
    return c
def logc(box):
    Z=defaultdict(lambda:defaultdict(F)); V=box[0]*box[1]*box[2]
    for l in subprocess.check_output([sys.argv[1],*map(str,box)],text=True).splitlines():
        j,b,n=map(int,l.split()); Z[j][b//2]+=n
    L={}
    for j in range(1,6):   # j z_j = sum k l_k z_{j-k}
        t=defaultdict(F,{e:c for e,c in Z[j].items()})
        for k in range(1,j):
            for e,c in mul(L[k],Z[j-k]).items(): t[e]-=F(k,j)*c
        L[j]=t
    return {j:{e:c/V for e,c in t.items() if c} for j,t in L.items()}
b=defaultdict(dict)
for r in csv.DictReader(open(sys.argv[2])): b[int(r['n'])][int(r['k'])]=F(r['b_nk'])
G={}
for j in range(1,6):
    p={0:F(1)}
    for _ in range(j): p=mul(p,{0:F(1),1:F(-1)})
    t=mul(p,b[j]); t[0]-=F(comb(2*j,j),2)
    for i in range(1,j):
        for e,c in G[i].items(): t[e]-=comb(2*j,j+i)*c
    G[j]=t
S,R=logc((3,3,3)),logc((3,3,6))
for j in range(1,6):
    d=defaultdict(F)
    for e,c in R[j].items(): d[e]+=3*c
    for e,c in S[j].items(): d[e]-=2*c
    for e,c in G[j].items(): d[e]+=c/j
    d={e:str(c) for e,c in sorted(d.items()) if c}; print('q^%d of Phat-P:'%j,d or 0)
print('claimed q^5:',{9+k:-3*comb(6,k)*(-1)**k for k in range(7)})

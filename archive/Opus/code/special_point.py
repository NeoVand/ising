"""Exact evaluation at y=e^{-4K}=-1 (K=i pi/4), where every Boltzmann weight is a fourth root of unity.
Sum over S of (-1)^{|S|+e(S)} is a quadratic Gauss sum over F_2: zero or 2^{(N+k)/2}, k = dim ker adjacency mod 2."""
import csv, itertools, sys
from fractions import Fraction
from math import log, comb
sys.path.insert(0,'.')
import os
ROOT=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..')
def kernel(L):
    N=L**3; idx=lambda x,y,z:((z%L)*L+y%L)*L+x%L
    rows=[]
    for z in range(L):
        for y in range(L):
            for x in range(L):
                r=0
                for d in ((1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)): r^=1<<idx(x+d[0],y+d[1],z+d[2])
                rows.append((r,1<<idx(x,y,z)))
    piv={}; ker=[]
    for r,t in rows:
        while r:
            b=r.bit_length()-1
            if b in piv: r^=piv[b][0]; t^=piv[b][1]
            else: piv[b]=(r,t); break
        if not r: ker.append(t)
    def q(t):   # |S|+e(S) mod 2
        S=[i for i in range(N) if t>>i&1]; s=set(S); e=0
        for i in S:
            x,y,z=i%L,i//L%L,i//L//L
            for d in ((1,0,0),(0,1,0),(0,0,1)):
                e+= idx(x+d[0],y+d[1],z+d[2]) in s
        return (len(S)+e)%2
    return N,ker,all(q(t)==0 for t in ker)
for L in range(3,13):
    N,ker,ok=kernel(L); k=len(ker)
    print(L,'dim ker',k,'Z nonzero' if ok else 'Z = 0','log2|Z|/N =',(N+k)/2/N if ok else None)
b={}
for r in csv.DictReader(open(ROOT+'/references/ising-lean/data/b_nk_n1_to_34.csv')): b.setdefault(int(r['n']),{})[int(r['k'])]=int(r['b_nk'])
pal={n:sum(c*(-1)**k for k,c in v.items()) for n,v in b.items()}
print('b_n(-1):',[pal[n] for n in range(1,35)])
s=Fraction(0)
for n in range(1,35):
    s+=Fraction(pal[n],n*2**n)
    if n%3==1: print(n,'partial sum at xi=1/2',float(s),' growth |b|^(1/n)',abs(pal[n])**(1/n) if pal[n] else 0)
print('target (1/2)log 2 =',log(2)/2)

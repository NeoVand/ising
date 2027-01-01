"""Independent exact test of the gluing factor and nonnegative memories.

The transverse section consists of two sites with one rung. The long
direction is periodic for the ring and free for the test of deletion ratios.
All FK bond weights are integers. No fit or asymptotic input.
"""
from collections import Counter
from functools import lru_cache
from fractions import Fraction as F
from itertools import product

def bonds(n,periodic,a,b):
    return ([(2*h+s,2*((h+1)%n)+s,a,int(h==n-1)) for h in range(n-1+periodic)
             for s in (0,1)] + [(2*h,2*h+1,b,0) for h in range(n)])

def enumerate_fk(vertices,edges):
    edges=[e for e in edges if e[0] in vertices and e[1] in vertices]
    Z=C=0
    odd=Counter()
    for mask in range(1<<len(edges)):
        g={i:[] for i in vertices}
        w=1
        for k,(i,j,v,f) in enumerate(edges):
            if mask>>k&1:
                g[i].append((j,f))
                g[j].append((i,f))
                w*=v
        left=set(vertices)
        clusters=[]
        while left:
            v=left.pop()
            stack=[v]
            parity={v:0}
            bad=False
            while stack:
                i=stack.pop()
                for j,f in g[i]:
                    if j in left:
                        left.remove(j)
                        stack.append(j)
                        parity[j]=parity[i]^f
                    elif parity[j]!=(parity[i]^f):
                        bad=True
            clusters.append((frozenset(parity),bad))
        Z+=w*2**len(clusters)
        C+=w*(len(clusters)==1)
        for D,bad in clusters:
            if bad: odd[D]+=w*2**len(clusters)
    return Z,C,odd

def test(n,a,b):
    V=frozenset(range(2*n))
    E=bonds(n,True,a,b)
    Z,_,odd=enumerate_fk(V,E)
    @lru_cache(None)
    def comp(D):
        return enumerate_fk(V-D,E)[0]
    @lru_cache(None)
    def letter(D):
        return F(enumerate_fk(D,E)[1],2**(len(D)-1))
    tested=zero=multi=0
    for rows in product((1,2,3),repeat=n):
        marks=[i for i,r in enumerate(rows) if r!=3]
        # On a width-one ladder every singleton level is a cone point.
        # Three cuts ensure a letter cannot acquire an extra closing edge.
        if len(marks)<3: continue
        D=frozenset(2*i+j for i,r in enumerate(rows) for j in (0,1) if r>>j&1)
        pieces=[]
        for s,t in zip(marks,marks[1:]+[marks[0]+n]):
            pieces.append(frozenset(i for i in D if (i//2-s)%n<=t-s))
        tau=F(comp(D)*2**len(D),Z)
        pred=2*tau
        for A in pieces: pred*=letter(A)
        assert F(odd[D],Z)==pred
        tested+=1
        zero+=not pred
        multi+=bool(pred and 3 in rows)
    print('ring',n,a,b,'tested, zero, nonstraight positive:',tested,zero,multi)

def memories():
    n=7
    V=frozenset(range(2*n))
    E=bonds(n,False,2,3)
    # Compute normalized partition sums by spin enumeration, independently.
    @lru_cache(None)
    def Z(A):
        pairs=[(i,j,v) for i,j,v,f in E if i in A and j in A]
        total=0
        for spins in product((0,1),repeat=len(A)):
            s=dict(zip(A,spins))
            w=1
            for i,j,v in pairs:
                if s[i]==s[j]: w*=1+v
            total+=w
        return F(total,2**len(A))
    z=6
    count=strict=0
    for l,r in product((0,1),repeat=2):
        # Each nontrivial piece is a consecutive chain with an optional rung.
        new=frozenset([8,10,12]+[9]*r)
        prev=frozenset()
        ratio=Z(V-(new|{z}))/Z(V)
        for A in ({z,4},{z,4,2,0}|({3} if l else set())):
            A=frozenset(A)
            next_ratio=Z(V-A-new)/Z(V-A)
            assert next_ratio>=ratio
            strict+=int(next_ratio>ratio)
            count+=1
            ratio=next_ratio
    print('deletion ratio comparisons, strict:',count,strict)
if __name__=='__main__':
    for n in (3,4,5):
        for a,b in ((1,2),(3,1)): test(n,a,b)
    memories()

"""Independent exact log/Hermite and labelled cumulant expansions on four sites.
Checks arbitrary repeated site assignments and both trace formulas through
degree 10 in the six off-diagonal covariances. Standard library only.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial as fac, prod

n,limit=4,10
pairs=list(combinations(range(n),2))
index={e:i for i,e in enumerate(pairs)}
hermite=[1,0,0,0,-2,0,16,0,-132,0,1216]
cumul=[1,0,0,0,-2,0,16,0,-272,0,7936]
def weak(m,k):
    if k==1:
        yield (m,)
    else:
        for r in range(m+1):
            for rest in weak(m-r,k-1):
                yield (r,)+rest

def arrays(q,table):
    edges=list(combinations(range(q),2))
    for m in range(4,limit+1):
        for occ in weak(m,len(edges)):
            deg=[0]*q
            for (i,j),r in zip(edges,occ):
                deg[i]+=r
                deg[j]+=r
            if any(k%2 or k==2 for k in deg):
                continue
            weight=F(prod(table[t] for t in deg),prod(fac(k) for k in occ))
            yield occ,deg,weight,edges

def direct():
    first={m:a for m,d,a,e in arrays(n,hermite)}
    result=defaultdict(F,first)
    # The first nonconstant term has total degree four.
    for m,a in first.items():
        for p,b in first.items():
            if sum(m)+sum(p)<=limit:
                result[tuple(i+j for i,j in zip(m,p))]-=a*b/2
    return result

def concrete(edges,labels):
    power=[0]*len(pairs)
    for i,j,r in edges:
        a,b=labels[i],labels[j]
        if a==b: return
        power[index[min(a,b),max(a,b)]]+=r
    return tuple(power)

def linked():
    total=defaultdict(F)
    narrow=defaultdict(F)
    bouquet=defaultdict(F)
    for q in range(2,limit//2+1):
        for m,d,w,e in arrays(q,cumul):
            if 0 in d: continue
            active=[(i,j,r) for (i,j),r in zip(e,m) if r]
            connected={0}
            for _ in range(q):
                for i,j,r in active:
                    if i in connected or j in connected:
                        connected.update((i,j))
            if len(connected)<q: continue
            nbr=[sum(i in (a,b) for a,b,r in active) for i in range(q)]
            is_ring=max(d)==4 and max(nbr)<=2
            is_odd=q==5 and max(d)==4 and sorted(nbr)==[2,2,2,2,4] and m.count(3)==2
            weight=w/fac(q)
            for labels in product(range(n),repeat=q):
                key=concrete(active,labels)
                if key:
                    total[key]+=weight
                    if is_ring: narrow[key]+=weight
                    if is_odd: bouquet[key]+=weight
    return total,narrow,bouquet

def formula():
    target=defaultdict(F)
    for q in range(2,limit//2+1):
        cases=[([2]*q, F(1,12) if q==2 else F((-1)**q,2*q))]
        if q>=4 and q%2==0:
            cases.append(([3,1]*(q//2), F(2,3)**(q//2)/q))
        for pattern,weight in cases:
            edges=[(i,(i+1)%q,p) for i,p in enumerate(pattern)]
            for labels in product(range(n),repeat=q):
                key=concrete(edges,labels)
                if key: target[key]+=weight
    odd=defaultdict(F)
    for labels in product(range(n),repeat=5):
        key=concrete([(0,1,1),(1,2,3),(2,0,1),(0,3,1),(3,4,3),(4,0,1)],labels)
        if key: odd[key]-=F(1,9)
    return target,odd

if __name__=='__main__':
    ref=direct()
    total,narrow,bouquet=linked()
    rings,odd=formula()
    for title,p,q in [('log R',ref,total),('two ring families',narrow,rings),('odd bouquets',bouquet,odd)]:
        assert all(p[k]==q[k] for k in p.keys()|q.keys())
        print(title, 'through degree',limit,':',sum(bool(v) for v in p.values()),'nonzero coefficients agree')

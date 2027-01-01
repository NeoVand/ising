"""Direct exact checks of all thin/thick patterns. Run python3 cuts.py."""
from fractions import Fraction as Q
from itertools import product
from functools import lru_cache

# Square layer, with four distinct signed horizontal high-temperature weights.
# This test does not rely on any horizontal symmetry.
edges = [(0,1),(1,2),(2,3),(3,0)]
p=[0]*16
for subset in range(16):
    mask=0
    weight=1
    for k,(i,j) in enumerate(edges):
        if subset>>k&1:
            mask^=2**i+2**j
            weight*=[1,2,-1,3][k]
        else: weight*=7
    p[mask]+=weight
masks=[tuple(m for m in range(16) if m.bit_count()==2*n) for n in range(3)]
pairs=masks[1]
@lru_cache(None)
def poly(a,b,k):
    # [prod_i y_i^(2*k_i)] of joint numerator with two interval sources
    if any(d>2 for d in k): return 0
    if not k: return p[a^b]
    return sum(p[a^x]*poly(x,b,k[1:]) for x in masks[k[0]])
@lru_cache(None)
def splits(k):
    return [(i,tuple(a-b for a,b in zip(k,i)))
            for i in product(*(range(a+1) for a in k))]
@lru_cache(None)
def mom(a,b,k):
    z=poly(a,b,k)
    for i,j in splits(k):
        if any(i):
            c=poly(0,0,i)
            if c:z-=c*mom(a,b,j)
    return Q(z,p[0]**(len(k)+1))
@lru_cache(None)
def covariance(a,b,k):
    return mom(a,b,k)-sum(mom(a,0,i)*mom(0,b,j) for i,j in splits(k))
@lru_cache(None)
def logZ(k):
    if not any(k): return Q(0)
    z=sum(k)*poly(0,0,k)
    for i,j in splits(k):
        if any(i):
            c=poly(0,0,i)
            if c:z-=c*sum(j)*logZ(j)
    return Q(z,sum(k)*p[0]**(len(k)+1))
def factor(k):
    loc=[i for i,v in enumerate(k) if v==1]
    j=loc[0]
    u={a:mom(0,a,k[:j]) for a in pairs}
    for i in loc[1:]:
        u={b:sum(u[a]*covariance(a,b,k[j+1:i]) for a in pairs)
           for b in pairs}
        j=i
    return sum(u[a]*mom(a,0,k[j+1:]) for a in pairs)
if __name__=='__main__':
    for n in range(2,6):
        count=0
        for k in product((1,2,3),repeat=n-1):
            if 1 not in k: continue
            assert factor(k)==logZ(k),k
            count+=1
        print(n,'layers,',count,'patterns passed by rational equality')
    print('Thin-thick-thin, crossing degrees (2,4,2):',factor((1,2,1)))
    print('Thin-thick-thin, crossing degrees (2,6,2):',factor((1,3,1)))


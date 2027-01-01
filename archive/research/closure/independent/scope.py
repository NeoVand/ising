"""Exact integer tests of confined walk counts and span weights."""
from itertools import permutations, product
from collections import deque
from functools import lru_cache

@lru_cache(None)
def canonical(dirs):
    # Renumber horizontal axes by first occurrence and orient first move positively.
    M={3:3,-3:-3}
    out=[]
    for x in dirs:
        if x not in M:
            M[x]=len(M)//2
            M[-x]=-M[x]
        out.append(M[x])
    return tuple(out)

def states(width,h):
    # (height, last h directed steps) from an empty path at any height
    seeds=[(z,()) for z in range(width)]
    idx={s:i for i,s in enumerate(seeds)}
    D=[]
    for z,steps in seeds:
        links=[]
        for x in (1,-1,2,-2,3,-3):
            zz=z+((x==3)-(x==-3))
            if not 0<=zz<width:continue
            ds=steps+(x,)
            a=[0,0,0,0]
            for b in reversed(ds):
                a[abs(b)]+=1 if b>0 else -1
                if a==[0,0,0,0]:break
            else:
                s=(zz,canonical(ds[-h:]))
                if s not in idx:
                    idx[s]=len(seeds)
                    seeds.append(s)
                links.append(idx[s])
        D.append(links)
    return D

def check(w,h,steps=80):
    D=states(w,h)
    v=[1]*len(D)
    for _ in range(steps):
        v=[sum(v[j] for j in R) for R in D]
    u=[sum(v[j] for j in R) for R in D]
    lo=min(10**7*b//a for a,b in zip(v,u))
    hi=max((10**7*b+a-1)//a for a,b in zip(v,u))
    print(w,h,len(D),lo,hi,'passes t=.2182',hi*2182<10**11,flush=True)
    return hi
if __name__=='__main__':
    for h in (1,3,5):
        for w in range(3,9):check(w,h)
    bound=check(7,7,40)
    assert bound==45818416 and bound*2182<10**11
    from math import log
    # Integer spin transfer for a free 2 x 2 cross-section. t=2/9
    from math import prod
    spins=list(product((-1,1),repeat=4))
    layer=[prod(9+2*s[i]*s[(i+1)%4] for i in range(4)) for s in spins]
    T=[[prod(9+2*x*y for x,y in zip(s,t)) for t in spins] for s in spins]
    v=layer
    totals=[1,sum(v)]
    moment=0
    for n in range(2,14):
        v=[x*sum(y*z for y,z in zip(row,v)) for row,x in zip(T,layer)]
        totals.append(sum(v))
        a,b,c=totals[-3:]
        num,den=c*a,b*b
        if n==2: den*=9**4
        assert num>=den
        from decimal import Decimal,localcontext
        with localcontext() as ctx:
            ctx.prec=70
            w=float((Decimal(num)/Decimal(den)).ln()/4)
        moment+=(n-1)*w
        print("free 2x2 cross-section; height",n,"weight %.12g"%w,"moment %.12g"%moment)
    assert moment<log(1+2/9)

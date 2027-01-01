# /// script
# dependencies = ["sympy>=1.13,<1.16"]
# ///
"""Mixed multivariate defect coefficients for connected supports.
Run with uv run branches.py. Requires cycle.py in the same folder.
"""
from collections import Counter
from functools import cache
from itertools import product
from sympy import Rational, factor
from cycle import residue_term, r

@cache
def blocks(powers, length):
    if length==0:
        return ((),) if not any(powers) else ()
    ans=[]
    for bit in product(*(range(min(x,1)+1) for x in powers)):
        if not any(bit):
            continue
        rem=tuple(x-y for x,y in zip(powers,bit))
        if max(rem)>=length or sum(rem)<length-1:
            continue
        for b in blocks(rem,length-1):
            ans.append((bit,)+b)
    return tuple(ans)

res=cache(residue_term)
def defect(edges,powers):
    n=1+max(max(e) for e in edges)
    assert set(sum(edges,()))==set(range(n))
    ranks_total=Counter()
    for length in range(max(powers),1+sum(powers)):
        local=Counter()
        for word in blocks(tuple(powers),length):
            state=0
            path=[]
            for step in word:
                path.append(state)
                for include,(a,b) in zip(step,edges):
                    if include:
                        state ^= (1<<a) | (1<<b)
            assert state==0
            for initial in range(1<<n):
                ranks=tuple(sorted((initial^x).bit_count() for x in path))
                if ranks[0]<=1:
                    local[ranks]+=1
        for ranks,count in local.items():
            ranks_total[ranks]+=Rational(count,length)
    s=[factor(sum(v*res(t,k) for t,v in ranks_total.items())) for k in (0,1)]
    return factor((1-Rational(n,2))*s[0]+s[1]/2)

if __name__=='__main__':
    square=((0,1),(1,2),(2,3),(3,0))
    for label,edges,powers in [
        ("path",((0,1),(1,2),(2,3)),[2,2,2]),
        ("star",((0,1),(0,2),(0,3)),[2,2,2]),
        ("square with a repeated edge",square,[3,1,1,1]),
        ("square with a leaf",square+((0,4),),[1,1,1,1,2]),
    ]:
        print(label,defect(edges,powers),flush=True)


    q=r**2
    den=(1-q)**5
    S=2*q*(1+10*q+20*q**2+10*q**3+q**4)/(den*(1+q))
    U=4*q*(1+q)*(1+5*q+q**2)/den
    L=-12*q*(1+q)*(1+4*q+q**2)/den
    from sympy import cancel, binomial
    for edges,powers,expect in [
        (((0,1),(1,2),(2,3)),[2,2,2],0),
        (((0,1),(0,2),(0,3)),[2,2,2],S),
        (square,[3,1,1,1],U),
        (square+((0,4),),[1,1,1,1,2],L)]:
        assert cancel(defect(edges,powers)-expect)==0
    assert (4*S+4*U+8*L).series(r,0,4).removeO()==-72*q
    h=lambda n:sum(binomial(n-1,j)**2*q**j for j in range(n))/(1-q)**(n-1)
    simple=-2*h(4)*r**4-8*h(6)*r**6-42*h(8)*r**8
    full=simple+(4*S+4*U+8*L)*r**6+8*r**8
    print("simple polygons:",simple.series(r,0,10))
    print("full isotropic:",full.series(r,0,10))
    assert full.series(r,0,10).removeO()==-2*r**4-32*r**6-430*r**8


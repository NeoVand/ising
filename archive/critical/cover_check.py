"""Exact cross-checks of the Ising 2-cover formula. Standard library only."""
from fractions import Fraction as Q
from itertools import product
from math import log, prod

# Each edge is (u,v,n,d) with x_e = tanh(K_e) = n/d.
def spin(V,E):
    """Spin sum divided by 2**V times the product of cosh(K_e)."""
    result = sum(prod(d+n*(-1 if ((s>>u)^(s>>v))&1 else 1)
                      for u,v,n,d in E) for s in range(1<<V))
    return Q(result, (1<<V)*prod(d for _,_,_,d in E))

def lift(V,E,F):
    return [(u+b*V,v+(b^((F>>i)&1))*V,n,d)
            for i,(u,v,n,d) in enumerate(E) for b in (0,1)]

def components(V,E,support,odd):
    labels = list(range(V))
    for i,(u,v,_,_) in enumerate(E):
        if support>>i&1 and labels[u]!=labels[v]:
            labels = [labels[u] if x==labels[v] else x for x in labels]
    masks = {j:0 for j in labels}
    for i,(u,_,_,_) in enumerate(E):
        if odd>>i&1:
            masks[labels[u]] |= 1<<i
    return tuple(masks.values())

def even_masks(V,E):
    for m in range(1<<len(E)):
        boundary = 0
        for i,(u,v,_,_) in enumerate(E):
            if m>>i&1:
                boundary ^= (1<<u)^(1<<v)
        if not boundary:
            yield m

def submasks(m):
    s=m
    while True:
        yield s
        if not s: return
        s=(s-1)&m

def merged(V,E):
    """Enumerate odd, positive-even, absent using 2^(components) weights."""
    all_edges = (1<<len(E))-1
    for odd in even_masks(V,E):
        for extra in submasks(all_edges^odd):
            masks=components(V,E,odd|extra,odd)
            weight=(1<<len(masks))*prod(2*n*d if odd>>i&1 else
                        2*n*n if extra>>i&1 else d*d-n*n
                        for i,(_,_,n,d) in enumerate(E))
            yield masks,weight

def binary(V,E):
    """Independent even subgraphs plus independent x_e^2 support."""
    all_edges = (1<<len(E))-1
    even=list(even_masks(V,E))
    for a,b in product(even,repeat=2):
        for extra in submasks(all_edges^(a|b)):
            masks=components(V,E,a|b|extra,a^b)
            weight=prod(n*n if ((a&b)|extra)>>i&1 else n*d if (a^b)>>i&1
                        else d*d-n*n for i,(_,_,n,d) in enumerate(E))
            yield masks,weight

def check(name,V,E,signatures=None,check_binary=True):
    fs=range(1<<len(E)) if signatures is None else signatures
    base=spin(V,E)
    results=[spin(2*V,lift(V,E,F))/base**2 for F in fs]
    for law in ([merged,binary] if check_binary else [merged]):
        numerator=[0]*len(fs)
        denom=0
        for masks,w in law(V,E):
            denom+=w
            for j,F in enumerate(fs):
                if all((F&m).bit_count()%2==0 for m in masks):
                    numerator[j]+=w
        assert [Q(x,denom) for x in numerator]==results, (name,law.__name__)
    assert all(0<r<=1 for r in results)
    print(name, len(fs), 'signatures, min P =',min(results))
    return results

def torus(dims,axis=0):
    index={v:i for i,v in enumerate(product(*(range(k) for k in dims)))}
    edges=[]
    F=0
    for v,i in index.items():
        for a,k in enumerate(dims):
            w=list(v)
            w[a]=(w[a]+1)%k
            if a==axis and w[a]==0: F |= 1<<len(edges)
            edges.append((i,index[tuple(w)],1,4))
    return len(index),edges,F

def trace(dims,axis,t):
    """Direct normalized spin sum by row transfer, x=1/4."""
    cross=dims[:axis]+dims[axis+1:]
    V,E,_=torus(cross)
    N=1<<V
    row=[prod(4+(-1 if ((s>>i)^(s>>j))&1 else 1) for i,j,_,_ in E)
         for s in range(N)]
    T=[[row[s]*5**(V-(s^r).bit_count())*3**(s^r).bit_count()
        for r in range(N)] for s in range(N)]
    P=T
    for _ in range(t-1):
        P=[[sum(a*b for a,b in zip(x,y)) for y in zip(*T)] for x in P]
    return Q(sum(P[i][i] for i in range(N)),(N*4**(len(E)+V))**t)

def main():
    check('weighted K4',4,[(0,1,1,5),(0,2,2,7),(0,3,3,8),
                           (1,2,1,3),(1,3,3,10),(2,3,1,4)])
    check('parallel edges and loop',3,[(0,1,2,3),(0,1,1,2),(1,1,1,4)])
    pairs=[(0,1),(0,1),(2,3),(2,3)]
    for bridge in [False,True]:
        check('two cycles, bridge='+str(bridge),4,
              [(i,j,1,2) for i,j in pairs+([(1,2)] if bridge else [])])
    dims=(1,1,1)
    p0=spin(*torus(dims)[:2])
    D=0.
    for i in range(3):
        V,E,F=torus(dims,i)
        a=trace(dims,i,1)
        b=trace(dims,i,2)
        r=check(str(dims),V,E,[F],i<2)[0]
        assert r==b/a**2 and a==spin(V,E)
        dims=tuple(2*k if j==i else k for j,k in enumerate(dims))
        assert b==spin(*torus(dims)[:2])
        D-=log(r)/2**(i+1)
    assert abs(D-log(p0)+log(b)/8)<1e-14
    print(f'D_1 = {D:.12f}, x = 1/4')
    V,E,F=torus((3,2),0)
    r=check('3 by 2 periodic',V,E,[F],False)[0]
    assert r==trace((3,2),0,6)/trace((3,2),0,3)**2
    print('All exact-ratio checks passed.')

if __name__=='__main__':
    main()

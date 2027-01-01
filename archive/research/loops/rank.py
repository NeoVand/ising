"""Independent order checks for winding-rank filters.
No multigraph cumulants as input. Python 3.10+, standard library.
"""
from itertools import product
from fractions import Fraction as Q
from collections import deque, defaultdict, Counter
from math import comb

def plane(b):
    return tuple(j for j in range(8) if (j&b).bit_count()%2==0)
def line(b): return (0,b)
full=tuple(range(8))

def graph(n,H):
    cosets=sorted({min(h^i for h in H) for i in range(8)})
    sites=list(product(range(n),range(n),range(n),cosets))
    pos={v:i for i,v in enumerate(sites)}
    def step(v,a):
        x=list(v)
        x[a]+=1
        if x[a]==n:
            x[a]=0
            x[3]=min(x[3]^(1<<a)^h for h in H)
        return tuple(x)
    edges=[(i,pos[step(v,a)]) for i,v in enumerate(sites) for a in range(3)]
    adj=[set() for _ in sites]
    for j,(u,v) in enumerate(edges):
        adj[u].add((v,1<<j))
        adj[v].add((u,1<<j))
    return edges,adj

def rooted_polymers(adj,M,root=0):
    # Connected even edge sets containing root from edge-simple tours.
    dist=[M+1]*len(adj)
    dist[root]=0
    queue=deque([root])
    while queue:
        x=queue.popleft()
        for y,e in adj[x]:
            if dist[y]>dist[x]+1:
                queue.append(y)
                dist[y]=dist[x]+1
    seen={}
    def go(v,d,used,support):
        if v==root and d>0: seen[used]=support
        if d==M: return
        for w,e in adj[v]:
            if not (used&e) and dist[w]+d+1<=M:
                go(w,d+1,used|e,support|1<<w)
    go(root,0,0,1<<root)
    return seen

def coeff(n,H):
    # Through degree 3n <= 9 the log contains at most three polymers.
    # Root one component, a common vertex of two, or the middle
    # component of a spanning path of three. Keep identical polymers.
    assert 1<=n<=3
    edges,adj=graph(n,H)
    M=3*n
    ans=[Q(0)]*(M+1)
    R=rooted_polymers(adj,M)
    by=defaultdict(list)
    for e,v in R.items():
        d=e.bit_count()
        assert d>=n
        ans[d]+=Q(1,v.bit_count())
        by[d].append(v)
    for i in range(n,2*n+1):
        for j in range(n,M-i+1):
            sizes=Counter((a&b).bit_count() for a in by[i] for b in by[j])
            ans[i+j]-=sum(Q(m,2*k) for k,m in sizes.items())
    small={}
    for i in range(len(adj)):
        small.update(rooted_polymers(adj,n,i))
    for a in by[n]:
        nbr=[b for b in small.values() if b&a]
        tri=sum(bool(b&c) for b in nbr for c in nbr)
        ans[M]+=Q(3*len(nbr)**2-tri,6*a.bit_count())
    return ans

def direct(n,H,m):
    # For n=1 compute the full finite spin sum with rational independent
    # spin mean m. Report log pressure coefficients after dropping coshes.
    edges,adj=graph(n,H)
    M=3*n
    z=[Q(0)]*(M+1)
    for sig in product((1,-1),repeat=len(adj)):
        p=Q(1)
        for s in sig: p*=(1+m*s)/2
        a=[p]+[0]*M
        for i,j in edges:
            for k in range(M,0,-1):
                a[k]+=sig[i]*sig[j]*a[k-1]
        z=[u+v for u,v in zip(z,a)]
    assert z[0]==1
    L=[Q(0)]
    for k in range(1,M+1):
        L.append(z[k]-sum(Q(j,k)*L[j]*z[k-j] for j in range(1,k)))
    return [v/len(adj) for v in L]

def check(n,m):
    def P(H):
        return direct(n,H,m) if m else coeff(n,H)
    cube=P(full)
    planes=[P(plane(b)) for b in (1,3,7)]
    lines=[P(line(b)) for b in (1,3,7)]
    double=P((0,))
    def total(rows,k):
        return 3*rows[0][k]+3*rows[1][k]+rows[2][k]
    two=[]; three=[]
    for k,x in enumerate(cube):
        two.append((total(planes,k)-3*x)/4-double[k])
        three.append((x-total(planes,k)+2*total(lines,k))/8-double[k])
    c2=1-m*m
    c4=-2*c2*(1-3*m*m)
    c6=8*c2*(2-15*m*m+15*m**4)
    assert all(v==0 for v in two[:2*n]+three[:3*n])
    assert two[2*n]==-Q(3,2)*c4*c2**(2*n-2), two
    expected=c6 if n==1 else c6*c2**(3*n-3)+3*(n-1)*c4**2*c2**(3*n-4)
    assert three[3*n]==expected/8
    print(f'n={n}, mean={m}: [t^{2*n}](P7-p2n)={two[2*n]}, [t^{3*n}](P14-p2n)={three[3*n]}')
    if n==1 and not m:
        for H in (full,plane(1),plane(3),plane(7),line(1),line(3),line(7),(0,)):
            assert direct(1,H,m)==coeff(1,H)
    if not m:
        # First discrepancy between doubled cube and bulk.
        bulk={4:3,6:22,8:Q(375,2)}
        assert double[2*n]-bulk.get(2*n,0)==Q(3,2*n)
    if n==3:
        print('P7-p2n, through 9:', *two)
        print('P14-p2n, through 9:', *three)

if __name__=='__main__':
    for n in (1,2,3): check(n,Q(0))
    for m in (Q(1,3),Q(2,3),Q(3,4)): check(1,m)
    print('PASS all rank-filter and leading-coefficient checks')


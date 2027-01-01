"""Compare q=2 and q=3 projection remainders through 4n-1 at zero field.
A direct tour expansion uses at most three hard-core polymers.
"""
from rank import rooted_polymers, Q, product, defaultdict, Counter

def quotient(n,q,s,d):
    # s coordinates of representative are one. d = dimension of kernel.
    # The hyperoctahedral orbit classification here uses q in {2,3}.
    def rep(x):
        if d==3: return ()
        if d==2: return (sum(x[:s])%q,)
        if d==1: return tuple((x[j]-x[0]*(j<s))%q for j in (1,2))
        return x
    ids=sorted(set(map(rep,product(range(q),repeat=3))))
    generator={rep(a):a for a in product(range(q),repeat=3)}
    sites=list(product(range(n),range(n),range(n),ids))
    pos={v:i for i,v in enumerate(sites)}
    adj=[set() for v in sites]
    for i,v in enumerate(sites):
        for j in range(3):
            w=list(v)
            w[j]=(v[j]+1)%n
            if not w[j]:
                a=list(generator[v[-1]])
                a[j]=(a[j]+1)%q
                w[-1]=rep(tuple(a))
            h=pos[tuple(w)]
            a=1<<(3*i+j)
            adj[i].add((h,a)); adj[h].add((i,a))
    return adj

def logs(n,adj):
    M=4*n-1
    ans=[Q(0)]*(M+1)
    R=rooted_polymers(adj,M)
    by=defaultdict(list)
    for edges,v in R.items():
        k=edges.bit_count()
        assert k>=n
        ans[k]+=Q(1,v.bit_count())
        if k<=M-n: by[k].append(v)
    for i in range(n,M-n+1):
        for j in range(n,M-i+1):
            sizes=Counter((a&b).bit_count() for a in by[i] for b in by[j])
            ans[i+j]-=sum(Q(m,2*k) for k,m in sizes.items())
    nearby={}
    for v in range(len(adj)):
        nearby.update(rooted_polymers(adj,M-2*n,v))
    for i in range(n,M-2*n+1):
        for a in by[i]:
            bs=[(e.bit_count(),b) for e,b in nearby.items() if a&b and e.bit_count()<=M-i-n]
            terms=Counter()
            for j,b in bs:
                for k,c in bs:
                    if i+j+k<=M:
                        terms[i+j+k]+=3-bool(b&c)
            for k,num in terms.items():
                ans[k]+=Q(num,6*a.bit_count())
    return ans

def rank_three(n,q):
    def pressure(s,d): return logs(n,quotient(n,q,s,d))
    ret=pressure(0,3)
    for d,w in ((2,-1),(1,q),(0,-q**3)):
        for s,m in ([(1,3),(2,3*(q-1)),(3,(q-1)**2)] if d else [(0,1)]):
            ret=[a+w*m*b for a,b in zip(ret,pressure(s,d))]
    return ret

if __name__=='__main__':
    for n in (1,2,3):
        a=rank_three(n,2)
        assert a==rank_three(n,3)
        assert a[:3*n]==[0]*(3*n) and a[3*n]==4*(3*n+1)
        print('n',n,'common rank-three terms from 3n to 4n-1',*a[3*n:],flush=True)
    print('PASS q=2 versus q=3')


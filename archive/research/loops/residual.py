"""Direct connected graph test of the screened two-site determinant.
Compare through 10 lines, allowing any even valence and repeated sites.
No thermodynamic or self-consistency assumption on the edge weights.
"""
from fractions import Fraction as Q
from math import prod, factorial, comb
from itertools import product, combinations_with_replacement

N=10
def multigraphs(deg):
    n=len(deg)
    avail=list(deg)
    es=[]
    def row(i):
        if i==n:
            seen={0}
            for _ in range(n):
                for a,b,m in es:
                    if a in seen or b in seen:seen.update((a,b))
            if len(seen)==n: yield tuple(es)
            return
        def col(j):
            if j==n:
                if not avail[i]:yield from row(i+1)
                return
            maxm=avail[i]//2 if i==j else min(avail[i],avail[j])
            if i==j and deg[i]==4:maxm=0
            for m in range(maxm+1):
                if m:es.append((i,j,m))
                avail[i]-=m
                avail[j]-=m
                yield from col(j+1)
                avail[j]+=m
                avail[i]+=m
                if m:es.pop()
        yield from col(i)
    yield from row(0)

# d^j log cosh(t) at t=0 from the moment-cumulant recurrence.
kappa={2:1}
for m in range(4,2*N+1,2):
    kappa[m]=1-sum(comb(m-1,j-1)*kappa[j] for j in range(2,m,2))

def graph_series(a,b,c):
    out=[Q(0)]*(N+1)
    for n in range(1,N//2+1):
        for deg in combinations_with_replacement(range(4,2*N+1,2),n):
            k=sum(deg)//2
            if k>N:continue
            # Labels ordered by degree replace n! by within-class factorials.
            w=Q(prod(kappa[d] for d in deg),prod(factorial(deg.count(d)) for d in set(deg)))
            for es in multigraphs(deg):
                den=prod(factorial(m)*(2**m if i==j else 1) for i,j,m in es)
                s=0
                for pos in product((0,1),repeat=n):
                    r=1
                    for i,j,m in es:
                        equal=pos[i]==pos[j]
                        z=a if equal else b
                        v=z**m
                        if m>=3 and deg[i]==deg[j]==4 and not equal:
                            v-=comb(m,3)*c**3*(b-c)**(m-3)
                        r*=v
                    s+=r
                out[k]+=w*s/den
    return out

def log(z):
    assert z[0]==1
    f=[Q(0)]
    for i in range(1,N+1):
        f.append(z[i]-sum(Q(k,i)*f[k]*z[i-k] for k in range(1,i)))
    return f
def exp(z):
    assert z[0]==0
    f=[Q(1)]
    for i in range(1,N+1):
        f.append(sum(Q(k,i)*z[k]*f[i-k] for k in range(1,i+1)))
    return f
def determinant(a,b,c):
    # J diagonal a u and off-diagonal b u. Bare line c u.
    total=[Q(0)]*(N+1);Z=[Q(0)]*(N+1)
    total[2]=-Q(a*a,2)
    total[4]=Q(2*c**4,3)
    for sign in (1,-1):
        j=a+sign*b
        d=[1,j,-j*a,0,Q(2*sign*j*c**3,3)]+[0]*(N-4)
        L=[Q(0)]
        for i in range(1,N+1):
            L.append((j if i==1 else 0)-sum(d[k]*L[i-k] for k in range(1,i+1)))
        total=[r-l/2 for r,l in zip(total,log(d))]
        Z=[z+q/2 for z,q in zip(Z,exp(L))]
    return [r+l for r,l in zip(total,log(Z))]

if __name__=='__main__':
    for vals in [(1,2,1),(2,-1,3),(0,3,3),(1,1,0),(-2,1,-1)]:
        g=graph_series(*vals)
        d=determinant(*vals)
        assert d==g,(d,g)
        print('a,b,c',vals,'from order 3',*g[3:])
    print('PASS five independent checks of residual determinant through order 10')


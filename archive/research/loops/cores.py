"""Cubic interacting-loop resummation by distinct non-Gaussian sites.
Exact integer jets. Python >= 3.10, standard library only.
Usage: python3 cores.py [12]. The order must be even, between 4 and 14.
"""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from functools import cache
from math import factorial as fact, comb, prod
from collections import Counter, defaultdict
import sys

N=int(sys.argv[1]) if __name__=='__main__' and len(sys.argv)>1 else 12
assert N%2==0 and 4<=N<=14
F=[fact(k) for k in range(N+1)]
zero=[0]*(N+1)
one=[1]+zero[1:]

def mul(a,b):
    c=zero[:]
    for i,x in enumerate(a):
        if x:
            for j in range(N+1-i):
                if b[j]: c[i+j]+=x*b[j]
    return c

def recip(a):
    b=one[:]
    for n in range(1,N+1):
        b[n]=-sum(a[i]*b[n-i] for i in range(1,n+1))
    return b

@cache
def walk(delta):
    d=sum(delta)
    w=zero[:]
    for k in range((N-d)//2+1):
        n=d+2*k
        for a in range(k+1):
            for b in range(k+1-a):
                w[n]+=F[n]//prod(F[u]*F[u+v] for u,v in zip((a,b,k-a-b),delta))
    return w

b=walk((0,0,0))
ib=recip(b)
@cache
def covariance(delta):
    return mul(ib,walk(delta))

def distance(p,q):
    return tuple(sorted(abs(a-b) for a,b in zip(p,q)))

def edges(s):
    return list(combinations(range(s),2))

def weighted_mst(s,d):
    rr=[min(d[i]) for i in range(s)]
    low=4*sum(rr)
    seen={0}
    while len(seen)<s:
        t,j=min((2*d[i][j]-rr[i]-rr[j],j) for i in seen for j in range(s) if j not in seen)
        low+=t
        if low>2*N: break
        seen.add(j)
    return low

def possible(X):
    # Every contributing term connects the occupied sites, with even
    # degree >=4. Reserve the excess cost of a minimum spanning tree.
    s=len(X)
    ds=[[0]*s for _ in X]
    for i in range(s): ds[i][i]=1000
    for i,j in edges(s):
        x,y=X[i],X[j]
        ds[i][j]=ds[j][i]=abs(x[0]-y[0])+abs(x[1]-y[1])+abs(x[2]-y[2])
    if 4*sum(map(min,ds))>2*N: return False
    return weighted_mst(s,ds)<=2*N

def spans(X):
    return tuple(max(row)-min(row) for row in zip(*X))

@cache
def actions(L):
    return [(p,signs) for p in permutations(range(3))
             if tuple(L[k] for k in p)==tuple(sorted(L))
             for signs in product(*[range(1+(L[k]!=0)) for k in p])]

def canonical(X):
    mins=tuple(map(min,zip(*X)))
    L=spans(X)
    bounds=tuple((m,m+l) for m,l in zip(mins,L))
    return min(tuple(sorted(tuple(abs(x[j]-bounds[j][r]) for j,r in zip(p,signs)) for x in X))
               for p,signs in actions(L))

def shapes(s):
    # The shortest possible closed tour of a configuration has length
    # at least twice the sum of the coordinate spans.
    for i in range(N//6+1):
        for j in range(i,(N//2-i)//2+1):
            for k in range(j,N//2-i-j+1):
                L=(i,j,k)
                mult=6//prod(fact(v) for v in Counter(L).values())
                box=list(product(range(i+1),range(j+1),range(k+1)))
                for X in combinations(box,s):
                    if X[0][0]!=0 or X[-1][0]!=i: continue
                    if j and (not any(x[1]==0 for x in X) or not any(x[1]==j for x in X)): continue
                    if not any(x[2]==0 for x in X) or not any(x[2]==k for x in X): continue
                    if possible(X):
                        yield canonical(X),mult

def logegf(a):
    # a[0]=1, all entries are factorial-scaled
    v=zero[:]
    for i in range(1,N+1):
        v[i]=a[i]-sum(comb(i-1,j-1)*v[j]*a[i-j] for j in range(1,i))
    return v

def expegf(a):
    # input ordinary Taylor, a[0]=0, output factorial-scaled
    v=one[:]
    for i in range(1,N+1):
        v[i]=sum(comb(i-1,j-1)*F[j]*a[j]*v[i-j] for j in range(1,i+1) if a[j])
    return v

def matrix_jet(X):
    # R = normalized covariance. W = I-R^{-1}.
    # d log det R = tr(R^{-1} dR).
    s=len(X)
    E=edges(s)
    links={(i,j):[(k,z) for k,z in enumerate(covariance(distance(X[i],X[j]))) if z] for i,j in E}
    W=[[zero[:] for _ in X] for _ in X]
    det=zero[:]
    for n in range(1,N+1):
        for (i,j),series in links.items():
            for k,z in series:
                if k>n: break
                if k==n:
                    W[i][j][n]+=z
                    W[j][i][n]+=z
                else:
                    for a in range(s):
                        W[i][a][n]-=z*W[j][a][n-k]
                        W[j][a][n]-=z*W[i][a][n-k]
                    det[n]-=2*F[n-1]*k*z*W[i][j][n-k]
    # Uniform independent spin average, with one sign fixed.
    avg=zero[:]
    for signs in product((1,-1),repeat=s-1):
        sig=(1,)+signs
        exponent=zero[:]
        for i,j in E:
            c=sig[i]*sig[j]
            for n,a in enumerate(W[i][j]):
                exponent[n]+=c*a
        z=expegf(exponent)
        for n in range(N+1): avg[n]+=z[n]
    assert all(v%2**(s-1)==0 for v in avg)
    lg=logegf([v//2**(s-1) for v in avg])
    for n in range(1,N+1):
        u=F[n]*sum(W[i][i][n] for i in range(s))-det[n]
        assert u%2==0
        lg[n]+=u//2
    return lg

@cache
def cumulant(X):
    if len(X)<2 or not possible(X): return tuple(zero)
    a=matrix_jet(X)
    for s in range(2,len(X)):
        for Y in combinations(X,s):
            v=cumulant(canonical(Y))
            for n,k in enumerate(v): a[n]-=k
    assert not any(a[:2*len(X)])
    assert not any(a[1::2])
    return tuple(a)


def sphere():
    # F0=(b-1-log b-<log(1-x A)>)/2 ; b=<1/(1-x A)>
    lb=logegf([v*F[i] for i,v in enumerate(b)])
    return [0]+[(Q(b[i])+Q(b[i],i)-Q(lb[i],F[i]))/2 for i in range(1,N+1)]

def composition(p,q):
    out=zero[:]
    for a in reversed(p):
        out=mul(out,q)
        out[0]+=a
    return out

def back_to_t(p):
    # Invert K=x b(x)=atanh(t) by fixed point in the t-adic ring.
    K=[0 if j%2==0 else Q(1,j) for j in range(N+1)]
    x=K
    for _ in range(N//2):
        x=mul(K,composition(ib,x))
    return composition(p,x)

def report():
    # Reference coefficients of p-log 2-3 log cosh K in t=tanh K:
    # Arisue and Fujiwara, arXiv:hep-lat/0209002, Table I.
    target=[0,0,3,22,Q(375,2),1980,24044,319170]
    def show(a):
        return ' '.join(str(x) for x in a[2::2])
    print('powers of t',*range(2,N+1,2))
    a=sphere()
    print('Gaussian convention: subtract 3 log cosh K in the first row only.')
    print('Gaussian',show([x-(Q(3,n) if n>0 and n%2==0 else 0)
                             for n,x in enumerate(back_to_t(a))]))
    for s in range(2,N//2+1):
        if s%2 and 2*s==N: continue  # no nearest-neighbor 4-regular graph on odd order
        ct=Counter()
        for X,c in shapes(s): ct[X]+=c
        term=zero[:]
        for X,c in ct.items():
            for j,val in enumerate(cumulant(X)):
                term[j]+=Q(c*val,F[j])
        for j,x in enumerate(term): a[j]+=x
        print('sites',s,'shapes',len(ct),'embeddings/site',sum(ct.values()),
              'contribution',show(back_to_t(term)),flush=True)
    v=back_to_t(a)
    for n in range(2,N+1,2): v[n]-=Q(3,n)
    print('reconstructed',show(v))
    assert v[::2]==target[:N//2+1]
    print('PASS exact equality')

if __name__=='__main__':
    report()


"""All index-q helical quotients of the cubic Ising model.
Integer spin histograms and exact series. Standard library only.
"""
import sys
from collections import Counter
from itertools import product, combinations
from math import exp,log,comb,prod
from fractions import Fraction as Q

def canonical(slopes,q):
    return min(tuple(sorted(min(a*r%q, -a*r%q) for a in slopes)) for r in range(1,q))

def classes(q):
    # First nonzero coordinate is 1, hence one representative per plane.
    slopes=Counter()
    for size in range(3):
        for suffix in product(range(q),repeat=size):
            slopes[canonical((0,)*(2-size)+(1,)+suffix,q)]+=1
    assert sum(slopes.values())==q*q+q+1
    return slopes

def necklaces(q):
    # Binary necklaces, using aperiodic prefixes. The shift orbit has
    # length q except for 0 and 1 because q is prime. Combine complements.
    bits=[0]*(q+1)
    def visit(k,r,x,w):
        if k>q:
            if q%r==0 and w<=q//2: yield x,w,r
            return
        if w>q//2: return
        bits[k]=bits[k-r]
        yield from visit(k+1,r,2*x+bits[k],w+bits[k])
        if bits[k-r]==0:
            bits[k]=1
            yield from visit(k+1,k,2*x+1,w+1)
    yield from visit(1,1,0,0)

def histogram(q):
    cols=classes(q)
    hist={v:Counter() for v in cols}
    mask=(1<<q)-1
    for x,w,r in necklaces(q):
        mismatch=[(x^(((x<<i)|(x>>(q-i)))&mask)).bit_count() for i in range(q//2+1)]
        for a,b,c in cols:
            d=mismatch[a]+mismatch[b]+mismatch[c]
            hist[a,b,c][w,d]+=r
            hist[a,b,c][q-w,d]+=r
    assert all(sum(t.values())==2**q for t in hist.values())
    return cols,hist

def series(q,hist,m,M):
    # t=tanh K. A sign disagreement contributes (1-t), else (1+t).
    # Product reference measure with single-spin mean m.
    z=[Q(0)]*(M+1)
    for (w,d),num in hist.items():
        mass=num*((1-m)/2)**w*((1+m)/2)**(q-w)
        for k in range(M+1):
            z[k]+=mass*sum((-1)**i*comb(d,i)*comb(3*q-d,k-i) for i in range(k+1))
    assert z[0]==1
    L=[Q(0)]
    for k in range(1,M+1):
        L.append(z[k]-sum(Q(j,k)*L[j]*z[k-j] for j in range(1,k)))
    return [r/q for r in L]

def average(q,m,M,cols,hist):
    ans=[Q(0)]*(M+1)
    for v,num in cols.items():
        for i,x in enumerate(series(q,hist[v],m,M)):
            ans[i]+=num*x
    return ans

def pressure(q,K,h,cols,hist):
    # binary64 diagnostic, scaled by largest possible exponent
    return sum(num*(3*K+h+log(sum(c*exp(-2*(K*d+h*w)) for (w,d),c in hist[v].items()))/q)
               for v,num in cols.items())

def project(table,nodes):
    return sum(table[q]/prod(q-j for j in nodes if j!=q) for q in nodes)

def threshold(q):
    return min(sum(a) for r in (1,2,3) for a in product(range(1,q+1),repeat=r) if prod(a)>=q)

if __name__=='__main__':
    primes=(5,7,11,13,17,19,23)
    M=12
    fields=[Q(0),Q(1,3)]
    probes=[(.12,0),(.18,0),(.221654626,.25)]
    rows={}
    values={}
    print('prime classes guaranteed-through')
    for q in primes:
        cols,hist=histogram(q)
        print(q,len(cols),threshold(q)-1,flush=True)
        for m in fields: rows[q,m]=average(q,m,M,cols,hist)
        for i,(K,h) in enumerate(probes): values[q,i]=pressure(q,K,h,cols,hist)
    count=0
    bulk=[0,0,0,0,3,0,22,0,Q(375,2),0,1980,0,24044]
    for m in fields:
        for qs in combinations(primes,4):
            for k in range(threshold(min(qs))):
                assert project({q:rows[q,m][k] for q in qs},qs)==0
                count+=1
        for qs in combinations(primes,3):
            if m==0:
                for k in range(threshold(min(qs))):
                    assert project({q:rows[q,m][k] for q in qs},qs)==bulk[k]
                    count+=1
        print('mean',m)
        nodes=primes[-3:]
        rec=[project({q:rows[q,m][k] for q in nodes},nodes) for k in range(M+1)]
        print('from',nodes,'powers 0..8:',*rec[:9])
        print('next coefficient (not guaranteed)',rec[9])
    print('PASS',count,'exact polynomial consistency or bulk coefficient tests')
    print('floating pressure diagnostics (no error certificate)')
    for i,p in enumerate(probes):
        table={q:values[q,i] for q in primes}
        print(p)
        for qs in [(5,7,11),(7,13,19),(11,17,23)]:
            mixed=project(table,qs)
            print(qs,'mean on largest %.11f   divided difference %.11f' %
                (table[qs[-1]]/(qs[-1]**2+qs[-1]+1),mixed))


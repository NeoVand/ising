"""Exact pressure checks and numerical illustrations. Use standard Python 3."""
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from itertools import combinations
from random import Random
from math import comb, factorial
from pressure import read_rows, DATA, moments, integrated_weights, log_one_plus
from compare import OUT, isotropic_p, anisotropic_p, chain_g


def log_bound(x):
    assert x >= 1
    k = 0
    while x >= 2:
        x /= 2
        k += 1
    a, b = log_one_plus(1)
    c, d = log_one_plus(x-1)
    return k*a+c, k*b+d


def prefix(v, edges, degree):
    den = 1
    for i, j, u in edges:
        den *= u.denominator
    z = [0]*(degree+1)
    for k in range(degree+1):
        for subset in combinations(range(v), k):
            s = set(subset)
            value = 1
            for i, j, u in edges:
                value *= u.numerator if (i in s) != (j in s) else u.denominator
            z[k] += value
    return [F(t, den) for t in z]


def check():
    rng = Random(20261230)
    weights = {n:integrated_weights(n,F(1),100) for n in (2,3,4,6,8,12,16)}
    tests = 0
    for trial in range(60):
        v = 2 + trial % 9
        edges = [(i,j,F(rng.randint(1,8),8)) for i,j in combinations(range(v),2)
                 if rng.random() < .45]
        z = prefix(v,edges,v)
        lo,hi = log_bound(sum(z))
        g = [F(1)]
        for k in range(1,max(weights)):
            g.append(-k*(z[k] if k<=v else F(0))/v - sum(g[k-i]*z[i] for i in range(1,min(v,k-1)+1)))
        assert all(abs(x)<=1 for x in g)
        for n,(w,e) in weights.items():
            low = -sum(w[j]*g[j] for j in range(1,n))
            assert low+e <= lo/v
            if n%2 and all(u==1 for _,_,u in edges):
                # Independent spins at odd n attain U exactly (all zero angles π).
                # The two numerical enclosures must intersect in this case.
                assert low-e+log_one_plus(1)[0]/n <= hi/v
                assert lo/v <= low+e+log_one_plus(1)[1]/n
            else:
                assert hi/v <= low-e+log_one_plus(1)[0]/n
            tests += 1
    print(tests,"zero-field checks passed with outward rational arithmetic")
    for n in range(3,6):
        v = 9*n
        def ix(x,y,z):
            return 9*(x%n)+3*(y%3)+(z%3)
        def graph(screw):
            for x in range(n):
                for y in range(3):
                    for z in range(3):
                        i = ix(x,y,z)
                        yield i,ix(x+1,y+screw*(x==n-1),z),F(1,4)
                        yield i,ix(x,y+1,z),F(3,4)
                        yield i,ix(x,y,z+1),F(3,4)
        p,q = [prefix(v,list(graph(s)),n if n<5 else n-1) for s in (0,1)]
        assert p[:n]==q[:n]
        if n<5:
            assert p[n]!=q[n]
        print(f"n={n}, V={v}, identical coefficients 0 to {n-1}",
              "and distinct at n" if n<5 else "")
    g = moments({j:r for j,r in read_rows(DATA).items() if j<=11}, F(1,2))
    w,e = weights[12]
    l,h = log_one_plus(1)
    low = -sum(w[j]*g[j] for j in range(1,12))
    lo,hi = 3*l/4+low-e, 3*h/4+low+e+h/12
    print("Rational enclosure K=log(2)/4, n=12",
          (lo*10**14).__floor__(),(hi*10**14).__ceil__(),"times 10^-14")


def cubic_enclosure():
    """K is an exact decimal. Taylor bracket + Lipschitz error, no floating point."""
    n = 35
    k = F('0.221654626')
    # For 0 < 4K < 1, the odd Taylor sum lies below the exponential.
    x = 4*k
    assert 0 < x < 1
    a = sum((-x)**j/factorial(j) for j in range(120))
    scale = 10**120
    y = F((scale*a).__floor__(),scale)
    eps = F(1,scale) + x**120/factorial(120)
    assert 0 < y < y+eps < 1
    rows = read_rows(DATA)
    g = moments(rows,y)
    # Bound |G'_j| uniformly on [0,1] by differentiating the triangular transform.
    deriv = [0]
    for j,row in rows.items():
        deriv.append(sum((j+i)*abs(b) for i,b in enumerate(row))+
                     sum(comb(2*j,j+i)*deriv[i] for i in range(1,j)))
    w,tail = integrated_weights(n,F(1),106)
    err = tail + eps*sum(abs(w[j])*deriv[j] for j in range(1,n))
    assert err < F(1,10**26)
    lo = 3*k - sum(w[j]*g[j] for j in range(1,n))
    hi = lo + log_one_plus(1)[1]/n
    l,u = ((lo-err)*10**12).__floor__(), ((hi+err)*10**12).__ceil__()
    print("Outward bounds, conditional on 34 rows, K=0.221654626",l,u,"times 10^-12")
    assert F(76762,100000) < lo-err < hi+err < F(78743,100000)


def tables():
    with localcontext() as ctx:
        ctx.prec=200
        iso = [D(a)-D(b)*D(2).sqrt() for _,a,b in
               (l.split() for l in (OUT/'square-moments.txt').read_text().splitlines())]
        ani = [D(x)/D(36)**int(j) for j,x in
               (l.split() for l in (OUT/'anisotropic-moments.txt').read_text().splitlines())]
        rows=read_rows(DATA)
        ctx.prec=88
        cases = [('iso',iso,(1+D(2).sqrt()).ln(),isotropic_p()),
                 ('ani',ani,D(6).ln()/2,anisotropic_p())]
        for k in map(D,('0.3','1.5','2.5')):
            cases.append(('chain'+str(k),chain_g(k,31),k,(k.exp()+(-k).exp()).ln()))
        for k in map(D,('0.10','0.221654626','0.30')):
            cases.append(('cubic'+str(k),moments(rows,(-4*k).exp()),3*k,None))
        ln2=D(2).ln()
        with (OUT/'sharp.dat').open('w') as f:
            print('case n lower middle upper miderr fraction',file=f)
            for n in range(2,36):
                w,e=integrated_weights(n,D(1),180)
                assert e < D('1e-48')
                for name,g,c,truth in cases:
                    if len(g)<n: continue
                    low=c-sum(w[j]*g[j] for j in range(1,n))
                    up=low+ln2/n
                    mid=(low+up)/2
                    if truth is not None:
                        assert low<=truth<=up
                        errors=f'{abs(truth-mid):.10e} {(up-truth)*n/ln2:.10e}'
                    else:
                        errors='nan nan'
                    print(name,n,*(f'{x:.15f}' for x in (low,mid,up)),errors,file=f)
                    if n==32 or name.startswith('cubic') and n in (30,35):
                        print(name,n,*(f'{x:.9f}' for x in (low,mid,up)),errors)


if __name__ == '__main__':
    if not __debug__: raise RuntimeError('Enable assertions')
    check()
    cubic_enclosure()
    tables()

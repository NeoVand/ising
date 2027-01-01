"""Exact rational checks for Ising cover recursions and spectral obstruction.

Run with Python >=3.10. All arithmetic uses integers or fractions.
Each oriented edge is (tail, head, positive-denominator tanh(K) as Fraction).
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import prod


def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b


def subsets(m):
    s = m
    while True:
        yield s
        if s == 0:
            break
        s = (s-1) & m


def dot(a,b):
    return (a&b).bit_count()%2


def boundary(E,b):
    c = 0
    for i in bits(b):
        u,v,_ = E[i]
        c ^= (1<<u) ^ (1<<v)
    return c


def normalize(D):
    s = sum(D.values())
    return {a:w/s for a,w in D.items() if w}


def even_law(E):
    return normalize({a:prod(E[i][2] for i in bits(a))
                      for a in range(1<<len(E)) if boundary(E,a)==0})


def merged(E,law):
    # (support of sum, parity of sum)
    result = defaultdict(Q)
    full = (1<<len(E))-1
    for a,p in law.items():
        for b,q in law.items():
            remaining = full^(a|b)
            for t in subsets(remaining):
                w = p*q*prod(E[i][2]**2 if t>>i&1 else 1-E[i][2]**2
                              for i in bits(remaining))
                result[(a|b|t,a^b)] += w
    assert sum(result.values())==1
    return dict(result)


def merge_direct(E,n):
    result = {}
    for u in range(1<<len(E)):
        counts = defaultdict(int)
        for a in subsets(u):
            counts[boundary(E,a)] += 1
        for z in subsets(u):
            if boundary(E,z):
                continue
            # k = n - rank of incidence on u
            w = Q(1<<n, len(counts))
            for i in bits(u):
                x = E[i][2]
                w *= 2*(x if z>>i&1 else x*x)/(1-x*x)
            result[u,z] = w
    return normalize(result)


def lift(E,n,volt,d=2):
    return [(u+n*a,v+n*((a+volt[i])%d),x)
            for a in range(d) for i,(u,v,x) in enumerate(E)]


def solve(E,n,law,F):
    # Lift even law. Also evaluate ALL updated characters by the cut test.
    m = len(E)
    new = defaultdict(Q)
    transform = defaultdict(Q)
    for (u,z),p in law.items():
        c = 0
        for i in bits(z&F):
            c ^= 1<<E[i][1]
        solutions = [a for a in subsets(u) if boundary(E,a)==c]
        if not solutions:
            continue
        for a in solutions:
            new[z^a^(a<<m)] += p/len(solutions)
        cuts = {}
        for h in range(1<<n):
            r = sum((((h>>i)^(h>>j))&1)<<k for k,(i,j,_) in enumerate(E))
            assert r&u not in cuts or cuts[r&u]==dot(c,h)
            cuts[r&u] = dot(c,h)
        for g in range(1<<(2*m)):
            b = (g^(g>>m))&u
            if b in cuts:
                transform[g] += p*(-1)**(dot(g,z)^cuts[b])
    P = sum(new.values())
    for g in range(1<<(2*m)):
        assert transform[g]==sum(p*(-1)**dot(a,g) for a,p in new.items())
    return P,normalize(new)


def spin(E,n,F=0):
    # Z divided by 2^n times product of cosh K_e. Allows negative seam bonds.
    return Q(sum(prod(x.denominator+x.numerator*(-1)**(((s>>i)^(s>>j)^(F>>k))&1)
                      for k,(i,j,x) in enumerate(E))
                 for s in range(1<<n)),
             (1<<n)*prod(x.denominator for i,j,x in E))


def test_recursion():
    weighted = [(0,1,Q(1,3)),(1,2,Q(2,5)),(2,0,Q(3,8)),(0,2,Q(1,4))]
    for E,n in [(weighted,3),([(0,0,Q(1,4)),(0,1,Q(1,2)),(1,1,Q(2,3))],2)]:
        base = merged(E,even_law(E))
        assert base==merge_direct(E,n)
        for F in range(1<<len(E)):
            P,new = solve(E,n,base,F)
            H = lift(E,n,[(F>>i)&1 for i in range(len(E))])
            assert P==spin(H,2*n)/spin(E,n)**2
            assert new==even_law(H)
            if len(E)==3:
                assert merged(H,new)==merge_direct(H,2*n)
        print('Checked',1<<len(E),'signatures, all',1<<(2*len(E)),'characters each.')


def counterexample():
    E = [(0,1,Q(1,2))]*3
    Z = spin(E,2)
    F = 6
    r = spin(E,2,F)/Z
    S = merged(E,even_law(E))
    P,new = solve(E,2,S,F)
    assert P==(1+r*r)/2 and P==Q(29,49)
    print('Base r =',r,'P =',P)
    for volt in [(0,1,1),(0,1,-1)]:
        H = lift(E,2,volt)
        g = sum(1<<(i+3*(d>0)) for i,d in enumerate(volt) if d)
        r2 = spin(H,4,g)/spin(H,4)
        ell = (r-P*r2)/2
        assert r2==sum(w*(-1)**dot(g,a) for a,w in new.items())
        assert ell==(Q(6,49) if volt[-1]==-1 else 0)
        P2 = spin(lift(E,2,volt,4),8)/spin(H,4)**2
        print('voltages',volt,'ell =',ell,'r2 =',r2,'P2 =',P2)


def matmul(A,B):
    return [[sum(a*b for a,b in zip(x,y)) for y in zip(*B)] for x in A]


def spectrum_check(name,q,E,l):
    # Scaled nonsymmetric row transfer, similar to the symmetric transfer.
    # All tanh K = 1/3, spin factor proportional to 2 (equal) or 1 (unequal).
    N = 1<<q
    W = [[1<<(q-(x^y).bit_count()+sum(((x>>i)^(x>>j))&1==0 for i,j in E))
          for y in range(N)] for x in range(N)]
    T = W
    for _ in range(l-1):
        T = matmul(T,W)
    U = matmul(T,T)
    a,b = [sum(A[i][i] for i in range(N)) for A in (T,U)]
    c,d = [sum(A[i][N-1-i] for i in range(N)) for A in (T,U)]
    defect = Q(a*c-d,2*a*a)
    assert defect>=0
    assert (defect==0)==(name=='path')
    print(name,'width',q,'L',l,'ell =',defect)


if __name__=='__main__':
    test_recursion()
    counterexample()
    for L in (3,4):
        spectrum_check('path',4,[(0,1),(1,2),(2,3)],L)
        spectrum_check('cycle',4,[(0,1),(1,2),(2,3),(3,0)],L)
        spectrum_check('claw',4,[(0,1),(0,2),(0,3)],L)
        spectrum_check('2x3 grid',6,[(0,1),(1,2),(3,4),(4,5),(0,3),(1,4),(2,5)],L)

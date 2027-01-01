# /// script
# dependencies = ["sympy>=1.13,<1.16"]
# ///
"""Exact contour check for the cubic single-band log sum.

Run with uv run cycle.py. The contour calculation itself uses no transfer
eigensolver and no assumed solution for a ring or a square lattice.
"""
from collections import Counter
from itertools import product
from math import prod, comb
from sympy import Rational, Symbol, cancel, diff, factor

r, z = Symbol('r'), Symbol('z')

def traces(size):
    # In Walsh basis, sum over all ordered nonempty blocks of distinct
    # edges. A block multiplies by a monomial, so acts by symmetric difference.
    edge = [(1<<i)^(1<<((i+1)%size)) for i in range(size)]
    weights = Counter()
    for m in range(1,size+1):
        for seq in product(range(m),repeat=size):
            if len(set(seq))!=m:
                continue
            delta=[0]*m
            for i,b in enumerate(seq):
                delta[b]^=edge[i]
            for initial in range(1<<size):
                state=initial
                ranks=[]
                for step in delta:
                    ranks.append(state.bit_count())
                    state^=step
                assert state == initial
                weights[tuple(sorted(ranks))]+=Rational(1,m)
    return weights

def residue_term(ranks, k):
    power=ranks.count(k)
    if power==0:
        return 0
    # Coefficient of (z-r^k)^(-1) of z^(-1) * prod_i r^j_i/(z-r^j_i).
    rem = r**sum(ranks)/(z*prod(z-r**j for j in ranks if j!=k))
    return diff(rem,z,power-1).subs(z,r**k)/prod(range(1,power))

def cycle_coeff(size):
    weights=traces(size)
    s=[factor(sum(v*residue_term(t,k) for t,v in weights.items())) for k in (0,1)]
    h=sum(comb(size-1,j)**2*r**(2*j) for j in range(size))/(1-r**2)**(size-1)
    defect=factor(s[0]*(1-Rational(size,2))+s[1]/2)
    print(f'C{size}: {len(weights)} distinct rank patterns')
    print(f'  ground log: {s[0]}')
    print(f'  band log sum (before dividing by ground): {s[1]}')
    print(f'  defect: {defect}')
    assert cancel(s[0]-h)==0
    assert cancel(s[1]+(size-2)*h)==0
    assert cancel(defect+(size-2)*h)==0
    assert defect.subs(r,0)==-(size-2)
    return defect

if __name__=='__main__':
    for size in (3,4,5,6):
        cycle_coeff(size)

"""Exact check of the two-replica witness identity on two adjacent squares."""
from itertools import product
from collections import defaultdict
from fractions import Fraction
from math import prod

# Inhomogeneous rational weights q_e = exp(2 J_e), 6 vertices and 7 edges.
V = range(6)
E = [(0,1), (1,2), (3,4), (4,5), (0,3), (1,4), (2,5)]
q = [Fraction(i+10,8) for i in range(7)]
pairs = [(x,y) for x in V for y in V if x<y]
Z = 0
first, second = defaultdict(int), defaultdict(int)
for spin in product([-1,1],repeat=6):
    w = prod(q[i] for i,(x,y) in enumerate(E) if spin[x]==spin[y])
    Z += w
    for a in pairs:
        v = spin[a[0]] * spin[a[1]]
        first[a] += w*v
        for e in E:
            second[a,e] += w*v*spin[e[0]]*spin[e[1]]

Z2 = 0
weights = defaultdict(int)
for d in product([-1,1],repeat=6):
    same = [i for i,(x,y) in enumerate(E) if d[x]==d[y]]
    base = prod(q[i] for i in range(7) if i not in same)
    for bits in product([0,1],repeat=len(same)):
        comp = list(V)
        w = base
        for i,b in zip(same,bits):
            if not b:
                continue
            w *= q[i]**2 - 1
            u,v = [comp[x] for x in E[i]]
            comp = [v if c==u else c for c in comp]
        w *= 2**len(set(comp))
        Z2 += w
        for a in pairs:
            x,y = a
            if d[x]==d[y]:
                continue
            for e in E:
                i,j = e
                if {comp[x],comp[y]}=={comp[i],comp[j]}:
                    weights[a,e] += w
assert Z2 == Z**2
for a in pairs:
    for e in E:
        assert 2*weights[a,e] == second[a,e]*Z-first[a]*first[e]
print("Passed all",len(pairs)*len(E),"exact covariance comparisons.")

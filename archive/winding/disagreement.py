"""Exhaust the two-replica bond representation of cover ratios with arbitrary site fields.
All q and b are exact rational relative weights exp(-2J) and exp(-2h).
"""
from fractions import Fraction as Q
from itertools import product
from math import prod
from functools import lru_cache


def test(name, n, edges, b):
    spins = range(1 << n)
    signs = range(1 << len(edges))

    def bondmask(s):
        return sum((((s>>u)^(s>>v))&1)<<j for j,(u,v,q) in enumerate(edges))
    cuts = {bondmask(s) for s in spins}
    def weight(s):
        mask = bondmask(s)
        return (prod(x for i,x in enumerate(b) if s>>i&1) *
                prod(q for i,(_,_,q) in enumerate(edges) if mask>>i&1))
    w = [weight(s) for s in spins]
    Z2 = sum(w)**2
    def lifted(s,t,f):
        a = prod(x**(((s>>i)&1)+((t>>i)&1)) for i,x in enumerate(b))
        for j,(u,v,q) in enumerate(edges):
            v1,v2 = (t,s) if f>>j&1 else (s,t)
            a *= q**((((s>>u)^(v1>>v))&1)+(((t>>u)^(v2>>v))&1))
        return a

    @lru_cache(None)
    def bonds(eligible):
        result = {}
        active = eligible
        while True:
            result[active] = prod((1-q*q if active>>i&1 else q*q)
                for i,(_,_,q) in enumerate(edges) if eligible>>i&1)
            if not active: break
            active = (active-1)&eligible
        assert sum(result.values()) == 1
        return result

    # Average conditional cluster draws over independent pairs of configurations.
    per_agree = [Q(0)]*(1<<n)
    joint = {}
    for s,t in product(spins,repeat=2):
        D = s^t
        A = ((1<<n)-1)^D
        eligible = sum(1<<j for j,(u,v,_) in enumerate(edges)
                    if D>>u&1 and D>>v&1 and not ((s>>u)^(s>>v))&1)
        per_agree[A] += w[s]*w[t]
        for active,p in bonds(eligible).items():
            key = A,active
            joint[key] = joint.get(key,0)+p*w[s]*w[t]
    assert sum(joint.values()) == Z2
    for i,j in product(spins,repeat=2):
        assert per_agree[i]*per_agree[j] <= per_agree[i&j]*per_agree[i|j]

    ratios = []
    for f in signs:
        # Consistency means the edge signature is a cut on the active subgraph.
        ok = {mask for mask in signs if any((f^cut)&mask == 0 for cut in cuts)}
        a = [Q(0)]*(1<<n)
        for (A,mask),wt in joint.items():
            if mask in ok: a[A]+=wt
        r = [p/v for p,v in zip(a,per_agree)]
        for A in spins:
            for i in range(n):
                assert r[A] <= r[A|(1<<i)]
        actual = [Q(0)]*(1<<n)
        for s,t in product(spins,repeat=2):
            actual[((1<<n)-1)^(s^t)] += lifted(s,t,f)
        assert a==actual
        ratios.append(sum(a)/Z2)
    print(name, len(ratios), 'signatures. Minimum cover ratio', min(ratios))
    return ratios


if __name__ == '__main__':
    E = [(0,1,Q(1,2)), (1,2,Q(3,5)), (2,0,Q(5,7)), (0,3,Q(1,4)), (1,3,Q(2,3)), (2,3,Q(1,3))]
    p = test('K4, zero field',4,E,[Q(1)]*4)
    q = test('K4, nonuniform fields',4,E,[Q(1),Q(3,4),Q(2,3),Q(1,2)])
    assert all(i<=j for i,j in zip(p,q))
    test('Loop and parallel bonds',3,[(0,0,Q(1,3)),(0,1,Q(3,5)),(1,0,Q(1,4)),(1,2,Q(2,3))],
         [Q(1,2),Q(1),Q(1,4)])
    print('All exact overlap weights, conditional monotonicity and lattice conditions passed.')

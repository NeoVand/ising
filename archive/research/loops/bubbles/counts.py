"""Exact checks of abstract-cycle symmetry factors via perfect matchings."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import factorial

def complete(edges,free):
    if not free:
        yield edges
        return
    a=free[0]
    for i,b in enumerate(free[1:],1):
        if a//2 != b//2:
            yield from complete(edges+[(a,b)],free[1:i]+free[i+1:])

def components(r,edges):
    parts=[{a} for a in range(r)]
    for a,b in edges:
        i=next(k for k,S in enumerate(parts) if a//2 in S)
        j=next(k for k,S in enumerate(parts) if b//2 in S)
        if i!=j:
            parts[i].update(parts[j])
            parts.pop(j)
    return parts

def count(r):
    # Pairs are (0,1), (2,3), ... . Each endpoint has one external leg.
    endpoints=tuple(range(2*r))
    even=sum(len(components(r,edges))==1 for edges in complete([],endpoints))
    odd=Counter()
    for join in combinations(endpoints,4):
        # The unpaired vertex has simple edges to these four endpoints.
        free=tuple(i for i in endpoints if i not in join)
        for edges in complete([],free):
            parts=components(r,edges)
            if all(any(x//2 in p for x in join) for p in parts):
                assert len(parts)==2
                odd[tuple(sorted(map(len,parts)))]+=1
    # For fixed ordered labels the number of pairings, divided by (2r)!,
    # is 1/(2^r r!). In odd size the unpaired label cancels the factor 2r+1.
    denominator=2**r*factorial(r)
    assert Fraction(even,denominator)==Fraction(1,2*r)
    target=Counter(tuple(sorted((j,r-j))) for j in range(1,r))
    assert set(odd)==set(target)
    for key,m in target.items():
        assert Fraction(odd[key],denominator)==Fraction(m,8)
    print('r =',r,'even',even,'odd',dict(sorted(odd.items())))

if __name__=='__main__':
    for r in range(2,7):
        count(r)

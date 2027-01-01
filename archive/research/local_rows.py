"""Generate cubic Ising polynomials without the reference table. Python 3.9+.

Represent a polynomial by {(i,j): coefficient of u^i v^j}, with u=t*y^3, v=1/y.
The recursion telescopes changes in one local field at a time. It is related
to the walk recursion used by Li et al. This is a separate implementation.
"""
from functools import lru_cache
from math import comb, floor, ceil
from fractions import Fraction as F
from check_coefficients import DATA, read_rows


@lru_cache(None)
def neighbours(point):
    x,y,z = point
    return ((x-1,y,z),(x+1,y,z),(x,y-1,z),(x,y+1,z),(x,y,z-1),(x,y,z+1))


def multiply(f,g,order):
    out = {}
    for (a,b),c in f.items():
        for (i,j),v in g.items():
            if i+a <= order:
                key = i+a,j+b
                out[key] = out.get(key,0)+c*v
    return {k:v for k,v in out.items() if v}


@lru_cache(None)
def second_order(b, adjacent):
    # R=u*v^b * (1 + u*(v-1)*sum_w v^b_w + O(u^2)), p=R-R^2+...
    p = {(1,b):1,(2,2*b):-1}
    for j in adjacent:
        for k,c in ((b+j+1,1),(b+j,-1)):
            p[2,k] = p.get((2,k),0)+c
    return {k:v for k,v in p.items() if v}


def marginal(root, forbidden, field, order):
    """Minus probability with forbidden vertices deleted, vertex weights u*v^field."""
    b = field.get(root,0)
    if order == 1:
        return {(1,b):1}
    children = [w for w in neighbours(root) if w not in forbidden]
    if order == 2:
        return second_order(b,tuple(sorted(field.get(w,0) for w in children)))
    removed = forbidden | {root}
    shifts = field.copy()
    odds = {(1,b):1}
    for w in children:
        # With root removed, activating edge root-w multiplies the partition
        # polynomial by 1+(v-1)*Pr(w minus) under the current weights.
        p = marginal(w,removed,shifts,order-1)
        factor = {(0,0):1}
        for (i,j),c in p.items():
            factor[i,j] = factor.get((i,j),0)-c
            factor[i,j+1] = factor.get((i,j+1),0)+c
        odds = multiply(odds,factor,order)
        shifts[w] = shifts.get(w,0)+1
    # Divide by 1+odds using the finite geometric series at this order.
    result = {}
    power = {(0,0):1}
    for k in range(1,order+1):
        power = multiply(power,odds,order)
        for term,c in power.items():
            result[term] = result.get(term,0)+(-1)**(k+1)*c
    return {term:c for term,c in result.items() if c}


def generate(order):
    """Exact local G_k, then the integer rows in the basis of Eq. (1.5)."""
    p = marginal((0,0,0),set(),{},order)
    g = {j:[0]*(3*j+1) for j in range(1,order+1)}
    for (i,j),c in p.items():
        assert 0 <= j <= 3*i
        g[i][3*i-j] -= c
    rows = {}
    for k in range(1,order+1):
        poly = [comb(2*k,k)//2]+[0]*(3*k)
        for i in range(1,k+1):
            for j,c in enumerate(g[i]):
                poly[j] += comb(2*k,k+i)*c
        for _ in range(k):
            # Exact division by (1-y).
            for j in range(1,len(poly)):
                poly[j] += poly[j-1]
            remainder = poly.pop()
            assert remainder == 0
        rows[k] = poly
    return rows


if __name__ == "__main__":
    from pressure import moments, rational_certificate, log_one_plus
    rows = generate(11)
    # K=log(2)/4, h=log(2). The aligned term equals (7/4) log(2).
    # Compute the certificate before reading any reference coefficients.
    g = moments(rows,F(1,2))
    lo,hi = rational_certificate(g,12,F(1,4))
    a,b = log_one_plus(1)
    bounds = floor((lo+7*a/4)*10**18), ceil((hi+7*b/4)*10**18)
    print("Outward pressure bounds in units of 1e-18:", *bounds)
    assert bounds == (1247035614338233775,1247035624272340647)
    if not DATA.exists():
        print("Reference CSV unavailable, skipping coefficient comparison.")
        raise SystemExit
    ref = read_rows(DATA)
    for n,row in rows.items():
        if row != ref[n]:
            raise ValueError(f"Row {n} differs: {row} versus {ref[n]}")
        print(f"Verified row {n}:",*row)
    print("Exact symbolic matches:",sum(len(row) for row in rows.values()),"integers.")

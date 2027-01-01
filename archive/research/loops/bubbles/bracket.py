# /// script
# dependencies = ["numpy>=1.26"]
# ///
"""Exact integer enclosure of the alternating-polygon instability.
NumPy is used only for bounded signed integer arrays. Python integers and
fractions handle the sums of cubes, errors and all comparison tests.
"""
from fractions import Fraction as F
import numpy as np

q = 100000
scale = 10**12
radius = 36
steps = 450

def enclose(p):
    x = F(p,q)
    total = 1/(1-6*x)
    # Every entry is <= scale * total by monotone comparison with the
    # unrestricted walk sum. Check the worst possible intermediate product.
    assert 0 < x < F(1,6) and 6*p*scale*total < 2**63-1
    u = np.zeros((radius+1,)*3,dtype=np.int64)
    for _ in range(steps):
        v = np.zeros_like(u)
        for axis in range(3):
            a,b = u.swapaxes(0,axis),v.swapaxes(0,axis)
            b[:-1] += a[1:]
            b[1:] += a[:-1]
            b[0] += a[1]  # negative neighbor reflected at coordinate zero
        u = (v*p)//q
        u[0,0,0] += scale
    mass = cube = 0
    for (i,j,k),val in np.ndenumerate(u):
        wt = 2**((i!=0)+(j!=0)+(k!=0))
        mass += wt*int(val)
        if i or j or k: cube += wt*int(val)**3
    deficit = total - F(mass,scale)
    assert deficit >= 0
    blo = F(int(u[0,0,0]),scale)
    bhi = blo+deficit
    # Max unrestricted resolvent entry is b by splitting at the first visit.
    hlo = F(cube,scale**3)
    hhi = hlo + 3*bhi**2*deficit
    lo = F(2,3)*hlo/bhi**3*(total/bhi-1)
    hi = F(2,3)*hhi/blo**3*(total/blo-1)
    print('x',x,'mass deficit',float(deficit),'symbol lower, upper',float(lo),float(hi),
          'K lower, upper',float(x*blo),float(x*bhi))
    return lo,hi,x*blo,x*bhi

if __name__ == '__main__':
    left,right = enclose(15779),enclose(15781)
    assert left[1] < 1 < right[0]
    assert left[2] > F(2043,10000) and right[3] < F(2045,10000)
    # tanh K <= K - K^3/3 + 2 K^5/15 at these K by integrating
    # tanh' = 1 - tanh^2 and using tanh t >= t-t^3/3 >= 0.
    k = F(2045,10000)
    assert 121*(k-k**3/3+2*k**5/15)**3 < 1
    print('Exact assertions passed: 0.15779 < x0 < 0.15781 and 0.2043 < K0 < 0.2045 < Kc')

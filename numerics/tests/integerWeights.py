"""Lower and upper 63-bit bounds on exp(-j/100) via integer arithmetic."""
from fractions import Fraction as Q
from math import factorial,ceil,floor

d = factorial(100) * 100**100
for j in range(1501):
    s = a = 1
    for k in range(100,0,-1):
        a *= 100*k
        s = j*s + a
    assert a == d
    lo,hi = Q(s,d), Q(s,d)+Q(2*j**101,d*10100)
    l,u=floor(2**63/hi),ceil(2**63/lo)
    assert 0 < l <= u <= 2**63
    print(l,u)

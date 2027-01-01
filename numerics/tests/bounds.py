"""Outward intervals for the positive-trace calculation."""
from fractions import Fraction as Q
import math
import csv
from pathlib import Path

HERE = Path(__file__).resolve().parent
S = 10**96


class I:
    def __init__(self, lo, hi=None):
        self.l = lo
        self.u = hi if hi is not None else lo
        assert isinstance(self.l, int) and isinstance(self.u, int) and self.l <= self.u

    def __add__(self, x):
        a = num(x)
        return I(self.l+a.l, self.u+a.u)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.u,-self.l)

    def __sub__(self, x):
        return self + (-num(x))

    def __rsub__(self,x):
        return num(x)+(-self)

    def __mul__(self,x):
        a = num(x)
        p = [i*j for i in (self.l,self.u) for j in (a.l,a.u)]
        return I(min(p)//S, -(-max(p)//S))

    __rmul__ = __mul__

    def inv(self):
        assert self.l>0
        return I(S*S//self.u, -(-S*S//self.l))

    def __truediv__(self,x):
        return self*num(x).inv()

    def __rtruediv__(self,x):
        return num(x)*self.inv()

    def __pow__(self,n):
        assert n>=0 and isinstance(n,int)
        r=num(1)
        for _ in range(n):
            r=r*self
        return r

    def sqrt(self):
        assert self.l>=0
        return I(math.isqrt(self.l*S),math.isqrt(self.u*S)+1)

    def ln(self):
        # log x = 2 atanh((x-1)/(x+1)), powers through degree 199.
        t=(self-1)/(self+1)
        assert max(abs(t.l),abs(t.u)) <= S//2
        a=t*t
        r=num(0)
        for j in range(199,0,-2):
            r=r*a+num(Q(1,j))
        err=num(Q(3,2**201)).u
        return 2*r*t + I(-err,err)

    def mid(self):
        return (self.l+self.u)/(2*S)

    def ends(self):
        return (self.l/S,self.u/S)

    def width(self):
        return (self.u-self.l)/S


def num(x):
    if isinstance(x,I):
        return x
    q=Q(x)*S
    return I(math.floor(q),math.ceil(q))


def exact_interval(r,depth):
    lo=int(r['L'+str(depth)],16)
    hi=int(r['H'+str(depth)],16)
    assert 0 < lo <= hi <= 2**126
    return I(num(Q(lo,2**103)).l,num(Q(hi,2**103)).u)


def data(file="integer.csv"):
    parts={}
    with (HERE/file).open() as f:
        for r in csv.DictReader(f):
            parts.setdefault((r['K'],r['h'],int(r['n'])),[]).append(r)
    return parts



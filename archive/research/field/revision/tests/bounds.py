"""Outward fixed-point calculations for the field series and positive traces.

Uses only Python integer arithmetic for interval endpoints. Input binary64
trace values are loaded as exact dyadic rationals. See README.md.
"""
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


def small_exp(x):
    # exp(-x) in the positive-field series.
    assert 0<=x<=2
    a=num(1)
    for k in range(160,0,-1):
        a=1-a*x/k
    err=num(Q(2**161, math.factorial(161))).u
    return a+I(-err,err)


def pressure(K,h):
    # Undo the change of variables in the polynomial series of Li et al.
    # R=(1-y)z/(1+z)^2. Expand in z before evaluating at z=exp(-2h).
    K,h=Q(K),Q(h)
    z,y=small_exp(2*h),small_exp(4*K)
    B={}
    with (HERE/'coefficients.csv').open() as file:
        for row in csv.DictReader(file):
            v=(int(row['n']),int(row['k']))
            assert v not in B
            B[v]=int(row['b_nk'])
    assert len(B)==1224
    terms=[]
    for r in range(1,35):
        poly=num(0)
        for k in range(2*r,-1,-1):
            poly=poly*y+B[r,k]
        terms.append((1-y)**r*poly/r)
    p=num(3*K+h)
    for j in range(1,35):
        g=num((-1)**j)+j*sum((-1)**(j-r)*math.comb(j+r-1,j-r)*terms[r-1]
                              for r in range(1,j+1))
        assert max(abs(g.l),abs(g.u)) <= S
        if j in (1,2):
            e=g-(-y**3 if j==1 else 7*y**6-6*y**5)
            assert e.l<=0<=e.u
        p=p-z**j*g/j
    tail=z**35/(35*(1-z))
    assert p.width()<1e-55
    return p,tail


def trace(r,depth):
    # Each monomial acquires at most 3A+5 relative errors per step
    # (including weight rounding), plus 8+1+10 at final summation.
    n=int(r['n'])
    val=Q(float.fromhex(r[('Z' if depth==1 else f'Z{depth}')+'n']))
    count=depth*n*(3*n*n+5)+19
    # (1-e)^count >= 1-count*e; (1+e)^count <= 1/(1-count*e)
    loss=Q(count*101,100*2**53)
    return I(num(val*(1-loss)).l,num(val/(1-loss)).u)


def exact_interval(r,depth):
    lo=int(r['L'+str(depth)],16)
    hi=int(r['H'+str(depth)],16)
    assert 0 < lo <= hi <= 2**126
    return I(num(Q(lo,2**103)).l,num(Q(hi,2**103)).u)


def full(rows):
    n=int(rows[0]['n'])
    K,h=Q(rows[0]['K']),Q(rows[0]['h'])
    assert n in (3,4) and len(rows)==n*n
    integer='L1' in rows[0]
    if integer:
        l0=Q(4)
        get=exact_interval
    else:
        assert {r['scale'] for r in rows}=={rows[0]['scale']}
        l0=Q(float.fromhex(rows[0]['scale']))
        get=trace
    assert 1 < l0 < 6
    offset=num(3*K+h)+(num(l0/2).ln()+num(2).ln())/(n*n)
    assert {int(r['orbits']) for r in rows}=={26 if n==3 else 805}
    Z={j:{(int(r['x']),int(r['y'])):get(r,j) for r in rows} for j in (1,2,4)}
    assert len(Z[1]) == n*n
    # Rescale all depths by an exact power of two so the normalized
    # zero-sector root entering the logarithm is near 1.
    if integer:
        gain=0
        while Z[1][0,0].u*2**gain<S:
            gain+=1
        Z={j:{w:v*2**(j*gain) for w,v in block.items()} for j,block in Z.items()}
        offset=offset-gain*num(2).ln()/n**3
    C=[1,Q(-1,2),Q(-1,2)] if n==3 else [1,0,-1,0]
    T={(j,a,b):sum(v*C[(a*x+b*y)%n] for (x,y),v in Z[j].items())/(n*n)
       for j in Z for a,b in Z[j]}
    # Three-length interval. The matrix scale cancels except in the offset.
    ell=(T[4,0,0]/T[2,0,0]).sqrt()
    u=T[4,0,0].sqrt().sqrt()
    # Apply the two-moment bound to the uncentered zero sector.
    A,B=T[2,0,0],T[4,0,0]
    disc0=2*B-A**2
    assert disc0.l > 0
    closed=((A+disc0.sqrt())/2).sqrt()
    ell=I(max(ell.l,closed.l),max(ell.u,closed.u))
    bm,bp=num(0),num(0)
    for a,b in Z[1]:
        delta=int((a,b)==(0,0))
        s=T[1,a,b]/ell-delta
        low=T[2,a,b]/(u*u)-delta
        high=T[2,a,b]/(ell*ell)-delta
        assert s.l>0 and low.l>0 and high.l>0
        # For a = rho^n the rest contributes at most (s-a)^2.
        disc=2*low-s**2
        assert disc.l>0
        bm=bm+(s+disc.sqrt())/2
        bp=bp+high.sqrt()  # omitting min with s only loosens this bound
    band=offset+I((ell.ln()-2*bp).l,(u.ln()-2*bm).u)/n**3
    pn=offset+Z[1][0,0].ln()/n**3
    cyl=offset+I(ell.ln().l,u.ln().u)/n**3
    shifts={w:1-Z[2][2*w[0]%n,2*w[1]%n]/Z[1][w]**2 for w in Z[1]}
    return pn,cyl,band,shifts


def data(file="traces.csv"):
    parts={}
    with (HERE/file).open() as f:
        for r in csv.DictReader(f):
            parts.setdefault((r['K'],r['h'],int(r['n'])),[]).append(r)
    return parts


if __name__=='__main__':
    for (K,h,n),rows in data().items():
        p,tail=pressure(K,h)
        pn,cyl,band,shifts=full(rows)
        print(K,h,n,p.mid(),tail.mid(),(pn-p).ends(),(cyl-p).ends(),(band-p).ends(),
              'shift maximum width',max(v.width() for v in shifts.values()))


"""One cubic or rectangular box pressure certificate. Python 3 stdlib only."""
from fractions import Fraction as F
from math import prod
from pathlib import Path
from decimal import Decimal as D, getcontext
from runpy import run_path
getcontext().prec=50
twists=Path(__file__).resolve().parents[1]/'twists'
trace=run_path(str(twists/'check.py'))['trace']
def g(x): return 1+2*x*x/(1-2*x)
def costs(l,h):
    """Upper bounds on single round constants for l <= q <= h. Each row
    is the componentwise bound on (x_i/q) after 0,1,2,3 doublings."""
    a=h/(1-2*h)
    b=2*(1-l)*g(h)
    c=2*a*g(b*h)
    # F(F(q))/q <= b * 2 * (1-F(l)) * g(b*h)
    d=2*b*(1-2*l*(1-l)*g(l))*g(b*h)
    e=2*c*g(d*h)
    assert e < 1
    rows=[[F(1)]*3,[a,b,b],[c,c,d],[e,e,e]]
    lo=hi=F(0)
    for i,(u,v) in enumerate(zip(rows,rows[1:])):
        assert max(u)*h<F(1,2)
        s=prod(1-h*x for x in u)**2
        t=max(s-2*(h*u[i])**2,(1-2*h*u[i])*prod(1-h*x for x in v))
        lo+=u[i]**2*(1/s+1/t)/2**(i+1)
        hi+=sum(x*x for j,x in enumerate(u) if j!=i)*(1-h*u[i])**2/(s*2**(i+1))
    return lo,hi,e**2/8
def verify():
    C=[F(0)]*2
    prior=[]
    for j in range(500):
        lo,hi,decay=costs(F(j,5000),F(j+1,5000))
        m=j-1
        while m>=0 and m*m>=8*decay*(j+1)**2:
            m-=1
        if m>=0 and (m+1)**2>=8*decay*(j+1)**2:
            C=[max(c,x+decay*t) for c,x,t in zip(C,(lo,hi),prior[m])]
        else:
            C=[max(c,x/(1-decay)) for c,x in zip(C,(lo,hi))]
        prior.append(C)
        if j in (4,49,99,249,499):
            print('q <= %.3f, lower %.8f, upper %.8f, radius %.8f'%((j+1)/5000,*C,sum(C)/2))
    assert C[0]<F(50,3) and C[1]<F(10,3)
    return C
if __name__=='__main__':verify()

def test_boxes():
    refs={}
    for line in (twists/'benchmark.txt').read_text().splitlines():
        a,b,q,A,lo,hi,*_=line.split()
        refs[int(a),int(b)]=(D(lo),D(hi))
    def dec(x): return D(x.numerator)/x.denominator
    print('a b q L radius lower upper ref_minus_L_scaled')
    for a,b in [(101,99),(21,19),(6,5),(11,9),(5,4),(4,3),(7,5),(10,7)]:
        z={}
        for i,j in [(0,0),(0,1),(1,1)]:
            for k,u in enumerate(trace(a,b,3,i,j,[3])[3]):
                assert z.setdefault(i+j+k,u)==u
        q=F(z[0]-z[1],2*z[0])
        L=(D((z[0]+3*z[1]+3*z[2]+z[3]))/8).ln()/27-3*D(a*b).ln()/2
        delta=dec(q)**2/27
        assert 0<q<=F(1,10)
        lo,hi,d=costs(q,q)
        low=L-dec(lo+F(50,3)*d)*delta
        high=L+dec(hi+F(10,3)*d)*delta
        ref='-'
        if (a,b) in refs:
            l,u=refs[a,b]
            assert low<l and u<high
            ref='[%.6g,%.6g]'%((l-L)/delta,(u-L)/delta)
        print(a,b,'%.10g %.16f %.8g %.16f %.16f'%(q,L,(high-low)/2,low,high),ref)
if __name__=='__main__':test_boxes()

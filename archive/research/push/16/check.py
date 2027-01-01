# /// script
# dependencies = ["python-flint>=0.8"]
# ///
"""Arb enclosures for slope tests and the uniform strong-field crossover."""
from flint import arb,ctx
from itertools import product
from math import prod
ctx.prec=320
def orbits():
    seen=set()
    for s in range(512):
        if s in seen:continue
        orbit=set()
        for a,b,i,j,sw in product(range(3),range(3),[-1,1],[-1,1],[0,1]):
            dest=0
            for x,y in product(range(3),repeat=2):
                X,Y=(i*x+a)%3,(j*y+b)%3
                dest|=((s>>(3*x+y))&1)<<(3*X+Y if not sw else 3*Y+X)
            orbit.add(dest)
        assert not seen&orbit
        seen.update(orbit)
        yield s,len(orbit)
    assert len(seen)==512
def logs(a,b,d):
    # v=a/b, z=1/d. Both temperatures use a fresh transfer with no seam twists.
    edges=[(3*x+y,3*((x+i)%3)+(y+j)%3) for x,y in product(range(3),repeat=2)
           for i,j in [(1,0),(0,1)]]
    w=[]
    for s in range(512):
        count=sum(((s>>x)&(s>>y))&1 for x,y in edges)
        w.append(a**count*b**(18-count)*d**(9-s.bit_count()))
    norm=b**27*d**9
    traces=[0,0]
    for seed,size in orbits():
        p=[0]*512
        p[seed]=1
        for k in range(1,7):
            p=[x*y for x,y in zip(p,w)]
            for h in range(9):
                e=1<<h
                for t in range(512):
                    if not t&e:
                        x,y=p[t],p[t+e]
                        p[t],p[t+e]=b*(x+y),b*x+a*y
            if k in (3,6):
                traces[k//3-1]+=size*p[seed]
    return [(arb(t)/norm**k).log()/(9*k) for k,t in zip([3,6],traces)]
def finite(a,b,d):
    u=arb(a)/b-1
    z=arb(1)/d
    y=(1+u)**3*z
    p3,p6=logs(a,b,d)
    tail=6*y**5/(5*(1-y))
    # 3(p3-p6) differs from p3-P by at most tail
    m=3*(p3-p6)/(u*z)**3
    err=tail/(u*z)**3
    slope=((m-1)+arb(0,err))/(3*z)
    pred=4*u-2
    assert slope.contains(pred)
    print('v=%d/%d z=1/%d  normalized excess' % (a,b,d), (m+arb(0,err)).str(22),
          'slope',slope.str(15),'expected',pred.str(8))
def large(x):
    # x=2unz. Error divided by 3*l^n*exp(nzf(0))/(4*pi*uz*n^2)
    u=arb(1)/4; v=1+u; z=arb(1)/10**20
    n=2*x*10**20
    y=v**3*z; l=u*z; C=2*v**6
    r2=(C*z)**2/(1-C*z)
    r3=(C*z)**3/(1-C*z)
    eps=r2/l
    assert eps<arb(1)/4 and 2*n*n*y**3/(1-y)<arb(1)/2
    eta=(r3+2*r2*r2/l)/l+eps**2/(2*(1-eps))
    assert 8*u-2==0
    base=2*arb.pi()*x
    last=arb(x).bessel_i(0)*(-arb(x)).exp()
    bessel=base*last**2
    # Bound normalized aliasing, omitted trace, trace log error, fugacity error in logs
    nhi=arb(n); upper=l+r2
    logs=[
        (12*base).log()+x*(arb(1).cosh()-1)-nhi+nhi*eta,
        base.log()+(n-3)*r2.log()-2*nhi.log()-n*l.log(),
        base.log()+2*(n-3)*upper.log()-2*nhi.log()-n*l.log(),
        (base*2*n/((2*n-1)*(1-y))).log()+(2*n-1)*y.log()-n*l.log()]
    assert all(t<-300 for t in logs)
    err=bessel*((n*eta).exp()-1)+4*arb(-300).exp()
    test=bessel+arb(0,err)
    one=1+arb(1)/(4*x)
    two=one+arb(5)/(32*x*x)
    print('x',x,'enclosure',test.str(20),'error bound',err.str(4),
          'minus first correction', (test-one).str(13),
          'minus second correction', (test-two).str(13))
for a,b in [(5,4),(2,1)]:
    for d in (2**20,2**32):finite(a,b,d)
for x in (1,10,100,200,500):large(x)

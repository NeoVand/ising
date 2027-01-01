"""Exact spin sums and rational eight-twist certificate for a side-three cube.
Run python3 check.py. Decimal is used only for reporting.
"""
from fractions import Fraction as F
from decimal import Decimal, getcontext
from itertools import product
from functools import lru_cache
getcontext().prec=60

def dec(x):return Decimal(x.numerator)/x.denominator
def layer(n,u,v):
    return [(i*n+j,((i+1)%n)*n+j,u*(i==n-1)) for i in range(n) for j in range(n)]+[
        (i*n+j,i*n+(j+1)%n,v*(j==n-1)) for i in range(n) for j in range(n)]
def orbits(n,u,v):
    # Translations plus a gauge flip of the sites crossing a negative seam.
    D=1<<(n*n)
    seen=set()
    for s in range(D):
        if s in seen:continue
        orbit=set()
        for a,b in product(range(n),repeat=2):
            t=0
            for i,j in product(range(n),repeat=2):
                bit=((s>>(i*n+j))&1)^(u*(a+i>=n))^(v*(b+j>=n))
                t|=bit<<(((i+a)%n)*n+(j+b)%n)
            orbit.update((t,D-1-t))
        assert not seen&orbit
        seen.update(orbit)
        yield s,len(orbit)
    assert len(seen)==D
def trace(a,b,n,u,v,lengths):
    # Weights a for aligned and b for opposed (interchanged on a twisted bond).
    D=1<<(n*n)
    edges=layer(n,u,v)
    w=[]
    for s in range(D):
        k=sum(((s>>i)^(s>>j)^h)&1 for i,j,h in edges)
        w.append(a**(len(edges)-k)*b**k)
    vals={L:[0,0] for L in lengths}
    for s,count in orbits(n,u,v):
        f=[0]*D
        f[s]=1
        for l in range(1,max(lengths)+1):
            f=[x*y for x,y in zip(f,w)]
            for i in range(n*n):
                d=1<<i
                for j in range(D):
                    if not j&d:
                        x,y=f[j],f[j+d]
                        f[j],f[j+d]=a*x+b*y,a*y+b*x
            if l in vals:
                vals[l][0]+=count*f[s]
                vals[l][1]+=count*f[D-1-s]
    return vals


def verify(a,b):
    n=3
    zs={}
    for u,v in product([0,1],repeat=2):
        t=trace(a,b,n,u,v,[n,2*n])
        for w in (0,1):
            for l in [n,2*n]:
                zs[l,u,v,w]=t[l][w]
    z=[zs[n,0,0,0],zs[n,0,0,1],zs[n,0,1,1],zs[n,1,1,1]]
    for u,v,w in product([0,1],repeat=3):
        assert z[u+v+w]==zs[n,u,v,w]
    x=F(z[0]-z[1],2*z[0])
    B=(z[0]**2+z[1]**2)//2-zs[2*n,0,0,0]
    assert 0<=2*B<=(z[0]-z[1])**2
    for u,v in product([0,1],repeat=2):
        i=u+v
        b2=z[i]**2+z[i+1]**2-2*zs[2*n,u,v,0]
        assert 0<=b2<=2*B
        for s in [0,1]:
            assert abs(zs[2*n,u,v,s]-z[i]*z[i+1])<=4*x*x*z[0]**2
    Z=zs[2*n,0,0,0]
    assert F(Z-zs[2*n,0,0,1],2*Z)<=x*x/(1-2*x)
    assert F(Z-zs[2*n,0,1,0],2*Z)<=2*x/(1-2*x)
    p=[Decimal(v).ln()/27-Decimal(a*b).ln()*3/2 for v in z]
    mean=(p[0]+3*p[1]+3*p[2]+p[3])/8
    print(a,b,'K %.9f q %.9g raw %.13f average %.13f'%(
         (Decimal(a)/b).ln()/2,dec(x),p[0],mean),end=' ')
    if x<=F(1,64):
        print('radius %.6g'%dec(100*x*x/27))
    else:print('test fails')
if __name__=='__main__':
    for a,b in [(101,99),(21,19),(11,9),(6,5),(3,2),(2,1)]:
        verify(a,b)


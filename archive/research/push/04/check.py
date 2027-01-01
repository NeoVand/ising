"""Check both directions of the strong-field comparison by rational inequalities."""
from math import comb
from fractions import Fraction as F

for v in (3,5):
    u=v-1
    z=F(1,10**140)
    C=2*v**6
    ell=u*z
    R2,R3=((C*z)**j/(1-C*z) for j in (2,3))
    eps=R3+2*R2**2/ell
    lo,hi=v*ell**2-eps,v*ell**2+eps
    assert C*z<1
    assert z<=F(u,200*(1+4*u)**14)
    assert max(R2,v*ell**2)<ell/4
    assert 2*eps<z*z*min(u*u,u**3)
    assert (ell+R2)**2<lo
    if v>4:
        upper=(2*ell+v*R2)**2
        assert lo>upper
        print("v",v,"e^-d* upper / pair lower",float(upper/lo),"< 1")
    else:
        k=16
        r=2*k+2
        tail=(C*z)**r*((r+2)/(1-C*z)+C*z/(1-C*z)**2)
        rho=(comb(2*k,k)*u**(2*k)*z**(2*k+1)-tail)/(z+R2)
        assert rho>hi**k
        print("v",v,"diagonal correlation lower / pair upper^k",float(rho/hi**k),"> 1, k =",k)
print("All rational inequalities passed.")


# /// script
# dependencies = ["mpmath==1.3.0"]
# ///
"""Independent small-ring check with the positive spin transfer, uv run numeric.py."""
from itertools import product
from math import comb
import mpmath as mp

mp.mp.dps = 70

def defect(n,t,r,cycle=True):
    J,L=mp.atanh(t),mp.atanh(r)
    spins=list(product([-1,1],repeat=n))
    energy=[sum(x[i]*x[(i+1)%n] for i in range(n if cycle else n-1)) for x in spins]
    T=mp.matrix(len(spins))
    for i,x in enumerate(spins):
        for j,y in enumerate(spins[:i+1]):
            T[i,j]=T[j,i]=mp.exp(J*(energy[i]+energy[j])/2 +
                                  L*sum(a*b for a,b in zip(x,y)))/(2*mp.cosh(L))**n
    ev=sorted(mp.eigsy(T,eigvals_only=True),reverse=True)
    assert ev[0]>ev[1] and ev[n]>ev[n+1] and ev[-1]>0
    return mp.log(ev[0])+sum(mp.log(z/(r*ev[0])) for z in ev[1:n+1])/2

def target(n,r):
    return -(n-2)*sum(comb(n-1,k)**2*r**(2*k)
                       for k in range(n))/(1-r**2)**(n-1)

for isotropic in (False,True):
    print("r=t" if isotropic else "r=1/4")
    print("n   t      D(C_n)/t^n      predicted leading coefficient     |difference|")
    for n in [3,4,5]:
        for p in [2,4,6]:
            t=mp.mpf(10)**(-p)
            r=t if isotropic else mp.mpf('0.25')
            c=defect(n,t,r)/t**n
            prediction=target(n,r)
            error=abs(c-prediction)
            print(n,f"1e-{p}", mp.nstr(c,16).ljust(23),mp.nstr(prediction,16).ljust(23),
                  mp.nstr(error,5))
            assert error < 200*t*t
            if n in (3,4):
                assert abs(defect(n,t,r,cycle=False)) < mp.mpf('1e-55')
print("Passed, including open P3 and P4 controls.")

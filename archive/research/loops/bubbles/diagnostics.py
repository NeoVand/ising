# /// script
# dependencies = ["numpy>=1.26"]
# ///
"""Periodic-grid diagnostics. Floating point, no rigorous enclosure."""
import numpy as np
from math import pi

def calc(n,x,full=False):
    p=2*pi*np.arange(n)/n
    lam=2*(1-np.cos(p))
    num=(1-6*x)+x*(lam[:,None,None]+lam[None,:,None]+lam[None,None,:])
    L=1/num
    b=L.mean()
    L/=b
    g=np.fft.ifftn(L).real
    g[0,0,0]=0.0
    root=2/3*(g**3).sum()*(L[0,0,0]-1)
    if not full: return root
    f=np.fft.fftn(g*g).real
    h=np.fft.fftn(g**3).real
    ghat=L-1
    term2=(f*f).mean()/12
    term3=-(f**3).mean()/6
    total=-np.log1p(f).mean()/2-(f*f).mean()/6
    lead4=((ghat*h)**2).mean()/9
    alternating=-(np.log1p(-2/3*ghat*h)+2/3*ghat*h).mean()/2 if root<1 else None
    return b,root,term2,term3,total,lead4,alternating

if __name__=='__main__':
    print('n      x_pole           K_pole          (finite-grid root of (2/3)*sum g^3*sum g = 1)')
    for n in [16,32,48,64,96]:
        lo,hi=.1,.1665
        for j in range(37):
            mid=.5*(lo+hi)
            if calc(n,mid)<1: lo=mid
            else: hi=mid
        b=calc(n,mid,True)[0]
        print(f'{n:2d}   {mid:.12f}   {b*mid:.12f}',flush=True)
    print('Grid n, mu, (2/3)*sum g^3*sum g, length2, length3, doubled sum, alternating length4, alternating sum')
    for n in [64,128]:
        for mu in [1.5,1.,.7,.5,.35,.25,.15,.1]:
            x=1/(6+mu*mu)
            b,*vals=calc(n,x,True)
            print(n,mu,*['%.8g'%z if z is not None else 'outside' for z in vals],flush=True)

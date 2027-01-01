# /// script
# dependencies = ["numpy>=1.26"]
# ///
"""Direct bulk link coefficients on periodic momentum grids.
No enumeration of spin assignments. Floating point only.
"""
import numpy as np
from collections import Counter
from itertools import product
from math import factorial

def diag(n,x):
    p=2*np.pi*np.arange(n)/n
    a=2*np.cos(p)
    W=1/(1-x*(a[:,None,None]+a[None,:,None]+a[None,None,:]))
    b=W.mean()
    g=np.fft.ifftn(W/b).real
    g[0,0,0]=0.
    t=[None]+[np.fft.fftn(g**k).real for k in range(1,5)]
    k4=0.
    orb=Counter(tuple(sorted(min(y,n-y) for y in z)) for z in product(range(n),repeat=3))
    for z,wt in orb.items():
        if not any(z): continue
        # The product need not be even around 0, so retain the full transform.
        v=np.fft.fftn(g*np.roll(g,z,axis=(0,1,2)))
        k4+=wt*(g[z]**2)*np.mean(np.abs(v)**2*t[2])
    D4=(g**4).sum()/12
    D6=(g**6).sum()*8/45-(t[2]**3).mean()/6
    D7=(t[3]**2*t[1]).mean()*8/9
    D8=(g**8).sum()*272**2/(2*factorial(8))
    D8-=(g**4).sum()**2*4*272/(2*24**2)
    D8-=(t[2]**2*t[4]).mean()*8/3
    D8+=(t[3]**2*t[1]**2).mean()/9+(t[2]**4).mean()/8+k4/2
    return b*x,D4,D6,D7,D8

if __name__=='__main__':
    print('Periodic momentum grid. Uncertified quadrature.')
    print('x    n    xb      D4      D6      D7      D8')
    for x in (0.10,0.159):
        for n in (2,8,16,24,32):
            terms=diag(n,x)
            print(x,n,*('%.10g'%t for t in terms),flush=True)

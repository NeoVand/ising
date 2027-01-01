# /// script
# dependencies = ["numpy>=2.0"]
# ///
"""Full symmetry subspace on a three by three layer, without fitting poles."""
from pathlib import Path
from planes import orbits,inside
import numpy as np
import csv
sz=np.array([o[0].bit_count() for o in orbits])
dep=np.array([inside(o[0]) for o in orbits])
root=np.sqrt([len(o) for o in orbits])
with Path(__file__).with_suffix('.csv').open('w') as file:
    out=csv.writer(file)
    out.writerow('f h z rho1 rho2 weight binding bindingratio weightratio residual residualratio'.split())
    for f in (1,2,3):
        y=1+f
        kernel=np.array([[sum(y**(row[0]&x).bit_count() for x in col) for col in orbits] for row in orbits])
        kernel=kernel*root[:,None]/root[None,:]
        assert np.allclose(kernel,kernel.T)
        for h in np.linspace(.65,4,68):
            z=np.exp(-2*h)/y**3
            g=np.sqrt(z**sz*y**dep)
            L=g[:,None]*kernel*g[None,:]
            eig,V=np.linalg.eigh(L)
            r1,r2=eig[-2]/eig[-1],eig[-3]/eig[-1]
            v=V[:,-1]
            spin=sz*v
            spin-=v*(spin@v)
            weight=(spin@V[:,-3])**2/(spin@spin)
            binding=np.log(r2/r1**2)
            x=binding/np.log(y)
            q=weight/(8*f**4*y*z**3)
            rem=np.linalg.norm(V[:,:-3].T@spin)**2/(spin@spin)
            remratio=rem/(8*f**4*(f+4)**2*z**5)
            if h==4:print(f,x,q,weight,rem,remratio)
            out.writerow([f,h,z,r1,r2,weight,binding,x,q,rem,remratio])

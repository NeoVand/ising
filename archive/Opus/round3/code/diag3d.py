"""Cubic model, transfer along e1+e3 (levels l=x1+x3, two per step) on an A x B section: i along (1,0,-1), y along e2.
G = W W^T; its lowest gap tends to d_* = xi(e1+e3) and U_diag gives p_F-P = (3/(4n^3)) U on the 2n x 2n section.
Compares d_* with the axial second gap of data/gaps3d.txt."""
import numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh
def low(A,B,K,h,k=6):
    N=A*B; s=np.arange(1<<N); x=(1-2*((s[:,None]>>np.arange(N))&1)).astype(np.int8); at=lambda i,y:(i%A)+A*(y%B)
    H=sum(K*x[:,at(i,y)]*x[:,at(i,y+1)].astype(float)+h*x[:,at(i,y)] for i in range(A) for y in range(B)); d=np.exp(H-H.max())
    t=1-2*((np.arange(1<<A)[:,None]>>np.arange(A))&1); R=np.exp(K*((t+np.roll(t,-1,1))@t.T)-2*K*A)   # R[X,Y]
    def ten(M,v):
        v=v.reshape((1<<A,)*B)
        for a in range(B): v=np.moveaxis(np.tensordot(M,v,axes=(1,a)),0,a)
        return v.ravel()
    r=np.sqrt(d)
    f=lambda v:r*ten(R,d*ten(R.T,r*np.ravel(v)))
    e=np.sort(eigsh(LinearOperator((1<<N,)*2,matvec=f,dtype=float),k=k,which='LA',tol=1e-11)[0])[::-1]; return -np.log(e[1:]/e[0])
K0=.221654626
print('K      h    section  d_* (lowest gap)   low-T leading 16K+4h-2ln2')
for K,h in [(K0,.25),(K0,.5),(K0,1.),(.5,.5),(.7,.5)]:
    for A,B in [(4,4),(5,3),(6,3)]:
        g=low(A,B,K,h); print(f'{K:.3f} {h:4}  {A}x{B}   {g[0]:.5f}    {16*K+4*h-2*np.log(2):.3f}',flush=True)

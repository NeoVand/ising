"""r -> 0 (zero axial coupling): the one-spin transfer band divided by r is the spin-correlation matrix of the transverse layer.
Hence in the bulk b(q;t,0) = sum_R C_2D(R) e^{iqR}, the momentum-dependent susceptibility sum of the square-lattice model."""
import numpy as np
s=np.arange(512);x=1-2*((s[:,None]>>np.arange(9))&1);at=lambda i,j:(i%3)*3+j%3
H=np.arctanh(.3)*sum(x[:,at(i,j)]*(x[:,at(i+1,j)]+x[:,at(i,j+1)]) for i in range(3) for j in range(3))
p=np.exp(H);p/=p.sum();C=np.sort(np.linalg.eigvalsh((x*p[:,None]).T@x))[::-1]
had=np.array([[(-1)**bin(a&b).count('1') for b in range(512)] for a in range(512)])/512**.5;sz=np.array([bin(i).count('1') for i in s])
for r in (1e-2,1e-3):
    q=np.sqrt(r)**sz; A=(had*np.exp(H))@had; T=q[:,None]*A*q[None,:]; blk=lambda k:np.linalg.eigvalsh(T[np.ix_(sz%2==k,sz%2==k)])[::-1]
    print(f'3x3 periodic layer, t=0.3, r={r}: max relative deviation of band/r from correlation-matrix eigenvalues {abs(blk(1)[:9]/blk(0)[0]/r/C-1).max():.2e}')

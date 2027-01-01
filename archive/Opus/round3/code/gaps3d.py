"""Cubic model, n x n periodic section (n=3,4): lowest and second gap over all momenta (Lanczos, multiplicities resolved by momentum),
exact E_n-Phat_n at n=3, and the leading low-temperature comparison  m2 = 12K+4h  versus  d_* = 16K+4h-2 log 2."""
import numpy as np, sys
from scipy.sparse.linalg import LinearOperator, eigsh
def setup(n,K,h):
    N=n*n; s=np.arange(1<<N); x=(1-2*((s[:,None]>>np.arange(N))&1)).astype(np.int8); at=lambda i,j:(i%n)*n+j%n
    H=np.zeros(1<<N)
    for i in range(n):
        for j in range(n): H+=K*x[:,at(i,j)]*(x[:,at(i+1,j)].astype(float)+x[:,at(i,j+1)])+h*x[:,at(i,j)]
    d=np.exp((H-H.max())/2); a,b=np.exp(0.),np.exp(-2*K)
    def T(v):
        v=(d*np.ravel(v)).reshape((2,)*N)
        for ax in range(N):
            u=np.moveaxis(v,ax,0); v=np.moveaxis(np.stack([a*u[0]+b*u[1],b*u[0]+a*u[1]]),0,ax)
        return d*v.ravel()
    perm=lambda di,dj: sum((((s>>at(i,j))&1)<<at(i+di,j+dj)) for i in range(n) for j in range(n))
    return N,T,perm
def bymom(n,T,perm,N):
    """two lowest gaps in each momentum sector"""
    P=[perm(0,0)]; s1,s2=perm(1,0),perm(0,1); g={}
    tr={(a,b):perm(a,b) for a in range(n) for b in range(n)}
    top=eigsh(LinearOperator((1<<N,)*2,matvec=T,dtype=float),k=1,which='LA')[0][0]
    for a in range(n//2+1):
        for b in range(a+1):
            ph={k:np.exp(2j*np.pi*(a*k[0]+b*k[1])/n) for k in tr}
            proj=lambda v:sum(ph[k]*v[tr[k]] for k in tr)/n**2
            def M(v): v=proj(np.ravel(v).astype(complex)); return proj(T(v.real)+1j*T(v.imag))
            e=np.sort(eigsh(LinearOperator((1<<N,)*2,matvec=M,dtype=complex),k=3,which='LA',tol=1e-9)[0])[::-1]/top
            e=e[1:] if a==b==0 else e; g[a,b]=-np.log(e[:2])
    return g
K0=.221654626
print('n  K      h     m_n     lowest 2nd gap (momentum)   2m_n    16K+4h-2ln2  12K+4h')
for n,K,h in [(3,K0,.25),(4,K0,.25),(3,K0,.5),(4,K0,.5),(3,K0,1.),(4,K0,1.),(3,.5,.5),(4,.5,.5),(3,.7,.5),(4,.7,.5)]:
    N,T,perm=setup(n,K,h); g=bymom(n,T,perm,N); k=min(g,key=lambda k:g[k][1])
    print(f'{n}  {K:.3f}  {h:4}  {g[0,0][0]:.4f}  {g[k][1]:.4f} {k}   {2*g[0,0][0]:.4f}   {16*K+4*h-2*np.log(2):.3f}  {12*K+4*h:.3f}',flush=True)

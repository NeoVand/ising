"""usage: diag3d_law.py AxB h...   3D check, nothing fitted: p_F(n)-P against (3/n) int d2q/(2pi)^2 e^{-n w_d(q)}, w_d = one-mode energy of the
face-diagonal transfer on an A x B section (energy per two levels), against exact p_F(3) from ../../round2/data/diag3.txt."""
import numpy as np, sys
from scipy.sparse.linalg import LinearOperator, eigsh
K=.221654626; A,B=map(int,sys.argv[1].split("x")); N=A*B; s=np.arange(1<<N); at=lambda i,y:(i%A)+A*(y%B)
x=(1-2*((s[:,None]>>np.arange(N))&1)).astype(np.int8); H1=sum(x[:,at(i,y)]*x[:,at(i,y+1)].astype(float) for i in range(A) for y in range(B)); H0=x.sum(1).astype(float)
t=1-2*((np.arange(1<<A)[:,None]>>np.arange(A))&1); R=np.exp(K*((t+np.roll(t,-1,1))@t.T)-2*K*A)
perm={(a,b):sum(((s>>at(i,y))&1)<<at(i+a,y+b) for i in range(A) for y in range(B)) for a in range(A) for b in range(B)}
def ten(M,v):
    v=v.reshape((1<<A,)*B)
    for a in range(B): v=np.moveaxis(np.tensordot(M,v,axes=(1,a)),0,a)
    return v.ravel()
pF={.25:5.8784e-06,.5:1.1827e-07,1.:1.6265e-10}   # p_F(3)-P34
for h in map(float,sys.argv[2:]):
    d=np.exp(K*H1+h*H0-(K*N+h*N)); r=np.sqrt(d); f=lambda v:r*ten(R,d*ten(R.T,r*v))
    top=eigsh(LinearOperator((1<<N,)*2,matvec=lambda v:f(np.ravel(v)),dtype=float),k=1,which='LA')[0][0]; w=np.zeros((A,B)); g2=9e9
    for a in range(A//2+1):
        for b in range(B//2+1):
            ph={k:np.exp(2j*np.pi*(a*k[0]/A+b*k[1]/B)) for k in perm}; pr=lambda v:sum(ph[k]*v[perm[k]] for k in perm)/N
            def M(v): v=pr(np.ravel(v).astype(complex)); return pr(f(v.real)+1j*f(v.imag))
            e=np.sort(eigsh(LinearOperator((1<<N,)*2,matvec=M,dtype=complex),k=3,which='LA',tol=1e-8)[0])[::-1]/top; e=e[1:] if a==b==0 else e
            for i in {a,-a%A}:
                for j in {b,-b%B}: w[i,j]=-np.log(e[0])
            g2=min(g2,-np.log(e[1]))
    c=np.fft.fft2(w).real/N; q=2*np.pi*np.arange(128)/128; har=lambda L:(np.arange(-(L//2),L//2+1),np.where((L%2==0)&(abs(np.arange(-(L//2),L//2+1))==L//2),.5,1.)); (ra,fa),(rb,fb)=har(A),har(B)
    W=np.cos(np.outer(q,ra))@((fa[:,None]*fb*c[np.ix_(ra%A,rb%B)])@np.cos(np.outer(q,rb)).T)
    im=np.exp(-3*W).mean(); D=fa[:,None]*fb*c[np.ix_(ra%A,rb%B)]; Hd=[-(ra**2)@D.sum(1),-(rb**2)@D.sum(0)]
    lead=3/(2*np.pi*9*np.sqrt(Hd[0]*Hd[1]))*np.exp(-3*W[0,0])
    print(f'section {A}x{B} h={h}: d_*={W[0,0]:.4f} lowest 2nd gap={g2:.4f}  exact p_F(3)-P={pF[h]:.4e}  integral={im:.4e}  exact/integral={pF[h]/im:.4f}  leading term alone={lead:.3e}',flush=True)

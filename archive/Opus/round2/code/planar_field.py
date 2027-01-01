"""Square-lattice Ising model IN A FIELD: exact transfer test of the diagonal cancellation (Theorem 2, 2D analogue).
p_S: periods (n,0),(0,n). p_R: (n,0),(0,2n). p_F: (2n,0),(n,n) = Tr(shift_n T^n) on a ring of 2n sites.
Phat=2p_R-p_S, avg=(p_F+Phat)/2. Bulk P from rings N by p_cyl(N)-(1/N)<e^{-N w(q)}>, checked across N.
usage: planar_field.py K h nmax"""
import sys, numpy as np
from scipy.linalg import eigvalsh
K,h,nmax=float(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3])
def ring(N):
    """all eigenvalues / lambda0 by momentum k=0..N-1, and log lambda0"""
    M=1<<N; s=np.arange(M,dtype=np.int64); pc=np.array([bin(i).count('1') for i in range(1<<min(N,16))])
    rot=lambda x,r:((x<<r)|(x>>(N-r)))&(M-1)
    d=np.exp(.5*(K*(N-2*pc[s^rot(s,1)])+h*(N-2*pc[s]))); v=np.exp(K*(N-2*np.arange(N+1)))
    rr=np.stack([rot(s,r) for r in range(N)]); rep=s[rr.min(0)==s]; st=(rr[:,rep]==rep); orb=N/st.sum(0)
    # vertical weights between rep a and rotated rep b, for each r
    out={}
    for k in range(N//2+1):
        ok=~np.any(st[(k*np.arange(N))%N!=0],axis=0); R=rep[ok]; cplx=k not in (0,N/2)
        A=np.zeros((len(R),len(R)),complex if cplx else float)
        for r in range(N):
            c=np.exp(2j*np.pi*k*r/N); A+=(c if cplx else round(c.real))*v[pc[R[:,None]^rr[r,R]]]
        q=np.sqrt(orb[ok]/N)*d[R]; A*=q[:,None]*q[None,:]; w=eigvalsh(A)[::-1]; out[k]=w
        if 0<k<N/2: out[N-k]=w
    l0=out[0][0]; return {k:w/l0 for k,w in out.items()},np.log(l0)
res={}
def data(N):
    if N not in res: res[N]=ring(N)
    return res[N]
def bulk(N):
    e,l=data(N); w=-np.log(np.array([e[k][0] if k else e[0][1] for k in range(N)])); c=np.fft.fft(w).real/N
    q=2*np.pi*np.arange(4096)/4096; r=np.arange(-(N//2),N//2+1); f=np.where((N%2==0)&(abs(r)==N//2),.5,1.)
    W=(np.cos(np.outer(q,r))*(f*c[r%N])).sum(1); return l/N-np.exp(-N*W).mean()/N, (r,f*c[r%N])
Ns=[N for N in range(max(6,2*nmax-3),2*nmax+1)]; Ps={N:bulk(N)[0] for N in Ns}; P=Ps[2*nmax]
print(f'K={K} h={h}  P from rings',' '.join(f'{N}:{Ps[N]:.15f}' for N in Ns[-3:]))
r,c=bulk(2*nmax)[1]
W=lambda k:(c*np.cosh(np.outer(np.atleast_1d(k),r))).sum(1)
m=W(0)[0]; ks=np.linspace(0,m*.999,4001); Wk=W(ks)
# xi(u,1)=max_k [k u + w(ik)], concave in k; by exchange symmetry xi(x,y)=xi(y,x)
def xi(x,y):
    x,y=sorted((abs(x),abs(y))); return (ks*x+Wk*y).max()
d=xi(1,1)
from scipy.optimize import minimize
th=min(minimize(lambda a:xi(a[0],a[1])+xi(a[0]-1,a[1])+xi(a[0],a[1]-1),x0,method='Nelder-Mead',options=dict(xatol=1e-7,fatol=1e-9)).fun for x0 in ((.2,.2),(.3,.4),(.5,.5)))
print(f'm={m:.5f} d={d:.5f} d/m={d/m:.4f}  Theta={th:.5f} Theta/m={th/m:.4f} 2m={2*m:.5f}')
q0=2*np.pi*np.arange(4096)/4096; w0=(np.cos(np.outer(q0,r))*c).sum(1)
image=lambda n:2/n*(np.cos(n*q0)*np.exp(-n*w0)).mean()   # one-particle diagonal term, no free parameter
print('image = (2/n) int dq/2pi cos(nq) e^{-n w}.  theta slope = Theta + ln((n+1)/n)/2;  pair slope = 2m + ln((n+1)/n)')
print(' n  p_S-P       p_F-P       Phat-P      average     (Phat-P)/(p_F-P) (p_F-P)/image  slope_F slope_avg  theta  pair')
old=None
for n in range(2,nmax+1):
    e,l=data(n); a=np.concatenate([e[k] for k in range(n)]).clip(0); U1=(a**n).sum(); U2=(a**(2*n)).sum()
    pS=(n*l+np.log(U1))/n**2; pR=(2*n*l+np.log(U2))/(2*n*n)
    e,l=data(2*n); US=sum(((-1)**k)*(e[k].clip(0)**n).sum() for k in range(2*n)); pF=(n*l+np.log(US))/(2*n*n)
    H=2*pR-pS; av=(pF+H)/2; t=(pF-P,av-P)
    L=np.log(n/(n-1)) if n>1 else 0; sl=f'{np.log(old[0]/t[0]):.4f} {np.log(abs(old[1]/t[1])):.4f}   {th+L/2:.4f} {2*m+L:.4f}' if old else ''
    print(f'{n:2} {pS-P:+.4e} {t[0]:+.4e} {H-P:+.4e} {t[1]:+.4e} {(H-P)/t[0]:+.4f}  {t[0]/image(n):.4f}   {sl}'); old=t; sys.stdout.flush()

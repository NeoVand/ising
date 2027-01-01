"""Test of the addendum's two claims on a solvable stand-in: the square-lattice Ising model on rings of n sites.
(1) mode count: smallest and second smallest gap in each momentum sector, full spectra (nothing can hide);
(2) the momentum-sum estimator E_n = p_cyl - U_band/n^2 against the winding estimator Phat_n = 2 p_{n,2n} - p_n.
In d=2 replace 3 by 2:  p_n-P = 2U/n^2+..., E_n = p_cyl - (1/n^2) sum_q rho_n(q)^n.
usage: modes2d.py K h nmax"""
import sys, numpy as np
from scipy.linalg import eigvalsh
K,h,nmax=float(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3])
def ring(N):
    M=1<<N; s=np.arange(M,dtype=np.int64); pc=np.array([bin(i).count('1') for i in range(M)])
    rot=lambda x,r:((x<<r)|(x>>(N-r)))&(M-1)
    d=np.exp(.5*(K*(N-2*pc[s^rot(s,1)])+h*(N-2*pc[s]))); v=np.exp(K*(N-2*np.arange(N+1)))
    rr=np.stack([rot(s,r) for r in range(N)]); rep=s[rr.min(0)==s]; st=(rr[:,rep]==rep); orb=N/st.sum(0); out={}
    for k in range(N//2+1):
        ok=~np.any(st[(k*np.arange(N))%N!=0],axis=0); R=rep[ok]; cplx=k not in (0,N/2)
        A=np.zeros((len(R),len(R)),complex if cplx else float)
        for r in range(N):
            c=np.exp(2j*np.pi*k*r/N); A+=(c if cplx else round(c.real))*v[pc[R[:,None]^rr[r,R]]]
        q=np.sqrt(orb[ok]/N)*d[R]; A*=q[:,None]*q[None,:]; w=eigvalsh(A)[::-1]; out[k]=w
        if 0<k<N/2: out[N-k]=w
    l0=out[0][0]; return {k:w/l0 for k,w in out.items()},np.log(l0)
S={n:ring(n) for n in range(3,nmax+1)}
cent={n:{k:(w[1:] if k==0 else w) for k,w in S[n][0].items()} for n in S}
def bulk(N):   # p_cyl minus the one-particle image, cross-checked between two sizes
    w=np.array([-np.log(cent[N][k][0]) for k in range(N)]); c=np.fft.fft(w).real/N; q=2*np.pi*np.arange(4096)/4096
    r=np.arange(-(N//2),N//2+1); f=np.where((N%2==0)&(abs(r)==N//2),.5,1.); W=(np.cos(np.outer(q,r))*(f*c[r%N])).sum(1)
    return S[N][1]/N-np.exp(-N*W).mean()/N
P,P1=bulk(nmax),bulk(nmax-1); print(f'K={K} h={h} P={P:.14f} (change from ring {nmax-1}: {P-P1:.1e})')
g=lambda n,k,i:-np.log(max(cent[n][k][i],1e-300)); n=nmax
print(f'gaps on ring {n}: k: first, second'); print('  '+'; '.join(f'{k}: {g(n,k,0):.4f}, {g(n,k,1):.4f}' for k in range(n//2+1)))
print(' n   gap1(q=0) lowest-2nd-gap  2*gap1 |  Phat-P       E-P         E-Phat      ratio(E-P)/(Phat-P)  slope(Phat) slope(E-Phat)')
o=None
for n in S:
    e=np.concatenate([cent[n][k] for k in range(n)]).clip(0); lead=np.array([cent[n][k][0] for k in range(n)])
    U,U2,B=(e**n).sum(),(e**(2*n)).sum(),(lead**n).sum(); l=S[n][1]/n
    H=l+(np.log1p(U2)-np.log1p(U))/n**2; E=l-B/n**2; D=E-H   # Phat=2p_R-p_S
    t=(H-P,D); sl='' if o is None else f'{np.log(abs(o[0]/t[0])):.3f}  {np.log(abs(o[1]/t[1])):.3f}'; o=t
    print(f'{n:2}   {g(n,0,0):.5f}   {min(g(n,k,1) for k in range(n)):.5f}   {2*g(n,0,0):.5f} | {H-P:+.4e} {E-P:+.4e} {D:+.4e}  {(E-P)/(H-P):+.4f}   {sl}')

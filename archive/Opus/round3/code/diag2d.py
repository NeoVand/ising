"""Transfer ALONG the face diagonal (square-lattice stand-in): levels l = x1+x2, two levels per step, ring of N=2n sites.
G = W W^T is positive and symmetric.  Claims tested:
 (a) p_F(n)-P = 2 T_d, T_d = U_diag(n)/(4n^2), up to an exponentially small relative error (tube counting of Theorem 2);
 (b) one low state per momentum, its gap at q=0 tending to d_*=xi(1,1);
 (c) U_diag(n) = 2n * int dq/2pi e^{-n w_d(q)}, so p_F-P = (1/n) int e^{-n w_d}.
usage: diag2d.py K h Nmax [file with p_F-P]"""
import sys, numpy as np
from scipy.linalg import eigvalsh
K,h,NM=float(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3])
pf={}
if len(sys.argv)>4:
    for l in open(sys.argv[4]):
        f=l.split()
        if len(f)>5 and f[0].isdigit(): pf[int(f[0])]=float(f[2])
lf=np.log(2*np.cosh(h+K*(4-2*np.arange(5))))    # index = number of down spins among the four neighbours
def spec(N):
    M=1<<N; s=np.arange(M,dtype=np.int64); pc=np.array([bin(i).count('1') for i in range(M)])
    rot=lambda x,r:((x<<r)|(x>>(N-r)))&(M-1); rr=np.stack([rot(s,r) for r in range(N)])
    rep=s[rr.min(0)==s]; st=rr[:,rep]==rep; orb=N/st.sum(0)
    bits=lambda x:((x[:,None]>>np.arange(N))&1)+((rot(x,1)[:,None]>>np.arange(N))&1)
    B=bits(rep).astype(np.int8); d=np.exp(h/2*(N-2*pc[rep])); ker=[]
    for r in range(N):
        Br=bits(rr[r,rep]).astype(np.int8); L=np.zeros((len(rep),)*2)
        for i in range(N): L+=lf[B[:,i,None]+Br[None,:,i]]
        ker.append(np.exp(L-L.max()*0-N*lf[0]))
    out={}
    for k in range(N//2+1):
        ok=~np.any(st[(k*np.arange(N))%N!=0],axis=0); c=np.exp(2j*np.pi*k*np.arange(N)/N); re=k in (0,N/2)
        A=sum((round(c[r].real) if re else c[r])*ker[r][np.ix_(ok,ok)] for r in range(N)); q=np.sqrt(orb[ok]/N)*d[ok]
        w=eigvalsh(A*q[:,None]*q[None,:])[::-1]; out[k]=w
        if 0<k<N/2: out[N-k]=w
    l0=out[0][0]; return {k:(w[1:] if k==0 else w)/l0 for k,w in out.items()}
print(f'K={K} h={h}\n n  gap(q=0)=d_*  lowest 2nd gap   U_diag/(2n^2)   p_F-P        ratio-1     [(1/n)int e^(-n w_d)]/(p_F-P)-1')
R={N:spec(N) for N in range(4,NM+1,2)}
w=np.array([-np.log(R[NM][k][0]) for k in range(NM)]); c=np.fft.fft(w).real/NM; q=2*np.pi*np.arange(4096)/4096
r=np.arange(-(NM//2),NM//2+1); f=np.where(abs(r)==NM//2,.5,1.); W=(np.cos(np.outer(q,r))*(f*c[r%NM])).sum(1)
for N in R:
    n=N//2; e=R[N]; U=sum((x.clip(0)**n).sum() for x in e.values()); a=U/(2*n*n); t=pf.get(n)
    print(f'{n:2}  {-np.log(e[0][0]):.6f}   {min(-np.log(x[1]) for x in e.values()):.6f}   {a:.5e}  '+(f'{t:.4e}  {a/t-1:+.2e}  {np.exp(-n*W).mean()/n/t-1:+.2e}' if t else ''))

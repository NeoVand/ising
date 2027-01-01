"""Exact consequence of Theorem 2: p_F-P = 3 U_S(n)/(4 n^3) + O(e^{-(d*+eta)n}), U_S(n)=Tr'(S T^n)/lambda0^n on ONE skew layer of 2n^2 sites.
Test at n=3 with the 18-site layer; lambda0 by power iteration, p_F from skew3 (independent of the manuscript)."""
import numpy as np
K=.221654626; d=18; N=1<<d; s=np.arange(N)
def idx(x,y):
    w=y//3; y-=3*w; x=(x-3*w)%6; return y*6+x
def perm(dx,dy):
    b=np.zeros(N,np.int64)
    for y in range(3):
        for x in range(6): b|=((s>>(y*6+x))&1)<<idx(x+dx,y+dy)
    return b
pc=np.array([bin(i).count('1') for i in range(N)]); e=2*d-2*(pc[s^perm(1,0)]+pc[s^perm(0,1)])
pF={.1:.843255126876594,.25:.966854465462818,.5:1.193685275391690,1.:1.674791091155964}
P={.25:.9668485870573247,.5:1.1936851571262108,1.:1.6747910909933160}
for h in (.25,.5,1.):
    D=np.exp(.5*(K*(e-36)+h*(-2.*pc))); q=np.exp(-2*K)
    def T(v):
        v=v*D
        for i in range(d):
            v=v.reshape(-1,2,1<<i); v=np.concatenate([v[:,:1]+q*v[:,1:],q*v[:,:1]+v[:,1:]],1).reshape(-1)
        return v*D
    v=np.ones(N)
    for _ in range(40): v/=np.sqrt(v@v); w=T(v); l=v@w; v=w
    lam=np.log(l)+d*(3*K+h); US=np.expm1(54*pF[h]-3*lam); r=3*US/(4*27)
    print(f'h={h}: p_F-P={pF[h]-P[h]:.4e}  3U_S/(4n^3)={r:.4e}  ratio {(pF[h]-P[h])/r:.4f};  p_F-3U_S/(4n^3)-P={pF[h]-r-P[h]:+.2e}')

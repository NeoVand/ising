"""Does a momentum-dependent self-energy remove the obstruction at x1?  Two-particle-irreducible (Luttinger-Ward) closures in the
single function J(z), covariance A, vertex kappa_4=-2:
  W = 1/2 int log(J/A) - 1/2 int (J/A - 1) + Phi[J],   1/J = 1/A - Sigma,  Sigma = 2 dPhi/dJ
  S0: Phi = -J0^2/4                      + bare triple t=(2/3)g^3 kept fixed       = the cactus sum C of the loops paper
  S1: Phi = -J0^2/4 + (1/12) sum J^4                                              (g^3 -> J^3 in the triple)
  S2: Phi = -1/2 int log(1+B) + J0^2/4 - (1/6) sum J^4, B = FT[J^2]               (all rings of double links, self-consistent)
P = P_G + W.  Periodic N^3 mesh, infinite-volume-normalised b from the same mesh.  usage: closure2pi.py N"""
import numpy as np, sys
N=int(sys.argv[1]); k=2*np.pi*np.arange(N)/N; c=2*np.cos(k); a=c[:,None,None]+c[None,:,None]+c[None,None,:]
ft=lambda f:np.fft.fftn(f).real; ift=lambda f:np.fft.ifftn(f).real
def base(x):
    G=1/(1-x*a); b=G.mean(); A=G/b-1; g=ift(A); g[0,0,0]=0; return b,A,g,np.log(2)+.5*(b-1-np.log(b)-np.log(1-x*a).mean())
def phi(kind,J,g):
    J0=J[0,0,0]
    if kind=='S1': return -J0**2/4+(J**4).sum()/12, None
    B=ft(J*J); D=1/(1+B); return -.5*np.log(1+B).mean()+J0**2/4-(J**4).sum()/6, D
def sigma(kind,J):
    J0=J[0,0,0]
    if kind=='S1': s=2/3*J**3; s[0,0,0]-=J0; return ft(s)
    D=ift(1/(1+ft(J*J))); s=-2*J*D-4/3*J**3; s[0,0,0]+=J0; return ft(s)
def solve(kind,x,J=None,itmax=4000):
    b,A,g,PG=base(x); J=g.copy() if J is None else J; mix=.5
    for it in range(itmax):
        S=sigma(kind,J); den=1-A*S          # J = A/(1-A S)
        if den.min()<=0: 
            return None
        Jn=ift(A/den); e=abs(Jn-J).max(); J=J+mix*(Jn-J)
        if e<1e-12: break
    else: return None
    Jh=ft(J); S=sigma(kind,J); r=1/(1-A*S)   # J/A
    W=.5*np.log(r).mean()-.5*(r-1).mean()+phi(kind,J,g)[0]
    return x*b,PG,W,J,r[0,0,0]**-1,Jh[0,0,0]
if __name__=='__main__':
    F={4:3,6:22,8:187.5,10:1980,12:24044}
    for kind in ('S1','S2'):
        print(f'{kind} N={N}\nx        K          P_G+W          tau^2=A(0)/J(0)   J(0)      J(z=0)'); J=None
        for x in (.05,.10,.14,.155,.158,.160,.161,.1615,.162,.1625,.163,.1635,.164,.1645,.165):
            r=solve(kind,x,J)
            if r is None: print(f'{x}: no convergence with positive denominator'); break
            J=r[3]; print(f'{x:.4f}  {r[0]:.7f}  {r[1]+r[2]:.10f}  {r[4]:.5f}  {r[5]:.3f}  {J[0,0,0]:.5f}',flush=True)

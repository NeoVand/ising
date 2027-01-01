"""Scalar cactus equation h = int A/(1-Q+hA) dk of the loops paper (Eq. 22), followed past x0 on its positive-denominator branch.
Q=tA, t=(2/3)FT[g^3]. Denominator at k=0: tau^2 = 1-(a-h)rho. The branch ends at x1 where tau=0:
   Phi(x)=int A/(1+(h*-t)A) dk - h* = 0, h*=a-1/rho.
Continuum k-integrals: g from a periodic N^3 mesh, then shifted meshes N and 2N (never containing k=0) and 1/N extrapolation.
Finite periodic mesh including k=0 is shown for contrast. usage: branch.py [N]"""
import numpy as np, sys, itertools
from scipy.optimize import brentq
N=int(sys.argv[1]) if len(sys.argv)>1 else 48
def kern(x):
    k=2*np.pi*np.arange(N)/N; c=2*np.cos(k); a=c[:,None,None]+c[None,:,None]+c[None,None,:]
    G=1/(1-x*a); b=G.mean(); A=G/b-1; g=np.fft.ifftn(A).real; g[0,0,0]=0; return b,g,A
z=np.arange(N); z=np.where(z>N//2,z-N,z); half=np.where(abs(z)==N//2,1,1)
def mesh(x,b,T,s):
    k=[2*np.pi*(np.arange(N)+u)/N for u in s]; c=[2*np.cos(q) for q in k]; a=c[0][:,None,None]+c[1][None,:,None]+c[2][None,None,:]
    p=[np.exp(-2j*np.pi*u*z/N) for u in s]; return 1/(b*(1-x*a))-1, np.fft.fftn(T*p[0][:,None,None]*p[1][None,:,None]*p[2][None,None,:]).real
class Pt:
    def __init__(s,x):
        s.x=x; s.b,s.g,s.Agrid=kern(x); s.T=2/3*s.g**3; s.a=s.T.sum(); s.rho=1/((1-6*x)*s.b)-1; s.K=x*s.b
        s.m1=[mesh(x,s.b,s.T,(.5,)*3)]; s.m2=[(A,t,w) for sh,w in (((.25,)*3,1.),((.25,.25,.75),3.),((.25,.75,.75),3.),((.75,)*3,1.)) for A,t in [mesh(x,s.b,s.T,sh)]]
        s.hs=s.a-1/s.rho
    def I(s,F):
        f1=F(*s.m1[0]).mean(); f2=sum(w*F(A,t).mean() for A,t,w in s.m2)/8; return 2*f2-f1
    def R(s,h): return s.I(lambda A,t:A/(1+(h-t)*A))
    def Phi(s): return s.R(s.hs)-s.hs
    def solve(s):
        lo=max(s.hs,0)+1e-13; return brentq(lambda h:s.R(h)-h,lo,s.a,xtol=1e-14)
    def C(s,h): return h*h/4-.5*s.I(lambda A,t:np.log(1+(h-t)*A)+t*A)
if __name__=='__main__':
    print(f'mesh N={N}\nx        K         h          tau=sqrt(1-(a-h)rho)  C(x)')
    x1=brentq(lambda x:Pt(x).Phi(),.1595,.1640,xtol=1e-10); p1=Pt(x1)
    T=[]
    for x in (.158,.159,.160,.161,x1-3e-4,x1-1e-4):
        p=Pt(x); h=p.solve(); tau=(1-(p.a-h)*p.rho)**.5; T.append((x,tau)); print(f'{x:.6f} {p.K:.6f}  {h:.8f}  {tau:.6f}              {p.C(h):+.8f}',flush=True)
    s=(T[-2][1]-T[-1][1])/(T[-2][0]-T[-1][0]); print(f'branch ends: x1={x1:.7f}  K1={p1.K:.7f}  h1={p1.hs:.7f}  rho1={p1.rho:.4f};  tau is linear there: tau/(x1-x) = {T[-1][1]/(x1-T[-1][0]):.2f}, {T[-2][1]/(x1-T[-2][0]):.2f}')
    for x in (.163,.165):
        p=Pt(x); print(f'x={x}: even the largest allowed right side is too small: R(h*)-h* = {p.Phi():+.5f} < 0, so no positive-denominator solution',end='; ')
        A=p.Agrid; t=np.fft.fftn(p.T).real; F=lambda h:(A/(1+(h-t)*A)).mean()-h; h=brentq(F,p.hs+1e-12,p.a); print(f'a periodic {N}^3 mesh still has one, h={h:.6f}, with zero-mode share {A[0,0,0]/(1+(h-t[0,0,0])*A[0,0,0])/N**3/h:.2f} of h')

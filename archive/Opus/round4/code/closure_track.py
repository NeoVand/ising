"""Continuation of the self-consistent closures S1,S2 of closure2pi.py with Anderson acceleration and small steps in x,
errors against the 17-term high-temperature series (Arisue-Fujiwara; tail estimated from the last two terms), and end-point diagnosis.
usage: closure_track.py S1|S2 N"""
import sys, numpy as np
from fractions import Fraction as Q
kind,Nn=(sys.argv+['32'])[-2:]; sys.argv=['',Nn]
import closure2pi as c
H=[Q(s) for s in "0 3 22 375/2 1980 24044 319170 18059031/4 201010408/3 5162283633/5 16397040750 266958797382 4437596650548 525549581866326/7 6448284363491202/5 179577198475709847/8 395251648062268272".split()]
def Pser(K):
    if K>.2216: return float('nan'),0.   # beyond the convergence of the series
    t=np.tanh(K)**2; T=[float(h)*t**(i+1) for i,h in enumerate(H)]; r=T[-1]/T[-2]; tail=T[-1]*sum((17/(17+j))**2.9*(r*(17/16)**2.9)**j for j in range(1,4000))
    return np.log(2)+3*np.log(np.cosh(K))+sum(T)+tail, tail
def step(x,J):
    b,A,g,PG=c.base(x); X=[];Fh=[]
    def res(J):
        S=c.sigma(kind,J); den=1-A*S; return (c.ift(A/den)-J, den.min())
    f,dm=res(J)
    if dm<=0: return None
    for it in range(300):
        e=abs(f).max()
        if e<1e-12: break
        X.append(J.copy());Fh.append(f.copy()); X=X[-7:];Fh=Fh[-7:]
        if len(X)>1:
            dF=np.array([(Fh[i+1]-Fh[i]).ravel() for i in range(len(X)-1)]); dX=np.array([(X[i+1]-X[i]).ravel() for i in range(len(X)-1)])
            ga=np.linalg.lstsq(dF@dF.T+1e-30*np.eye(len(dF)),dF@f.ravel(),rcond=1e-14)[0]; Jn=(J.ravel()+.7*f.ravel()-ga@(dX+.7*dF)).reshape(J.shape)
        else: Jn=J+.4*f
        for _ in range(12):
            fn,dm=res(Jn)
            if dm>0 and np.isfinite(fn).all(): break
            Jn=(Jn+J)/2
        else: return None
        J,f=Jn,fn
    else: return None
    S=c.sigma(kind,J); r=1/(1-A*S); W=.5*np.log(r).mean()-.5*(r-1).mean()+c.phi(kind,J,g)[0]
    return x*b,PG,W,J,1/r[0,0,0],(1/r).min(),1+c.ft(J*J).min()
if __name__=='__main__':
    print(f'{kind} N={Nn}\n   x         K         tau^2    min(J^-1 A)  min(1+B)  J(z=0)    P_G-P       (P_G+W)-P'); J=c.base(.10)[2]; x=.10; dx=.005; Jo=None; xo=None; last=0; J0s=[]
    while x<1/6-1e-5 and dx>2e-6:
        guess=J if Jo is None else J+(J-Jo)*(x-xp)/(xp-xo)
        r=step(x,guess) or step(x,J)
        if r is None: 
            x=x-dx; dx/=3; x+=dx; continue
        if Jo is None or True: Jo,xo=(J,xp) if last else (None,None)
        J,xp=r[3],x; last+=1; J0s.append((x,J[0,0,0])); P,t=Pser(r[0])
        if last%4==1 or dx<4e-4: print(f'{x:.6f}  {r[0]:.6f}  {r[4]:.5f}  {r[5]:.5f}   {r[6]:.4f}   {J[0,0,0]:+.5f}  {r[1]-P:+.3e}  {r[1]+r[2]-P:+.3e}',flush=True)
        x+=dx; dx=min(dx,.001) if x>.14 else dx
        if xo==xp: Jo=None
    print(f'last solved x={xp:.6f}, K={r[0] if r else c.base(xp)[0]*xp:.6f}, final step {dx:.1e}')
    if kind=='S1':   # fold test: near a square-root end point x*-x = c (J0*-J0)^2, so dx/dJ0 is linear in J0 and vanishes there
        a=np.array(J0s); m=.5*(a[1:,1]+a[:-1,1]); s=np.diff(a[:,0])/np.diff(a[:,1]); u=m>m[-1]-.012; f=np.polyfit(m[u],s[u],1); j=-f[1]/f[0]
        print(f'fold fit: dx/dJ0 vanishes at J0={j:.4f} (last solved J0={a[-1,1]:.4f}); dx/dJ0 along the approach:',' '.join(f'{v:.4f}' for v in s[::max(1,len(s)//10)]))

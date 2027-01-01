"""Independent checks of research/closure. (1) D4,D6 in bulk from a separate formula; (2) the direct path formula for W_lambda;
(3) the bond inequality and radius claim behind the field-assisted theorem, random search; (4) Radau interval at K=0.2 against the
high-temperature series; (5) Theorem 2 error bound on a small torus is not re-derived here (see report)."""
import numpy as np, sys
sys.argv=['','32']; sys.path.insert(0,'code'); import closure2pi as c
from closure_track import Pser
for x in (.1,.159):
    b,A,g,PG=c.base(x); s4=(g**4).sum()/12; B=c.ft(g*g); print(f'x={x}: D4={s4:.6e}  D6={8/45*(g**6).sum()-(B**3).mean()/6:.6e}')
b,A,g,PG=c.base(.15); K=.15*b
for lam in (.3,.8):
    W=c.ift(1-1/(1+lam*A)); f=lam+(1-lam)*b; q=(1-lam)*K/f; al=lam*K/f**2; P=c.ift(al*c.a/(1-q*c.a)); W[0,0,0]=P[0,0,0]=0; print(f'lambda={lam}: path formula error {abs(W-P).max():.1e}, min off-diagonal {W.min():+.1e} (ferromagnetic)')
r=np.random.default_rng(0); n=400000; d=(r.random(n)**2*2)*np.exp(2j*np.pi*r.random(n)); u=2*abs(d)+2*np.sqrt(abs(d)); a=np.exp(-2*d); e=(a.real/np.cosh(u))**2+(a.imag/np.sinh(u))**2
print(f'ellipse condition max over 4e5 random complex couplings: {e.max():.4f} (<1 needed)')
R=np.exp(-u)*(1-1e-9); v=R*np.exp(2j*np.pi*r.random(n)); w=-(1+a*v)/(a+v); print(f'zeros of 1+a(v+w)+vw with |v|=radius: min |w|/radius = {(abs(w)/R).min():.4f} (>=1 needed)')
P,t=Pser(.2); lo,hi=.748267773733393903360,.761562787849555121854; print(f'K=0.2 series pressure {P:.8f} (tail {t:.1e}); certified interval [{lo:.6f},{hi:.6f}] contains it: {lo<P<hi}')

"""Does the obstruction survive when vertices of EVERY valence are summed?
All loops at one vertex: sum_j kappa_{2j} h^j/(2^j j!) = E log cosh(sqrt(h) Z) - h/2, Z standard normal (Gaussian average gives the
divergent valence sum a canonical value). Its self-energy is  -E tanh^2(sqrt(h) Z) = -h + 2h^2 - ...  in place of -h.
(1) cactus equation with this vertex: end point x1' where the k=0 denominator vanishes.   (2) S1L, S2L: the same vertex in S1, S2.
(3) S3 = S2 + six parallel links, Phi += (8/45) sum J^6.  (4) first omitted coefficients.   usage: valence.py part N"""
import sys; part,Nn=sys.argv[1],sys.argv[2]; sys.argv=['']+(['S1'] if part[0]=='S' else [])+[Nn]; sys.path.insert(0,'code')
import numpy as np
from scipy.optimize import brentq
gx,gw=np.polynomial.hermite_e.hermegauss(80); gw=gw/gw.sum()
th=lambda h:(gw*np.tanh(np.sqrt(max(h,0))*gx)**2).sum(); lc=lambda h:(gw*np.log(np.cosh(np.sqrt(max(h,0))*gx))).sum()-h/2
if part=='cactus':
    import branch as br; br.N=int(Nn); br.z=np.where(np.arange(br.N)>br.N//2,np.arange(br.N)-br.N,np.arange(br.N))
    H=lambda y:brentq(lambda h:th(h)-y,0,5)
    for name,inv in (('quartic loops only',lambda y:y),('loops of every valence',H)):
        f=lambda x:(lambda p:p.R(p.hs)-inv(p.hs))(br.Pt(x)); x1=brentq(f,.1585,.1624,xtol=1e-8); p=br.Pt(x1); print(f'cactus, {name}: branch ends at x={x1:.6f}, K={p.K:.6f}, h={inv(p.hs):.5f}',flush=True)
elif part=='first':
    import closure2pi as c
    for x in (.1,.02):
        b,A,g,PG=c.base(x); g3=g**3; d7=8/9*(g3*c.ift(c.ft(g3)*c.ft(g))).sum(); print(f'x={x}: six parallel links (8/45)sum g^6 = {8/45*(g**6).sum():.6e} = {8/45*(g**6).sum()/x**6:.4f} x^6;  D7 = (8/9) sum g^3 g^3 g = {d7:.6e} = {d7/x**8:.3f} x^8;  D6 triangle = {-(c.ft(g*g)**3).mean()/6/x**8:.3f} x^8')
else:
    import closure_track as ct, closure2pi as c
    base,loc=('S2' if part=='S3' else part[:2]),part.endswith('L'); s0,p0=c.sigma,c.phi
    def sigma(k,J):
        J0=J[0,0,0]; s=s0(base,J)
        if loc: s=s+J0-th(J0)
        if part=='S3': s=s+c.ft(32/15*J**5)
        return s
    def phi(k,J,g):
        J0=J[0,0,0]; v=p0(base,J,g)[0]
        if loc: v+=J0**2/4+lc(J0)
        if part=='S3': v+=8/45*(J**6).sum()
        return v,None
    c.sigma,c.phi=sigma,phi; J=c.base(.1)[2]; x=.1; dx=.004; xp=None; Jo=None
    while x<.1660 and dx>3e-6:
        r=(ct.step(x,J+(J-Jo)*(x-xp)/(xp-xo)) if Jo is not None else None) or ct.step(x,J)
        if r is None: x-=dx; dx/=3; x+=dx; continue
        Jo,xo=(J,xp) if xp else (None,None); J,xp=r[3],x; P,_=ct.Pser(r[0]); last=(x,r[0],r[4],J[0,0,0],r[1]+r[2]-P)
        if any(abs(x-u)<dx/2 for u in (.14,.15,.158,.16,.1616)): print(f'{part} x={x:.5f} K={r[0]:.6f} tau^2={r[4]:.4f} J(z=0)={J[0,0,0]:.5f} error={last[4]:+.2e}',flush=True)
        x+=dx; dx=min(dx,.001) if x>.14 else dx
    print(f'{part} N={Nn}: '+('no end point up to x=0.166' if dx>3e-6 else f'ends at x={xp:.5f}')+f', K={last[1]:.5f}, tau^2={last[2]:.4f}, J(z=0)={last[3]:.4f}')

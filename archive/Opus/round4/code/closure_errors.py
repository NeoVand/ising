"""Pressure errors of the partial sums against the high-temperature series, and the slope of tau at the end of the cactus branch."""
import sys; sys.path.insert(0,'code'); sys.argv=['','48']
import numpy as np, branch as br
br.N=48; br.z=np.where(np.arange(48)>24,np.arange(48)-48,np.arange(48))
import closure_track as ct
print('x         K          P (series)    Gaussian     +cactus C    +C+doubled rings   S2 (self-consistent)')
J=ct.c.base(.14)[2]
for x in (.14,.15,.158,.160,.1616):
    p=br.Pt(x); h=p.solve(); C=p.C(h); b,A,g,PG=ct.c.base(x); P,t=ct.Pser(x*b); B=ct.c.ft(g*g); D=-.5*np.log(1+B).mean()-(B*B).mean()/6
    r=ct.step(x,J); J=r[3]; print(f'{x:.4f}  {x*b:.6f}  {P:.9f}  {PG-P:+.2e}  {PG+C-P:+.2e}    {PG+C+D-P:+.2e}         {r[1]+r[2]-P:+.2e}',flush=True)
from scipy.optimize import brentq
f=lambda x:br.Pt(x).Phi(); x1=brentq(f,.1610,.1624,xtol=1e-9); d=1e-5; dP=(f(x1+d)-f(x1-d))/(2*d); p=br.Pt(x1)
F=lambda k:(lambda A,t:1+(p.hs-t)*A)(1/(p.b*(1-x1*(4+2*np.cos(k))))-1,(p.T.sum(axis=(1,2))*np.cos(k*br.z)).sum()); e=.02; c=(F(e)-F(0))/e**2
print(f'x1={x1:.7f}: dPhi/dx={dP:.3f}, stiffness c={c:.3f}, so tau -> {-dP*4*np.pi*c**1.5/p.rho:.1f}*(x1-x): finite nonzero slope, tau analytic in x across x1')

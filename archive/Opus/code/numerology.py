"""How much is a closed-form 'match' to K_c worth? K_c=0.221654626(5) (Ferrenberg, Xu, Landau 2018)."""
import numpy as np
from math import *
Kc,s=0.221654626,5e-9
print('Named proposals (deviation in standard errors):')
for name,K in {'Rosengren 1986: tanh K=(sqrt5-2)cos(pi/8)':atanh((sqrt(5)-2)*cos(pi/8)),
 'Zhang 2007: e^{-2K}=golden ratio conj.':-.5*log((sqrt(5)-1)/2),
 'K from sinh(2K)sinh(6K)=1 (naive star duality)':None}.items():
    if K is None:
        a,b=.1,.5
        for _ in range(80):
            m=(a+b)/2
            if sinh(2*m)*sinh(6*m)>1:b=m
            else:a=m
        K=a
    print(f'  {name}: K={K:.9f}, {(K-Kc)/s:+.0f} sigma')
print('Integer cubics a+bx+cx^2+dx^3 with a root within 2 sigma, by coefficient bound H:')
for nm,f,df in (('v=tanh K',tanh(Kc),1/cosh(Kc)**2),('x=e^{-2K}',exp(-2*Kc),2*exp(-2*Kc)),('y=e^{-4K}',exp(-4*Kc),4*exp(-4*Kc)),('sinh 2K',sinh(2*Kc),2*cosh(2*Kc))):
    out=[]
    for H in (10,20,40,80):
        r=np.arange(-H,H+1); tot=0
        for d in range(0,H+1):
            b,c=np.meshgrid(r,r,indexing='ij'); val=b*f+c*f*f+d*f**3; a=-np.rint(val); ok=np.abs(a)<=H
            der=np.abs(b+2*c*f+3*d*f*f); hit=ok&(np.abs(val+a)<=2*s*df*der)&(der>0)
            if d==0: hit&=(c>0)|((c==0)&(b>0))
            g=np.gcd(np.gcd(np.abs(a).astype(int),np.abs(b)),np.gcd(np.abs(c),d)); tot+=int((hit&(g==1)).sum())
        out.append((H,tot))
    print('  ',nm,out)

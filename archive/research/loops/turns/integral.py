# /// script
# dependencies = ["numpy>=1.26"]
# ///
"""Corner-corrected one-particle integral vs clipped lex-domain iteration.
Run with uv run integral.py. Floating-point checks are diagnostics only.
"""
from math import tanh, atanh, log, exp, sqrt, pi
import numpy as np

def local(K):
    u,v,w=[tanh(j*K) for j in [2,4,6]]
    return (w+4*v+5*u)/32, (w-3*u)/32

def gap(K):
    return 1-6*local(K)[0]

def pole():
    lo,hi=0.,atanh(.2)
    assert gap(lo)>0>gap(hi)
    for i in range(60):
        m=(lo+hi)/2
        if gap(m)>0: lo=m
        else: hi=m
    return lo

def analytic(K,N=128):
    a,b=local(K)
    assert 0<a<1/6
    d3=a/(a+3*b)-1
    e3=(1-3*a)*d3-(1+d3)*b
    angles=np.arange(N)*2*pi/N
    c=np.cos(angles)
    plane=c[:,None]+c[None,:]
    ell=sum(np.log(1-2*a*(plane+z)).mean() for z in c)/N
    v=(sqrt((1-6*a)*exp(-ell))+e3*exp(-ell))/(1+d3*exp(-ell))
    return 1-v

def clipped(K,L=25):
    a,b=local(K)
    ids=np.arange(-L-1,L+2)
    x,y,z=ids[:,None,None],ids[None,:,None],ids[None,None,:]
    pins=(x<0)|((x==0)&((y<0)|((y==0)&(z<0))))
    interior=(np.abs(x)<=L)&(np.abs(y)<=L)&(np.abs(z)<=L)&(~pins)
    m=pins.astype(float)
    def close(V):
        return sum(np.roll(V,r,i) for r in [-1,1] for i in [0,1,2])
    j=close(m)
    s=a+3*b*(j==3)
    absorb=a*j+b*(j==3)
    for step in range(300):
        new=np.where(interior,absorb+s*(close(m)-j),pins.astype(float))
        if np.max(np.abs(new-m))<1e-15: break
        m=new
    return new[L+1,L+1,L+1]

if __name__=='__main__':
    print("spurious one-source threshold K*, tanh K*",format(pole(),'.12f'),format(tanh(pole()),'.12f'))
    for K in [.04,.08,.11]:
        m=analytic(K)
        direct=clipped(K)
        print('K',K,'integral',format(m,'.13f'),'clipped',format(direct,'.13f'),
              'absolute difference',format(abs(direct-m),'.2e'))
        assert abs(m-direct)<1e-10

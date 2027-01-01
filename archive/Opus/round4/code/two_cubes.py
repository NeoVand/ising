"""Exact test of Theorem 6 (two free cubes) of ising-all-orders.pdf: f_n = free-cube log even-subgraph polynomial per site, zero field.
a_n = n(f_2n-f_n), D_n = 2f_2n-f_n; claims 0<=a_1<=a_2<=3Q/2 and 0<=p-D_n<=(3Q/2-a_n)/n, Q=log(1+tanh K)."""
import numpy as np
def f(n,K):
    N=n*n; s=np.arange(1<<N); x=1-2*((s[:,None]>>np.arange(N))&1); at=lambda i,j:i*n+j
    H=sum(x[:,at(i,j)]*x[:,at(i+1,j)] for i in range(n-1) for j in range(n))+sum(x[:,at(i,j)]*x[:,at(i,j+1)] for i in range(n) for j in range(n-1)) if n>1 else 0*s
    w=np.exp(K*(H-N*2)); v=w.copy(); L=0.
    for _ in range(n-1):
        v=v.reshape((2,)*N)
        for a in range(N): v=np.moveaxis(np.stack([np.take(v,0,a)+np.exp(-2*K)*np.take(v,1,a),np.exp(-2*K)*np.take(v,0,a)+np.take(v,1,a)]),0,a)
        v=v.ravel()*w; L+=K*N; m=v.max(); v/=m; L+=np.log(m)
    logZ=np.log(v.sum())+L+K*N*2*n; return logZ/n**3-np.log(2)-(3*n*n*(n-1)/n**3)*np.log(np.cosh(K))
from fractions import Fraction as F
H="0 3 22 375/2 1980 24044 319170 18059031/4 201010408/3 5162283633/5 16397040750 266958797382 4437596650548 525549581866326/7 6448284363491202/5 179577198475709847/8 395251648062268272".split()
cert={.1:(.708441889782,.708441892085),.221654626:(.769874907321,.787223411931),.3:(.933179575989,.952611921363),.5:(1.502490989127,1.522302370809)}
for K in (.1,.18,.221654626,.3,.5,1.):
    f2,f4=f(2,K),f(4,K); Q=np.log(1+np.tanh(K)); a1,a2=f2,2*(f4-f2); D1,D2=2*f2,2*f4-f2; base=np.log(2)+3*np.log(np.cosh(K)); lo,hi=D2,D2+(1.5*Q-a2)/2
    if K in cert: r=tuple(u-base for u in cert[K]); ref='certified'
    elif K<.22: t=np.tanh(K)**2; r=(sum(float(F(h))*t**(i+1) for i,h in enumerate(H)),)*2; ref='series'
    else: r=(3*K-base,3*K+np.log1p(np.exp(-12*K))-base+1e-3); ref='low-T bracket'
    print(f'K={K}: a1={a1:.6f} <= a2={a2:.6f} <= 3Q/2={1.5*Q:.6f} {a1<=a2<=1.5*Q}; enclosure for p [{lo:.6f},{hi:.6f}], {ref} [{r[0]:.6f},{r[1]:.6f}], consistent {lo<=r[1]+1e-12 and hi>=r[0]}')

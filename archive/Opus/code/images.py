"""One-particle (image) law for the periodic pressure error, tested with no fitted parameter.
omega(q): lowest layer gap at momentum q on the 5x5 section (band.txt), interpolated by its cosine series.
Single images:   p_n - P      ~  (3/n) int d2q/(2pi)^2 e^{-n w(q)}
Diagonal images: Phat_n - P   ~ -(6/n) int d2q/(2pi)^2 cos(n q1) e^{-n w(q)}   (Phat = 3 p_{n,n,2n}-2 p_n)
Band sum:        n^3 (p_n - p_cyl) = U(n) vs sum_q e^{-n w_n(q)} on the same section."""
import numpy as np, sys, os
from collections import defaultdict
S=sys.argv[1]; G=defaultdict(dict); cyl={}
for l in open(S):
    f=l.split()
    if f[2]=='cyl': cyl[int(f[0]),float(f[1])]=float(f[3])
    else: G[int(f[0]),float(f[1])][int(f[2]),int(f[3])]=float(f[4])
# use the project's independently computed cylinder pressures (compensated sums; mine agree to <1e-12)
for l in open(os.path.join(os.path.dirname(os.path.abspath(sys.argv[0])),'..','..','unified','cylinder.txt')):
    f=l.split()
    if f[0].isdigit(): cyl[int(f[0]),float(f[1])]=float(f[2])
# paper table (unified/bulk.txt): p_n-P34, Phat-P34, P34
import os; R=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','unified','bulk.txt')
T={}
for l in open(R):
    f=l.split()
    if len(f)==9 and f[0][0].isdigit(): T[int(f[1]),float(f[0])]=(float(f[2]),float(f[4]),float(f[6]),float(f[3]))
def full(n,h):
    g=G[n,h]; w=np.zeros((n,n))
    for a in range(n):
        for b in range(n):
            x,y=sorted((min(a,n-a),min(b,n-b))); w[a,b]=g[x,y]
    return w
def bulk(h,n0=5,M=240):
    w=full(n0,h); c=np.fft.fft2(w).real/n0**2; q=2*np.pi*np.arange(M)/M; r=np.arange(-(n0//2),n0//2+1)
    E=np.cos(np.outer(q,r)); C=np.array([[c[i%n0,j%n0] for j in r] for i in r]); return q,E@C@E.T,C
print(' h  n   U(n)exact     band sum/U    p_n-P        image/actual    Phat-P        image/actual')
for h in (.25,.5,1.):
    q,w,C=bulk(h)
    for n in (2,3,4):
        P,pe,he,tail=T[n,h]; U=np.expm1(n**3*(P+pe-cyl[n,h])); B=np.exp(-n*full(n,h)).sum()
        one=3/n*np.exp(-n*w).mean(); two=-6/n*(np.cos(n*q)[:,None]*np.exp(-n*w)).mean()
        print(f'{h:4} {n}  {U:.6e}  {B/U:.5f}   {pe:.4e}  {one/pe:.5f}      {he:+.4e}  {two/he:.4f}')
print('Estimators from ONE section using only n^2 lowest sector eigenvalues: P_band=p_cyl-(2/n^3) sum_q e^{-n w_n(q)}')
for h in (.25,.5,1.):
    for n in (3,4,5):
        P=T[4,h][0]; b=cyl[n,h]-2/n**3*np.exp(-n*full(n,h)).sum(); print(f'{h:4} {n} p_cyl-P={cyl[n,h]-P:.3e}  P_band-P={b-P:+.3e}  ref tail {T[4,h][3]:.1e}')
print('dispersion: m=w(0), curvature a (J=a Id, w=m+q^2/(2a)), diagonal rate xi(1,0,1)=max_k[k+w(ik)]')
for h in (.1,.25,.5,1.):
    q,w,C=bulk(h); r=np.arange(-2,3); f=C.sum(1)
    k=np.linspace(0,6,60001); W=(f[None,:]*np.cosh(np.outer(k,r))).sum(1); s=k+W; j=np.argmax(s[:np.argmax(np.diff(s)<0)+2])
    a=1/(-(f*r*r).sum()); print(f'h={h} m={w[0,0]:.5f} J={a:.4f} xi110={s[j]:.4f} kappa*={k[j]:.3f}  xi110-m={s[j]-w[0,0]:.4f}  min(4h)={4*h}  n=4 lower bound (20)/actual: {(3*a/(2*np.pi)/16*np.exp(-4*w[0,0])/T[4,h][1]) if (4,h) in T else float("nan"):.3f}')
print('Second-order estimator, one n x n section: P2 = p_cyl - (2/n)<e^{-nw}> - (2/n)<cos(n q1) e^{-nw}>, w interpolated from the SAME section')
for h in (.1,.25,.5,1.):
    for n in (3,4,5):
        if (n,h) not in cyl: continue
        P=T[4,h][0] if (4,h) in T else float('nan'); q,w,C=bulk(h,n) if n%2 else (None,)*3
        if n%2==0:   # even side: split the Nyquist harmonic symmetrically
            c=np.fft.fft2(full(n,h)).real/n**2; q=2*np.pi*np.arange(240)/240; r=np.arange(-(n//2),n//2+1); f=np.where(abs(r)==n//2,.5,1.)
            C=np.array([[c[i%n,j%n]*f[a]*f[b] for b,j in enumerate(r)] for a,i in enumerate(r)]); E=np.cos(np.outer(q,r)); w=E@C@E.T
        e=np.exp(-n*w); P1=cyl[n,h]-2/n*e.mean(); P2=P1-2/n*(np.cos(n*q)[:,None]*e).mean()
        print(f'{h:4} {n}  p_cyl-P={cyl[n,h]-P:+.3e}  first order {P1-P:+.3e}  second order {P2-P:+.3e}   P2={P2:.12f}')

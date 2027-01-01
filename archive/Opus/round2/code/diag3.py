"""3D: one-particle face-diagonal law  p_F-P ~ (6/n) int d2q/(2pi)^2 cos(n q1) e^{-n w(q)}, no free parameter,
and the candidate next rates xi(111), Theta (cheapest three-armed network), 2m. w from the 5x5 band (Opus/data/band.txt)."""
import numpy as np, sys
from collections import defaultdict
from scipy.optimize import minimize
G=defaultdict(dict)
for l in open('../../data/band.txt'):
    f=l.split()
    if f[2]!='cyl': G[int(f[0]),float(f[1])][int(f[2]),int(f[3])]=float(f[4])
def C(h,n=5):
    g=G[n,h]; w=np.array([[g[tuple(sorted((min(a,n-a),min(b,n-b))))] for b in range(n)] for a in range(n)])
    c=np.fft.fft2(w).real/n**2; r=np.arange(-2,3); return r,np.array([[c[i%n,j%n] for j in r] for i in r])
q=2*np.pi*np.arange(256)/256
def field(h,shift=0): r,c=C(h); E=np.cos(np.outer(q,r)); return E@c@E.T+shift
pF={}
for l in open('../../../unified/fcc.txt'):
    f=l.split()
    if len(f)==8 and f[1] in '23' and f[0][0].isdigit(): pF[float(f[0]),int(f[1])]=float(f[3]),float(f[5]),float(f[6])
print('h     n  p_F-P34      image        ratio')
for h in (.25,.5,1.):
    w=field(h)
    for n in (2,3): im=6/n*(np.cos(n*q)[:,None]*np.exp(-n*w)).mean(); print(f'{h:4} {n}  {pF[h,n][0]:.4e}  {im:.4e}  {pF[h,n][0]/im:.4f}')
print('h=0.10, a_n = q_union-q_123 from three_seams.txt; image prediction 12 n^2 <cos(n q1) e^{-n w}>; band shifted to m=1.506')
a={3:(.001752853,5.99e-5),4:(.000524521,3.28e-5),5:(.00005722,9.19e-6),6:(1.3351e-5,1.81e-6),7:(1.669e-6,4.89e-7)}
w=field(.1); w=w-w[0,0]+1.506
for n,(x,s) in a.items(): im=12*n*n*(np.cos(n*q)[:,None]*np.exp(-n*w)).mean(); print(f'  n={n}  a_n={x:.3e}({s:.0e})  image {im:.3e}  ratio {x/im:.3f} +- {s/im:.3f}')
print('candidate rates')
for h in (.1,.25,.5,1.):
    r,c=C(h); ch=lambda k:np.cosh(np.outer(np.atleast_1d(k),r)); m=c.sum(); ks=np.linspace(0,m,121)
    W=ch(ks)@c@ch(ks).T
    def xi(v):
        x=sorted(map(abs,v)); return (ks[:,None]*x[0]+ks[None,:]*x[1]+W*x[2]).max()
    d=xi((1,1,0)); e=np.eye(3)
    th=min(minimize(lambda t:xi((t[0],t[1],0))+xi((t[0]-1,t[1],0))+xi((t[0],t[1]-1,0)),x0,method='Nelder-Mead',options=dict(xatol=1e-4,fatol=1e-6)).fun for x0 in ((.2,.2),(.45,.45)))
    print(f'  h={h}: m={m:.4f} d={d:.4f} (d/m={d/m:.3f}) xi111={xi((1,1,1)):.4f} Theta={th:.4f} 2m={2*m:.4f}')
print("Third harmonic taken from a 7x3 section (band7x3.txt), other harmonics from 5x5:")
D=defaultdict(dict)
for l in open('../data/band7x3.txt'):
    f=l.split()
    if f[2]!='cyl': D[float(f[1])][int(f[2]),int(f[3])]=float(f[4])
for h in (.25,.5,1.):
    w=np.array([[D[h][min(a,7-a),min(b,3-b)] for b in range(3)] for a in range(7)]); c7=np.fft.fft2(w).real/21; r,c=C(h)
    add=lambda x,y:2*np.cos(3*x)*(c7[3,0]+2*c7[3,1]*np.cos(y)); Q1,Q2=np.meshgrid(q,q,indexing='ij')
    W=field(h)+add(Q1,Q2)+add(Q2,Q1); W+=field(h)[0,0]-W[0,0]
    out=[]
    for n in (2,3): im=6/n*(np.cos(n*q)[:,None]*np.exp(-n*W)).mean(); out.append(f'n={n}: {pF[h,n][0]/im:.4f}')
    print(f'  h={h}: c30={c7[3,0]:.2e} c31={c7[3,1]:.2e}; check c20 7x3/5x5 = {c7[2,0]/c[4,2]:.3f};  (p_F-P)/image', '  '.join(out))

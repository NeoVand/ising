"""Checks for tex/zero_field_proof.tex.
(1) FK identity: Z_antiperiodic/Z_periodic = P(no cluster contains a cycle of odd vertical winding), full enumeration.
(2) even-sector gap >= 2 * odd-sector gap, exact 3x3 layers (and rings).
(3) the theorem itself at h=0: p_n-P against (3/n) int e^{-n w}, P from the high-temperature series, w from section spectra."""
import numpy as np, itertools, subprocess, sys
from fractions import Fraction as F
def fk(V,E,seam,K):
    v=np.exp(2*K)-1; per=no=0.
    for st in itertools.product((0,1),repeat=len(E)):
        par=list(range(V)); s=[0]*V; bad=set(); k=V
        def find(x):
            p=0
            while par[x]!=x: p^=s[x]; x=par[x]
            return x,p
        for on,(a,b),i in zip(st,E,range(len(E))):
            if on:
                (ra,pa),(rb,pb)=find(a),find(b); t=pa^pb^(i in seam)
                if ra==rb:
                    if t: bad.add(ra)
                else: par[ra]=rb; s[ra]=t; k-=1
        w=v**sum(st)*2**k; per+=w
        if not bad: no+=w
    def Z(sgn): return sum(np.exp(K*sum(x[a]*x[b]*(sgn if i in seam else 1) for i,(a,b) in enumerate(E))) for x in itertools.product((1,-1),repeat=V))
    return Z(-1)/Z(1), no/per
for name,V,E,seam in (('ring of 4',4,[(0,1),(1,2),(2,3),(3,0)],{3}),('2x2x3 torus (single transverse bonds)',12,[(3*c+z,3*c+(z+1)%3) for c in range(4) for z in range(3)]+[(3*a+z,3*b+z) for a,b in ((0,1),(2,3)) for z in range(3)],{2,5,8,11})):
    a,b=fk(V,E,seam,.35); print(f'{name}: ratio {a:.12f}  FK probability {b:.12f}')
def gaps(edges,N,K):
    s=np.arange(1<<N); x=1-2*((s[:,None]>>np.arange(N))&1); H=K*sum(x[:,a]*x[:,b] for a,b in edges); d=np.exp(H/2); T=d[:,None]*np.exp(K*(x@x.T))*d; m=1<<(N-1); fl=(1<<N)-1-np.arange(m)
    ev=np.linalg.eigvalsh(T[:m,:m]+T[:m][:,fl])[::-1]; od=np.linalg.eigvalsh(T[:m,:m]-T[:m][:,fl])[::-1]; return -np.log(od[0]/ev[0]),-np.log(ev[1]/ev[0])
sq=[(3*i+j,3*((i+1)%3)+j) for i in range(3) for j in range(3)]+[(3*i+j,3*i+(j+1)%3) for i in range(3) for j in range(3)]
for K in (.05,.1,.15,.2,.2217,.3): o,e=gaps(sq,9,K); print(f'3x3 layer K={K}: odd gap {o:.5f}, even gap {e:.5f}, even/(2 odd) = {e/2/o:.4f} (>=1)')
for K in (.2,.4,.6): o,e=gaps([(i,(i+1)%8) for i in range(8)],8,K); print(f'ring of 8 K={K}: even/(2 odd) = {e/2/o:.4f}')
H="0 3 22 375/2 1980 24044 319170 18059031/4 201010408/3 5162283633/5 16397040750 266958797382 4437596650548 525549581866326/7 6448284363491202/5 179577198475709847/8 395251648062268272".split()
def run(K,a,b):
    o=subprocess.run([sys.argv[1],str(K),'0',str(a),str(b),'8','1','1'],capture_output=True,text=True).stdout.split('\n'); r={'g':{}}
    for l in o:
        w=l.split()
        if w and w[0]=='cyl': r['c']=float(w[1])
        elif w and w[0]=='gap': r['g'][int(w[1]),int(w[2])]=float(w[3])
        elif w and w[0]=='U4': r['U']=float(w[1])
    return r
q=2*np.pi*np.arange(96)/96
for K in (.08,.11,.14):
    t=np.tanh(K)**2; P=np.log(2)+3*np.log(np.cosh(K))+sum(float(F(h))*t**(i+1) for i,h in enumerate(H)); r=run(K,4,4); p=r['c']+np.log1p(r['U'])/64
    for s in ((4,4),(5,4)):
        g=(r if s==(4,4) else run(K,*s))['g']; f=lambda x,y:g.get((x,y),g.get((y,x))); w=np.array([[f(min(x,s[0]-x),min(y,s[1]-y)) for y in range(s[1])] for x in range(s[0])]); c=np.fft.fft2(w).real/w.size
        h=lambda L:(np.arange(-(L//2),L//2+1),np.where((L%2==0)&(abs(np.arange(-(L//2),L//2+1))==L//2),.5,1.)); (ra,fa),(rb,fb)=h(s[0]),h(s[1]); W=np.cos(np.outer(q,ra))@(fa[:,None]*fb*c[np.ix_(ra%s[0],rb%s[1])])@np.cos(np.outer(q,rb)).T
        print(f'K={K} h=0 n=4: p_n-P={p-P:.6e}, dispersion {s}: exact/integral={(p-P)/(3/4*np.exp(-4*W).mean()):.4f}, m={W[0,0]:.4f}')

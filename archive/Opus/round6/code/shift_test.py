"""Direct small-size test of Theorem 1 (all shifts) and of the band formula of Theorem 2, from the round-4 spectra.
d_n(w) = 1-(1+U_{2w}(2n))/(1+U_w(n))^2 on an n x n section, n=4, with two levels per momentum (third level negligible, bounded below).
Compared with 2 n^2 int exp(-n omega) cos(q.w), omega = trigonometric interpolation of the 5x5 lowest levels (never of pressures)."""
import numpy as np,os
R=os.path.dirname(os.path.abspath(__file__))+'/../../round4/data/'; D={}
for f in ('fresh_small.txt','fresh_5x5.txt'):
    for l in open(R+f):
        w=l.split()
        if l[0]=='#': c=D.setdefault((w[4],w[5],int(w[7]),int(w[8])),{})
        elif w and w[0]=='gap': c[int(w[1]),int(w[2])]=[float(w[3])]+([float(w[4])] if w[4]!='res' else [])
def tab(g,L): return [[g.get((min(x,L-x),min(y,L-y))) or g[min(y,L-y),min(x,L-x)] for y in range(L)] for x in range(L)]
n=4
for K,h in (('0.15','0.4'),('0.18','0.3'),('0.26','0.3')):
    G=tab(D[K,h,4,4],4)
    # for momenta with q != -q the solver lists the degenerate partner at -q as 'second level': drop it (it is counted at -q)
    G=[[G[a][b] if a%2==0 and b%2==0 else G[a][b][:1] for b in range(4)] for a in range(4)]; q4=2*np.pi*np.arange(4)/4
    def U(w,t): return sum(np.cos(q4[a]*w[0]+q4[b]*w[1])*sum(np.exp(-t*e) for e in G[a][b]) for a in range(4) for b in range(4))
    e5=np.array([[c[0] for c in r] for r in tab(D[K,h,5,5],5)]); co=np.fft.fft2(e5).real/25; k=np.array([0,1,2,-2,-1]); q=2*np.pi*np.arange(80)/80; C=np.exp(1j*np.outer(q,k)); om=(C@co@C.T).real
    print(f'K={K} h={h} n=4  U(4)={U((0,0),4):.6e} (independent full trace: see fresh_small.txt)  e^(-mn)={np.exp(-4*e5[0,0]):.2e}   scale of a second level, 16*2*exp(-n*E2(0))={32*np.exp(-4*D[K,h,4,4][0,0][1]):.1e}')
    for w in ((0,0),(1,0),(1,1),(2,0),(2,1),(2,2)):
        d=1-(1+U((2*w[0],2*w[1]),8))/(1+U(w,4))**2; I=2*16*(np.exp(-4*om)*np.cos(np.add.outer(q*w[0],q*w[1]))).mean(); grid=2*sum(np.exp(-4*G[a][b][0])*np.cos(q4[a]*w[0]+q4[b]*w[1]) for a in range(4) for b in range(4))
        al=sum(2*16*(np.exp(-4*om)*np.cos(np.add.outer(q*(w[0]+4*i),q*(w[1]+4*j)))).mean() for i in(-1,0,1) for j in(-1,0,1))
        print(f'   w={w}: exact d={d:.6e}  integral={I:.6e} (ratio {d/I:.3f})  absolute error/d(0) ={(d-I)/(1-(1+U((0,0),8))/(1+U((0,0),4))**2):+.4f}   integral with images={al:.6e} (ratio {d/al:.4f})')

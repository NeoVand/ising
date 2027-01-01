"""Absolute amplitude at parameter points not used in earlier rounds.
Inputs: layer spectra (fresh_small.txt, fresh_5x5.txt), and P from the 34-row high-field series, whose omitted tail is at most
exp(-70h)/(35(1-exp(-2h))) (Lee-Yang moment bound, independent of K). Mass and dispersion come from transfer gaps only, never from pressures.
Columns: exact p_n-P, one-mode integral, leading term, leading+c1, rectangular estimator Phat, momentum sum E_n."""
from pathlib import Path
import numpy as np, csv
from decimal import Decimal as Dc, getcontext
getcontext().prec=70
B={}
for r in csv.DictReader(open(Path(__file__).resolve().parents[3] / 'references/ising-lean/data/b_nk_n1_to_34.csv')): B.setdefault(int(r['n']),{})[int(r['k'])]=int(r['b_nk'])
def P34(K,h):
    K,h=Dc(K),Dc(h); y=(-4*K).exp(); E=[Dc(1)]+[2*((1-y)/4)**n*sum(b*y**k for k,b in B[n].items()) for n in range(1,35)]  # E[c^n], c=cos^2(theta/2)
    s=3*K+h; T=[[1],[-1,2]]
    for j in range(2,35): p=[0]+[2*c for c in T[-1]]; q=[0]+[4*c for c in T[-1]]; r=[-2*c for c in T[-1]]+[0]; z=T[-2]+[0,0]; T.append([a+b-c for a,b,c in zip(q,r,z)])
    for j in range(1,35): s-=(-2*h*j).exp()/j*sum(c*E[i] for i,c in enumerate(T[j]))
    return s, (-70*h).exp()/(35*(1-(-2*h).exp()))
D={}; cur=None
import os
for f in ('data/fresh_small.txt','data/fresh_5x5.txt'):
    for l in open(f) if os.path.exists(f) else []:
        w=l.split()
        if l[0]=='#': cur=(w[4],w[5],int(w[7]),int(w[8])); D[cur]={'g':{}}
        elif w and w[0]=='cyl': D[cur]['cyl']=float(w[1])
        elif w and w[0]=='gap': D[cur]['g'][int(w[1]),int(w[2])]=(float(w[3]),float(w[4]) if w[4]!='res' else np.nan)
        elif w and w[0] in('U4','U8'): D[cur][w[0]]=float(w[1])
def table(e,i=0):
    a,b=e['shape']; g=e['g']; f=lambda x,y:g.get((x,y)) or g.get((y,x)); return np.array([[f(min(x,a-x),min(y,b-y))[i] for y in range(b)] for x in range(a)])
for k in D: D[k]['shape']=k[2:]
def full3(K,h):   # all 512 levels
    s=np.arange(512); x=1-2*((s[:,None]>>np.arange(9))&1); at=lambda i,j:(i%3)*3+j%3
    H=K*sum(x[:,at(i,j)]*(x[:,at(i+1,j)]+x[:,at(i,j+1)]) for i in range(3) for j in range(3))+h*x.sum(1); d=np.exp(H/2)
    e=np.linalg.eigvalsh(d[:,None]*np.exp(K*(x@x.T))*d)[::-1]; r=e[1:]/e[0]; return np.log(e[0])/9,(r**3).sum(),(r**6).sum()
q=2*np.pi*(np.arange(64))/64
def interp(w):
    a,b=w.shape; c=np.fft.fft2(w).real/(a*b)
    har=lambda L:(np.arange(-(L//2),L//2+1),np.where((L%2==0)&(abs(np.arange(-(L//2),L//2+1))==L//2),.5,1.)); (ra,fa),(rb,fb)=har(a),har(b)
    C=fa[:,None]*fb*c[np.ix_(ra%a,rb%b)]; C=(C+C.T)/2 if a==b else C
    return ra,rb,C
def law(w,n):
    ra,rb,C=interp(w); W=np.cos(np.outer(q,ra))@C@np.cos(np.outer(q,rb)).T; m=C.sum(); Hx=-(ra**2)@C.sum(1); Hy=-(rb**2)@C.sum(0)
    lead=3/(2*np.pi*n*n*np.sqrt(Hx*Hy))*np.exp(-n*m)
    D4=3*((ra**4)@C.sum(1)/Hx**2+(rb**4)@C.sum(0)/Hy**2)+6*((ra**2)@C@(rb**2))/(Hx*Hy)
    return 3/n*np.exp(-n*W).mean(), lead, lead*(1-D4/(24*n)), m, Hx, Hy, -D4/24
pts=sorted({k[:2] for k in D},key=lambda t:(float(t[0]),-float(t[1])))
for K,h in pts:
    P,err=P34(K,h); Pf=float(P); print(f'\nK={K} h={h}: P34={P:.15f} omitted tail <= {err:.1e}')
    secs=[k for k in D if k[:2]==(K,h) and len(D[k]['g'])>=(k[2]//2+1)*(k[3]//2+1)-(k[2]==k[3])*{3:1,4:3,5:3}[k[3]]]
    for k in secs: g=D[k]['g']; print(f'   section {k[2]}x{k[3]}: mass {g[0,0][0]:.6f}  second gap at zero momentum {g[0,0][1]:.4f}')
    best=max(secs,key=lambda k:(min(k[2:]),k[2]*k[3])); 
    for n in (3,4,5):
        key=(K,h,n,n)
        if key not in D or 'cyl' not in D[key] or len(D[key]['g'])<{3:3,4:6,5:6}[n]: continue
        if n==3: cyl,U,U2=full3(float(K),float(h))
        elif n==4: cyl,U,U2=D[key]['cyl'],D[key]['U4'],D[key]['U8']
        else:
            cyl=D[key]['cyl']; lead=np.exp(-5*table(D[key])); U=lead.sum(); om=np.exp(-5*1.8*D[key]['g'][0,0][0]); U2=np.exp(-10*table(D[key])).sum()
        ex=cyl+np.log1p(U)/n**3-Pf; hat=cyl-2*np.log1p(U)/n**3+1.5*np.log1p(U2)/n**3-Pf; E=cyl-2*np.exp(-n*table(D[key])).sum()/n**3-Pf
        note='' if n<5 else f'  [omitted levels left out; one at 1.8 m would add {om/U:.1e} relative]'
        for s in ([best] if best==(K,h,4,4) else [(K,h,4,4),best]):
            I,L,L1,m,Hx,Hy,c1=law(table(D[s]),n); print(f'   n={n} p_n-P={ex:.6e}  dispersion {s[2]}x{s[3]}: exact/integral={ex/I:.4f}  exact/leading={ex/L:.3f}  exact/(leading+c1)={ex/L1:.3f} (c1={c1:.2f}) | Phat-P={hat:+.2e} E-P={E:+.2e}{note}'); note=''
    m4,m5=[D[(K,h,*s)]['g'][0,0][0] if (K,h,*s) in D and D[(K,h,*s)]['g'] else np.nan for s in ((4,4),(5,5))]; w=law(table(D[best]),4)
    print(f'   mass used {w[3]:.6f} (change 4x4 to 5x5: {m5-m4:+.1e}); J^-1 = {w[4]:.5f},{w[5]:.5f} from {best[2]}x{best[3]}, {law(table(D[(K,h,4,4)]),4)[4]:.5f} from 4x4')

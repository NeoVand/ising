"""Reads Lanczos coefficients from false_vacuum.cpp; prints E_j, spin fractions and L(t). Then identifies the lowest level
by its magnetisation, using Hellmann-Feynman on the authors' table of log(lambda_0), E1, E2."""
import subprocess,sys,numpy as np,csv,os
exe=sys.argv[1]; K=repr(float(.5*np.log(7/4))); here=os.path.dirname(os.path.abspath(__file__))
def run(n,h,M):
    o=subprocess.run([exe,str(n),K,str(h),str(M)],capture_output=True,text=True).stdout.splitlines(); c=np.array([list(map(float,l.split())) for l in o[1:]])
    e,U=np.linalg.eigh(np.diag(c[:,0])+np.diag(c[1:,1],1)+np.diag(c[1:,1],-1)); return o[0],e[::-1],(U[0]**2)[::-1]
for h in map(float,sys.argv[2:]):
    head,e,f=run(5,h,26); i=[k for k in range(len(e)) if f[k]>1e-14]; E=-np.log(e[i]); f=f[i]
    # merge Lanczos copies of one level (no reorthogonalisation)
    s=np.r_[0,np.where(np.diff(E)>1e-5)[0]+1]; E=E[s]; f=np.add.reduceat(f,s)
    L=lambda t:f[0]/np.sum(f*np.exp(-t*(E-E[0])))
    print(head); print(' h',h,'E',E[:3].round(8),'f',f[:3].round(8),' L(5),L(42),L(43)=',[round(L(t),5) for t in (5,42,43)],' first t with L>=1/2:',next((t for t in range(200) if L(t)>=.5),None),' corr(43)/corr(0)=%.3g'%np.sum(f*np.exp(-43*E)),flush=True)
if len(sys.argv)>2: sys.exit()
R=[{k:float(v) for k,v in r.items()} for r in csv.DictReader(open(here+'/../../../research/field/journal/layers/diagnostics.csv'))]
for n in (3,4,5):
    r=sorted((x for x in R if x['n']==n),key=lambda x:x['h']); H=np.array([x['h'] for x in r]); ll=np.array([x['loglam'] for x in r]); A=n*n
    E1=np.array([x['E1'] for x in r]); E2=np.array([x['E2'] for x in r]); g=np.array([x['gap'] for x in r]); k=np.argmin(np.where(H>.01,g,9))
    for t in (0.01,0.022,0.032,0.042,0.045,0.06,0.08,0.12,0.2):
        i=np.argmin(abs(H-t)); d=lambda y:(y[i+1]-y[i-1])/(H[i+1]-H[i-1]); M0=d(ll)/A
        print(f'n={n} h={H[i]:.4f} hA={H[i]*A:.3f} M0={M0:.4f} M(level1)={M0-d(E1)/A:+.4f} M(level2)={M0-d(E2)/A:+.4f}  E1={E1[i]:.4f} 2hA*M0={2*H[i]*A*M0:.4f} E2={E2[i]:.4f} f1={r[i]["f1"]:.4f}')
    print(f'   smallest gap at h={H[k]:.4f}, hA={H[k]*A:.3f}, gap={g[k]:.5f}, E1={E1[k]:.4f}')

"""Parameter-free prediction of the paper's own Monte Carlo winding probabilities at h=0.10 (Section K.3).
q_i -> 1-exp(-2W), W ~ U(n) = n^2 <e^{-n w(q)}>; w from the 5x5 section. Also exact n=3,4,5 one-section band sums."""
import sys,numpy as np
MB=float(sys.argv[2]) if len(sys.argv)>2 else None; sys.argv=sys.argv[:2]
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()): exec(open('images.py').read())
mc={3:(.08482,.00032),4:(.01399,.00013),5:(.002933,.000054),6:(.0006948,.0000059),7:(.0001627,.0000029)}
q,w,C=bulk(.1)
if MB: w=w+(MB-w[0,0]); print('band shifted rigidly to bulk mass',MB)
print('n  q_i(MC)          bulk-band prediction  pred/MC    same-section band sum  ratio')
pred={}
for n in range(3,8):
    U=n*n*np.exp(-n*w).mean(); W=np.log1p(U)-.5*np.log1p(n*n*np.exp(-2*n*w).mean()); p=1-np.exp(-2*W); pred[n]=p
    s=''
    if n<=5:
        g=full(n,.1); B=np.exp(-n*g).sum(); B2=np.exp(-2*n*g).sum(); pp=1-np.exp(-2*np.log1p(B)+np.log1p(B2)); s=f'{pp:.6f}  {pp/mc[n][0]:.4f}'
    print(f'{n}  {mc[n][0]:.7f}({mc[n][1]:.7f})  {p:.7f}  {p/mc[n][0]:.4f}+-{mc[n][1]/mc[n][0]:.4f}   {s}')
print('log slopes: n, MC single-axis slope (paper), image-law slope, naive m, ln((n+1)/n)')
for n,sl in ((3,1.80248),(4,1.56203),(5,1.44018),(6,1.45176)): print(n,sl,round(np.log(pred[n]/pred[n+1]),4) if n+1 in pred else '',round(w[0,0],4),round(np.log((n+1)/n),4))

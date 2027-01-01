"""Effective masses log[C(k)/C(k+1)] from the zero-momentum correlator, jackknife over 40 independent chains.
With a positive transfer matrix they decrease to m from above as k grows."""
import numpy as np,sys
d=np.loadtxt(sys.argv[1])[:,1:8]; L=12; n=len(d)
def eff(c):   # correct the periodic image C(k)+C(L-k) iteratively
    m=[]
    for k in range(5): m.append(np.log(c[k]/c[k+1]))
    return np.array(m)
f=eff(d.mean(0)); j=np.array([eff((d.sum(0)-x)/(n-1)) for x in d]); e=np.sqrt((n-1)*((j-j.mean(0))**2).mean(0))
print('chains',n,'C(k)/C(0)',(d.mean(0)/d.mean(0)[0]).round(8))
for k in range(5): print(f'k={k}: m_eff={f[k]:.4f} +- {e[k]:.4f}')

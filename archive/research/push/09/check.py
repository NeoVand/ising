# /// script
# dependencies = ["numpy"]
# ///
"""Finite identities only. Run uv run check.py with assertions enabled."""
import itertools
import numpy as np
for n in (2,3):
    A=n*n
    spin=np.array(list(itertools.product((-1.,1.),repeat=A)))
    s=spin.reshape(-1,n,n)
    e=(s*(np.roll(s,1,1)+np.roll(s,1,2))).sum((1,2))
    B=spin.mean(axis=1)
    for k in (.28,.43):
        T=np.exp(k*(spin@spin.T+0.5*(e[:,None]+e[None,:])))
        w,U=np.linalg.eigh(T)
        w=w[::-1]; U=U[:,::-1]
        wn=(w/w[0])**n
        p=wn/wn.sum()
        rhs=(p**3).sum()-(p**2).sum()+.25
        assert abs(rhs-(p*(p-.5)**2).sum())<1e-12
        D=U[:,:2]
        bD=B[:,None]*D
        C=D.T@bD
        q=bD-D@C
        assert abs((q*q).sum()-((bD*bD).sum()-(C*C).sum()))<1e-12
        assert np.max(np.abs(np.diag(C)))<1e-8
        for a in (.01,.05):
            X=np.exp(.5*a*B)
            H=T*X[:,None]*X[None,:]
            z=np.linalg.eigvalsh(H)[::-1]/w[0]
            assert np.all(z<=np.exp(a)*w/w[0]+1e-12)
            assert np.all(z>=np.exp(-a)*w/w[0]-1e-12)
            t=(z/z[0])**n
            r=(t*t).sum()/t.sum()**2
            R=(1+t[1]**2)/(1+t[1])**2
            assert abs(r-R)<=3*t[2:].sum()+1e-12
            print(f'n={n} K={k} s={a} concentration={rhs:.5e} |B01|={abs(C[0,1]):.7f} leakage={(q*q).sum():.6g} remainder={t[2:].sum():.6g} purity_error={abs(r-R):.6g}')

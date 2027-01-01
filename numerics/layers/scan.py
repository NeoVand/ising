# /// script
# dependencies = ["numpy>=2.0", "scipy>=1.15", "threadpoolctl"]
# ///
"""Symmetric transfer on a periodic layer. No dense transfer matrix is formed."""
import os
for thread in ('OMP_NUM_THREADS','VECLIB_MAXIMUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[thread]='1'
from pathlib import Path
import csv
from math import log
from itertools import product
from functools import lru_cache
import numpy as np
from scipy.sparse.linalg import eigsh,LinearOperator
from threadpoolctl import threadpool_limits
root=Path(__file__).resolve().parent
cold=.5*log(7/4)
warm=.5*log(3/2)
def translated(n,x,a,b):
    y=np.zeros_like(x)
    for i,j in product(range(n),repeat=2):
        y|=((x>>(i*n+j))&1)<<(((i+a)%n)*n+(j+b)%n)
    return y
class Layer:
    def __init__(self,n):
        self.n=n
        x=self.x=np.arange(2**(n*n),dtype=np.int32)
        self.dx=translated(n,x,1,0)
        self.dy=translated(n,x,0,1)
        self.walls=np.bitwise_count(self.dx^x)+np.bitwise_count(self.dy^x)
        self.minus=n*n-np.bitwise_count(x)
        # Every spin configuration is a translate of its orbit minimum.
        rep=x.copy()
        for _ in range(n-1): rep=np.minimum(rep,rep[self.dx])
        for _ in range(n-1): rep=np.minimum(rep,rep[self.dy])
        self.rep0=x[rep==x]
        self.weights=np.bincount(rep,minlength=len(x))
        self.reps=rep
        self.translations={(i,j):translated(n,self.rep0,i,j) for i,j in product(range(n),repeat=2)}
    @lru_cache(None)
    def sector(self,r,s):
        n=self.n
        ok=np.ones(len(self.rep0),dtype=bool)
        for (i,j),y in self.translations.items():
            if (r*i+s*j)%n: ok&=y!=self.rep0
        rep=self.rep0[ok]
        norm=np.sqrt(self.weights[rep])
        idx=np.zeros(len(self.x),dtype=np.int32)
        typ=complex if (r or s) else float
        phase=np.zeros(len(self.x),dtype=typ)
        roots=np.exp(2j*np.pi*np.arange(n)/n) if r or s else np.ones(n)
        roots[np.abs(roots.real)<1.e-14]-=roots.real[np.abs(roots.real)<1.e-14]
        if typ==complex: roots.imag[np.abs(roots.imag)<1.e-14]=0
        for (i,j),y in self.translations.items():
            idx[y[ok]]=np.arange(len(rep))
            phase[y[ok]]=roots[(r*i+s*j)%n]/norm
        spin=sum(roots[(r*i+s*j)%n]*(2*((self.x>>(i*n+j))&1)-1)
                 for i,j in product(range(n),repeat=2))/n
        return rep,norm,idx,phase,spin,typ
    def solve(self,K,h,q=(0,0),ground=None,seed=15):
        n=self.n
        diag=np.exp(-float(K)*self.walls-h*self.minus)
        c=np.exp(-2*K)
        rep,norm,idx,phase,spin,typ=self.sector(*q)
        def lift(v):
            return v[idx]*phase
        def act(a):
            a=diag*a
            for i in range(n*n):
                b=a.reshape(-1,2,1<<i)
                x=b[:,0,:]; y=b[:,1,:]
                t=c*x
                x+=c*y
                y+=t
            return a*diag
        def mv(v):
            return act(lift(v))[rep]*norm
        d=len(rep)
        rng=np.random.default_rng(seed)
        v0=rng.normal(size=d)
        if typ==complex: v0=v0+1j*rng.normal(size=d)
        op=LinearOperator((d,d),matvec=mv,dtype=typ)
        val,vec=eigsh(op,k=4,which='LA',tol=2.e-14,v0=v0,ncv=20)
        order=np.argsort(-val)
        val=val[order]
        full=np.column_stack([lift(v) for v in vec.T[order]])
        residual=max(np.linalg.norm(act(v)-u*v)/u for u,v in zip(val,full.T))
        gram=np.max(np.abs(full.T.conj()@full-np.eye(4)))
        trans=max(np.max(np.abs(full[perm]-np.exp(2j*np.pi*m/n)*full))
                  for m,perm in zip(q,[self.dx,self.dy]))
        val=val[:3] if q!=(0,0) else val
        full=full[:,:3] if q!=(0,0) else full
        if q==(0,0):
            ground=(val[0],full[:,0])
            val=val[1:]
            full=full[:,1:]
        top,g=ground
        energies=-np.log(val/top)
        msg=spin*g
        msg-=np.vdot(g,msg)*g
        var=np.vdot(msg,msg).real
        overlaps=np.abs(full.conj().T@msg)**2
        assert max(residual,gram,trans)<2.e-11
        assert all(energies>0) and sum(overlaps)<=var*(1+1.e-12)
        ratio=np.exp(-n*(energies[1]-energies[0]))
        row=[n,K,h,*q,d,log(top)+(3*K+h)*n*n,*energies,energies[1]-energies[0],
             ratio,var,*overlaps,*list(overlaps/var),residual,gram,trans]
        return row,ground
def scan():
    names='n K h qx qy dim loglam E1 E2 E3 gap ratio var A1 A2 A3 f1 f2 f3 residual gram trans'.split()
    ref=np.genfromtxt(root.parent/'sectors.csv',delimiter=',',names=True)
    for n in [3,4]:
        layer=Layer(n)
        with open(root/f'n{n}.csv','w') as fh:
            out=csv.writer(fh)
            out.writerow(names)
            for K in [cold,warm]:
                grid=set(np.arange(136)/500) if K==cold else set()
                grid.update([0.,.05,.25])
                hcheck=ref['h'][ref['K']==K]
                if n==3: grid.update(hcheck)
                for h in sorted(grid):
                    line,ground=layer.solve(K,h)
                    out.writerow(line)
                    if h in [0,.05,.14,.25]: print(n,K,h,'E1 E2',line[7:9],'weights',line[16:18],flush=True)
                    if h in [0,.05,.14,.25] or (n==3 and h in hcheck):
                        right,_=layer.solve(K,h,(1,0),ground)
                        # Exchanging the layer axes carries a q10 vector to q01.
                        check,_=layer.solve(K,h,(0,1),ground,seed=73)
                        assert np.max(abs(np.subtract(right[7:9],check[7:9])))<1.e-11
                        out.writerow(right)
                        if n==3 and h in hcheck:
                            r=ref[(ref['h']==h)&(ref['K']==K)][0]
                            for name,row in [('00',line),('10',right)]:
                                for j in (1,2):
                                    assert abs(r[f"E{j}{name}"]-row[6+j])<1.e-11,(name,j,h,row[6+j],r[f"E{j}{name}"])
                    fh.flush()
if __name__=='__main__':
    with threadpool_limits(limits=1): scan()

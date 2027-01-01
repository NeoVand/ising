# /// script
# dependencies = ["numpy>=2.0", "scipy>=1.15", "threadpoolctl"]
# ///
"""Invariant subspace of all translations and square symmetries, NOT all q=0."""
from scan import np,root,cold,csv,eigsh,LinearOperator,threadpool_limits
from math import comb,exp,log
from ctypes import CDLL,c_int
from tempfile import TemporaryDirectory
from subprocess import run
from time import perf_counter
from sys import platform
import argparse
class Trivial:
    def __init__(self,lib,n):
        ptr=np.ctypeslib.ndpointer(dtype=np.float64,ndim=1,flags="C_CONTIGUOUS")
        count=getattr(lib,'count'+str(n))
        count.restype=c_int
        d=self.d=count()
        print('n',n,'orbit count',d,flush=True)
        self.n=n
        obs=getattr(lib,'obs'+str(n))
        obs.argtypes=[ptr,ptr,ptr]
        obs.restype=None
        self.minus=np.empty(d)
        self.wall=np.empty(d)
        self.norm=np.empty(d)
        obs(self.minus,self.wall,self.norm)
        assert abs(self.norm@self.norm-2**(n*n))<1.e-6
        self.spin=(n*n-2*self.minus)/n
        self.act=getattr(lib,'apply'+str(n))
        self.act.argtypes=[ptr,ptr,ptr]
        self.act.restype=None
    def walsh(self,K):
        # Every homogeneous Walsh polynomial of order j is a vertical eigenvector.
        N=self.n*self.n
        x=exp(-2*K)
        coeff=np.array([comb(N,j)*x**j for j in range(N+1)])
        norm=(1+x)**N
        error=0.
        test=np.empty(self.d)
        for j in range(N+1):
            poly=np.array([sum((-1)**l*comb(k,l)*comb(N-k,j-l) for l in range(j+1))
                           for k in range(N+1)])
            vec=poly[self.minus.astype(int)]*self.norm
            vec/=np.linalg.norm(vec)
            self.act(coeff,vec,test)
            eigen=(1-x)**j*(1+x)**(N-j)
            error=max(error,np.linalg.norm(test-eigen*vec)/norm)
        print('Walsh operator-scaled residual',error,flush=True)
        assert error<2.e-13
        return error
    def solve(self,K,h,seed=31,verify=False,measure=False):
        d,n=self.d,self.n
        N=n*n
        diag=np.exp(-K*self.wall-h*self.minus)
        coeff=np.array([comb(N,j)*exp(-2*K*j) for j in range(N+1)])
        def mv(x):
            y=np.empty(d)
            self.act(coeff,diag*x,y)
            return diag*y
        gen=np.random.default_rng(seed)
        v0=gen.normal(size=d)
        x=gen.normal(size=d)
        z1=np.dot(x,mv(v0));z2=np.dot(mv(x),v0)
        sym=abs(z1-z2)/max(abs(z1),abs(z2),1)
        op=LinearOperator((d,d),matvec=mv,dtype=float)
        k=min(4,d-1)
        val,vec=eigsh(op,k=k,which='LA',ncv=min(14,d),tol=5.e-14,v0=v0)
        order=np.argsort(-val)
        val,vec=val[order],vec[:,order]
        gram=np.max(abs(vec.T@vec-np.eye(k)))
        residual=max(np.linalg.norm(mv(v)-a*v)/a for a,v in zip(val,vec.T))
        assert max(residual,gram,sym)<2.e-10,(sym,residual,gram)
        assert val[-1]>0.
        g=vec[:,0]
        energies=-np.log(val[1:]/val[0])
        spin=self.spin*g
        spin-=g*(g@spin)
        var=spin@spin
        overlaps=abs(vec[:,1:].T@spin)**2
        gap=energies[1]-energies[0]
        assert sum(overlaps)<=var*(1+1.e-12)
        if measure:
            M=(vec[:,:3]**2).T@(self.spin/n)
            return [h,*M,*energies[:2],2*h*N*M[0],residual]
        if verify:
            # Compare visibility bounds against the direct connected correlator.
            # Scale at each step by λ₁ and re-center to prevent Perron leakage.
            y=spin.copy()
            f1,f2=overlaps[:2]/var
            with open(root/'separation.csv','w') as f:
                wr=csv.writer(f)
                wr.writerow(['n','K','h','r','share_lo','share','share_hi'])
                for r in range(51):
                    y-=g*(g@y)
                    share=overlaps[0]/(spin@y)
                    z=f1+f2*exp(-r*gap)
                    lo=f1/(z+(1-f1-f2)*exp(-r*(energies[2]-energies[0])))
                    hi=f1/z
                    assert lo-1.e-10<=share<=hi+1.e-10
                    wr.writerow([n,K,h,r,lo,share,hi])
                    y=mv(y)/val[1]
        return [n,K,h,d,log(val[0])+(3*K+h)*N,*energies,gap,exp(-n*gap),
                var,*overlaps,*list(overlaps/var),residual,gram,sym]
def scan(lib,mode):
    names='n K h dim loglam E1 E2 E3 gap ratio var A1 A2 A3 f1 f2 f3 residual gram sym'.split()
    t=perf_counter()
    with open(root/('trivial_'+mode+'.csv'),'w') as out:
        wr=csv.writer(out)
        wr.writerow(names)
        for n in [3,4,5]:
            obj=Trivial(lib,n)
            if mode=='test':
                obj.walsh(cold)
                if n==5:
                    obj.solve(cold,.042,seed=117,verify=True)
            if n<5:
                ref=np.genfromtxt(root/f'n{n}.csv',names=True,delimiter=',')
                ref=ref[(ref['qx']==0)&(ref['K']>.25)]
            grid={'test':[.02,.03,.04,.05,.06],'scan':np.arange(0,136)/500,
                  'fine':sorted(set(list(np.arange(1,31)/10000)+list(np.arange(390,481)/10000)))}[mode]
            for h in grid:
                row=obj.solve(cold,h)
                if n<5 and mode!="fine":
                    r=ref[ref['h']==h][0]
                    for j,name in enumerate(names):
                        if name in ['loglam','E1','E2','f1','f2','var']:
                            assert abs(row[j]-r[name])<1.e-10,(n,h,name,row[j],r[name])
                print(round(perf_counter()-t,2),n,h,*(round(y,7) for y in [row[5],row[6],row[8],row[14],row[15]]),flush=True)
                wr.writerow(row);out.flush()
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('mode',choices=['test','scan','fine','magnetization'],default='test',nargs='?')
    args=p.parse_args()
    with TemporaryDirectory() as tmp,threadpool_limits(limits=1):
        target=tmp+'/orbit.so'
        run(['c++','-std=c++17','-O3','-fPIC','-dynamiclib' if platform=='darwin' else '-shared',
             str(root/'orbit.cpp'),'-o',target],check=True)
        if args.mode=='magnetization':
            obj=Trivial(CDLL(target),5)
            with open(root/'magnetization.csv','w') as out:
                wr=csv.writer(out)
                wr.writerow("h M0 M1 M2 E1 E2 reversal residual".split())
                for h in [.01,.022,.042,.045,.06,.0433,.043,.0435,.044,.04,.047]:
                    row=obj.solve(cold,h,seed=247,measure=True)
                    print(row,flush=True)
                    wr.writerow(row)
                    out.flush()
        else:
            scan(CDLL(target),args.mode)

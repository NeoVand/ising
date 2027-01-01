# /// script
# dependencies = ["numpy>=2", "scipy>=1.15", "threadpoolctl"]
# ///
"""Independent n=5 check using direct transfer on 33,554,432 spin masks."""
import os
for t in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS','MKL_NUM_THREADS'):
    os.environ[t]='1'
from pathlib import Path
import sys,time,tempfile,csv,ctypes,math,subprocess
import numpy as np
from scipy.sparse.linalg import eigsh,LinearOperator
from threadpoolctl import threadpool_limits
base=Path(__file__).resolve().parent
K=.5*math.log(7/4)
def run(lib,h,out):
    t=time.perf_counter()
    start=lib.prepare
    act=lib.apply5
    spin=lib.getspin
    ptr=np.ctypeslib.ndpointer(dtype=np.float64,ndim=1,flags='C_CONTIGUOUS')
    start.argtypes=[ctypes.c_double,ctypes.c_double]
    spin.argtypes=[ptr]
    spin.restype=None
    act.argtypes=[ptr,ptr,ctypes.c_double,ctypes.c_int]
    act.restype=ctypes.c_double
    d=start(K,h)
    assert d==(2**25+24*2**5)//25
    print('field',h,'dimension',d,flush=True)
    step=0
    leakage=0.
    def mv(x,check=0):
        nonlocal step,leakage
        z=np.empty(d)
        err=act(np.ascontiguousarray(x),z,4/7,check)
        assert err<=1e-12
        leakage=max(leakage,err)
        step+=1
        if step<4 or step%5==0: print('operation',step,'time',time.perf_counter()-t,flush=True)
        if check: print('invariance error',err,flush=True)
        return z
    mat=LinearOperator((d,d),dtype=float,matvec=mv)
    vals,vec=eigsh(mat,k=4,which='LA',ncv=13,v0=np.random.default_rng(942).normal(size=d),tol=5e-12)
    vals=vals[::-1];vec=vec[:,::-1]
    g=vec[:,0]
    f=np.empty(d)
    spin(f)
    a=f*g
    a-=g*(g@a)
    var=a@a
    frac=np.abs(vec[:,1:].T@a)**2/var
    es=-np.log(vals[1:]/vals[0])
    print('energies',es,'fractions',frac,'var',var,flush=True)
    with open(base/'diagnostics.csv') as fp:
        ref=next(r for r in csv.DictReader(fp) if float(r['n'])==5 and float(r['h'])==h)
    results={'E1':es[0],'E2':es[1],'f1':frac[0],'f2':frac[1],'var':var,
             'loglam':math.log(vals[0])+25*(3*K+h)}
    diff=max(abs(v-float(ref[k])) for k,v in results.items())
    assert diff<1e-10
    residual=0.
    for i in range(4):
        r=np.linalg.norm(mv(vec[:,i],1)-vals[i]*vec[:,i])/vals[i]
        print('residual',i,r,flush=True)
        assert r<1e-10
        residual=max(residual,r)
    out.writerow([h,d,*results.values(),es[2],frac[2],diff,residual,leakage])
    if h==.25:
        sym=lib.symmetry
        sym.argtypes=[ptr,ctypes.c_int]
        sym.restype=ctypes.c_double
        with open(base/'independent_symmetry.csv','w') as fp:
            wr=csv.writer(fp)
            wr.writerow(['h','mode','rotation_90','reflection'])
            for i in range(4):
                wr.writerow([h,i,*[sym(np.ascontiguousarray(vec[:,i]),j) for j in range(2)]])
    if h!=.042: return
    with open(base/'separation.csv') as fp:
        reference=list(csv.DictReader(fp))
    y=a.copy()
    a1=frac[0]*var
    with open(base/'independent.csv','w') as fp:
        wr=csv.writer(fp)
        wr.writerow(['r','direct','reduced','difference'])
        for j in range(51):
            share=a1/(y@a)
            prior=float(reference[j]['share'])
            assert abs(share-prior)<1.e-10
            wr.writerow([j,share,prior,share-prior]);fp.flush()
            if j in (5,42,43): print('share',j,share,flush=True)
            if j<50:
                y=mv(y)/vals[1]
                y-=g*(g@y)
    print('seconds',time.perf_counter()-t,flush=True)
if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp,threadpool_limits(limits=1):
        path=tmp+'/full.so'
        subprocess.run(['c++','-std=c++17','-O3','-fPIC','-dynamiclib' if sys.platform=='darwin' else '-shared',
                        str(base/'independent.cpp'),'-o',path],check=True)
        lib=ctypes.CDLL(path)
        with open(base/'independent_spectrum.csv','w') as fp:
            out=csv.writer(fp)
            out.writerow('h dim E1 E2 f1 f2 var loglam E3 f3 max_difference residual leakage'.split())
            for h in [.042,.022,.0433,.02,.03,.04,.05,.06,0.,.25]:
                run(lib,h,out)
                fp.flush()

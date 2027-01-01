"""Band sum against the exact excited trace at h=0 (K<K_c): the one-particle sector saturates U(n)."""
import sys,os; from math import log; sys.dont_write_bytecode=True
R=os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..')); sys.path[:0]=[R+'/unified']
import numpy as np, field_spectrum as fs
K=float(sys.argv[1]); fs.K=K; G={}
for l in open(os.path.dirname(os.path.abspath(__file__))+'/../data/band_h0.txt'):
    f=l.split()
    if float(f[0])==K and f[3]!='cyl': G[int(f[1]),int(f[3]),int(f[4])]=float(f[5])
for n in (2,3,4):
    w=fs.spectrum(n,return_eigenvalues=True); U=((w[1:]/w[0]).clip(0)**n).sum(); B=0
    for a in range(n):
        for b in range(n):
            x,y=sorted((min(a,n-a),min(b,n-b))); B+=np.exp(-n*G[n,x,y])
    print(f'K={K} n={n} U={U:.6e} band/U={B/U:.5f}  U/n={U/n:.3e}',flush=True)

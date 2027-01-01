"""Theorem 1 in its second regime, h=0 and K<K_c, which the manuscript never tests numerically.
Bulk pressure from the published hot series through v^46; transfer spectra from the project's own reducer."""
import sys, os
from math import log, log1p, tanh, cosh
sys.dont_write_bytecode=True
R=os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..')); sys.path[:0]=[R+'/unified',R+'/research/dream',R+'/research']
import numpy as np, field_spectrum as fs, series_search as s
print('  K   n   p_n-P        p_nn2n-P     Phat-P       ratio(1/3)  gap     series tail ~')
for K in (.08,.11,.14):
    fs.K=K; v=tanh(K); A=[float(a) for a in s.HOT]; P=log(2)+3*log(cosh(K))+sum(a*v**(2*j) for j,a in enumerate(A))
    tail=A[-1]*v**46*(v/.2181)**2/(1-(v/.2181)**2)
    for n in (2,3,4):
        w=fs.spectrum(n,return_eigenvalues=True); r=w[1:]/w[0]; t=np.maximum(r,0)**n
        x,z=log1p(t.sum()),.5*log1p(t@t); c=(n*log(w[0]))/n**3-P; a,b=c+x/n**3,c+z/n**3
        print(f'{K:5} {n}  {a:.5e}  {b:.5e}  {3*b-2*a:+.4e}  {(a-b)/a:.6f}  {-log(r[0]):.4f}  {tail:.0e}',flush=True)

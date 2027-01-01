# /// script
# dependencies = ["numpy>=1.26"]
# ///
"""Finite diagnostics for signed transverse sector bounds, using all eigenvalues."""
import itertools
import numpy as np

def run(shape,K):
    n,m=shape
    S=np.array(list(itertools.product((-1.,1.), repeat=n*m)))
    V=S.reshape(-1,n,m)
    M=len(S)//2
    A=S[:M]@S[:M].T
    ntests=0
    maxima=[0.,0.]
    for sx,sy in itertools.product((1,-1), repeat=2):
        edge=np.zeros(len(S))
        for axis,eps in [(1,sx),(2,sy)]:
            U=V*np.roll(V,1,axis)
            if axis==1: U[:,0,:]*=eps
            else: U[:,:,0]*=eps
            edge+=U.sum(axis=(1,2))
        H=(edge[:M,None]+edge[None,:M])/2
        direct=np.exp(K*(H+A))
        flipped=np.exp(K*(H-A))
        e=np.linalg.eigvalsh(direct+flipped)
        o=np.linalg.eigvalsh(direct-flipped)
        L=e[-1]
        if (sx,sy)==(1,1):
            L0=L
            top=max(e[-2],o[-1])
        assert L<=L0*(1+1.e-12)
        ratios=(o[-1]/top,e[-2]*L/top**2)
        assert max(ratios)<1+1.e-11
        for i in range(2): maxima[i]=max(maxima[i],ratios[i])
        for length in [3,4,8,17]:
            E=sum((e[:-1]/L)**length)
            O=sum((o/L)**length)
            assert 1+E-O>0
            a=(np.log1p(E+O)+np.log1p(E-O))/2
            b=np.log1p(2*E+E**2-O**2)/2
            assert abs(a-b)<1e-10
            ntests+=1
    print(shape,K,'max odd and even ratios',*(format(v,'.8f') for v in maxima),'axial checks',ntests)
for shape in [(2,3),(3,3)]:
    for K in [.1,.2,.221654626,.35]:run(shape,K)

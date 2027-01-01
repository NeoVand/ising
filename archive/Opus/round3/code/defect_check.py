"""Two independent checks of the zero-field defect series  D = -2t^4-32t^6-430t^8-6256t^10-(290246/3)t^12 (crosscheck/README.md).
(a) full 512-state diagonalisation of the free 3x3 section against the box table, no series arithmetic;
(b) integrality: t d/dt of the implied band average  int log b = 2(D - F - 2 log cosh) must have integer coefficients,
    using the published cubic high-temperature series F = 3t^4+22t^6+187.5t^8+1980t^10+24044t^12."""
import numpy as np
from fractions import Fraction as Q
# free 3x3: sum over sub-boxes (4-x)(4-y)F_xy from boxes12.txt
F={(2,2):[0,-2,-24,-68,8,Q(2218,3)],(3,2):[0,0,-4,-160,-1244,-3508],(3,3):[0,0,0,-30,-2472,-38884]}
pred=[4*a+4*b+c for a,b,c in zip(F[2,2],F[3,2],F[3,3])]; print('predicted D(3x3) coefficients t^2..t^12:',*pred)
N=9; s=np.arange(512); x=1-2*((s[:,None]>>np.arange(N))&1)
E=[(i,i+1) for i in range(N) if i%3<2]+[(i,i+3) for i in range(6)]
H=sum(x[:,a]*x[:,b] for a,b in E)
had=np.array([[(-1)**bin(a&b).count('1') for b in range(512)] for a in range(512)])/512**.5; size=np.array([bin(i).count('1') for i in range(512)])
for t in (.06,.08,.1,.12):
    J=np.arctanh(t); d=np.exp(J*H/2); A=had@np.diag(d)@had; T=A@np.diag(t**size.astype(float))@A   # Walsh basis
    out=[]
    for p in (0,1):
        i=np.where(size%2==p)[0]; out.append(np.linalg.eigvalsh((T[np.ix_(i,i)]+T[np.ix_(i,i)].T)/2)[::-1])
    l0=out[0][0]; D=np.log(l0)+.5*np.log(out[1][:9]/l0/t).sum(); ser=sum(float(c)*t**(2*k+2) for k,c in enumerate(pred))
    print(f't={t}: exact {D:+.12e}  series {ser:+.12e}  difference/t^14 = {(D-ser)/t**14:+.3e}')
D=[0,-2,-32,-430,-6256,-Q(290246,3)]; Fs=[0,3,22,Q(375,2),1980,24044]
b=[2*(d-f-Q(1,k+1)) for k,(d,f) in enumerate(zip(D,Fs))]   # 2 log cosh K = -log(1-t^2) = sum t^2k/k
print('int log b:',*b); print('t d/dt   :',*[2*(k+1)*c for k,c in enumerate(b)])

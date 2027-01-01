"""Check character and parity-plane cancellations, indices and reflection."""
from itertools import product
from fractions import Fraction as F
for b in range(8):
    J=lambda f:(b&f).bit_count()%2
    raw=sum(F(J(f),4) for f in range(8))
    assert raw==int(b!=0)
    face=raw-J(7)
    rect=raw-sum(J(f) for f in [1,2,4])
    assert face+rect==-2*int(b==7)
    line=raw-sum(F(J(f),2) for f in (0,2,5,7))
    assert line==int(b==5)
for a in range(4):
    assert sum(F(a in [0,k],2) for k in [1,2,3])==F(a==0)+F(1,2)
def determinant(a,b,c):
    return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3]) for i in range(3))
v,w,Y=(1,0,1),(1,0,-1),(0,2,0)
for i,j,h in [(1,1,4),(1,2,8),(2,1,8),(2,2,16)]:
    assert abs(determinant(tuple(i*x for x in v),tuple(j*x for x in w),Y))==h
for a,b,c in product(range(-5,6),repeat=3):
    l=a+c
    assert (l-c,b,l-a)==(a,b,c)
    assert ((a-c)-l)%2==0
print("PASS cube and four-cover characters, tilted coordinates and level reflection")


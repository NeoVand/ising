"""Exact tests of every cycle subgroup and the numerical constants."""
from fractions import Fraction as F
codes=range(8)
def parity(x):
    return x.bit_count()%2
subgroups=[]
for mask in range(1,256,2):
    W={x for x in codes if mask>>x&1}
    if all(x^y in W for x in W for y in W):
        subgroups.append(W)
assert len(subgroups)==16
def check(weights):
    a=[sum(p/F(len(W)) for p,W in zip(weights,subgroups) if w in W) for w in codes]
    c=[sum(p for p,W in zip(weights,subgroups) if all(not parity(w&f) for w in W)) for f in codes]
    assert all(c[f]==sum((-1)**parity(w&f)*a[w] for w in codes) for f in codes)
    u=[1-x for x in c]
    D=a[3]+a[5]+a[6]
    B=a[7]
    assert sum(u)==8*(1-a[0])
    assert u[7]==2*(1-a[0]-D)
    assert u[1]+u[2]+u[4]==2*(1-a[0]+D+2*B)
for i in range(16):
    check([F(i==j) for j in range(16)])
check([F(i,136) for i in range(1,17)])
q=F(1,10)
k=[x.bit_count() for x in codes]
ell=[2*j*j/(1-2*j*q) for j in k]
first=48+sum(e+2*j*j for j,e in zip(k,ell))/8
face=first+ell[7]/2
rectangle=first+(ell[1]+ell[2]+ell[4])/2
assert first<66 and max(face,rectangle)<90
print("16 subgroups and one nonuniform mixture passed")
print("Coefficients of q^2 for base, face, rectangular bounds:",first,face,rectangle)

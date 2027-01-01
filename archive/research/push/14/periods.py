"""Exact moment checks from square walks, with a=1 after differentiation."""
from math import comb
from fractions import Fraction as F

def moment(j,h):
    # [c^h] integral cos(k1)^j /(1-c cos(k1)-c cos(k2))
    # Independent adjacency powers via exact endpoint counts.
    if h<0:return 0
    s=0
    for i in range(j+1):
        x=j-2*i
        if (h+x)%2==0 and abs(x)<=h:
            s+=comb(j,i)*comb(h,(h+x)//2)**2
    return F(s,2**(h+j))

M=40
I=[[moment(j,h) for h in range(M+1)] for j in range(19)]
for j in range(15):
    for h in range(M+1):
        def m(r,s=0):return I[j+r][h-s] if h>=s else 0
        # (1-X²)(1-c²-2cX+c²X²)
        Q=[(0,0,1),(0,2,-1),(1,1,-2),(2,0,-1),(2,2,2),(3,1,2),(4,2,-1)]
        assert sum(F((2*j+p)*u,2)*m(p-1,q) for p,q,u in Q if 2*j+p)==0
        # (1-4c²) d_a I_j at a=1
        left=-(h+1)*m(0)+4*(h-1)*m(0,2)
        # -X^j(1-cX)(1+2cX) - X^(j+1)(3c-2c²X)
        right=-m(0)-4*m(1,1)+4*m(2,2)
        # subtract derivative of X^j (1-X²)(3c-2c²X)
        right-=sum((j+p)*u*m(p-1,q) for p,q,u in
                   [(0,1,3),(1,2,-2),(2,1,-3),(3,2,2)] if j+p)
        assert left==right,(j,h,left,right)
print('PASS integration by parts and first derivative for j=0..14 through degree 40')


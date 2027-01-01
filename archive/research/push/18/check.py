"""Rational propagation and an independent square-lattice check."""
from fractions import Fraction as F
from math import comb
def check_bounds():
    q=F(1,32)
    a,b=F(25,12), F(9,2)
    u,v=F(16,15),F(5)
    sq=lambda x:x*x/(1-2*x*q)
    trans=lambda x:2*x*(1-x*q)/(1-2*x*q)
    assert trans(1)<=a and sq(1)<=u
    assert trans(a)<=b and max(sq(a),2*u/(1-2*a*q))<=v
    assert max(sq(b),2*v/(1-2*b*q))<=29 and 29*q<1
    for x,y in [(q,2*q),(a*q,a*q+u*q*q),(b*q,2*v*q*q)]:
        p=(1-2*y)*(1-2*x-2*y)-2*x*x
        print('axial, transverse sum, product lower',x,y,p)
        assert p>F(3,5)
    constant=F(5,3)*(1+a*a/2+b*b/4)*F(8,7)
    assert constant<16
    print('overall bound',constant,'< 16')
def check_walk():
    # Exact first-return law, directly rejecting any visit to the origin.
    moves=[(1,0),(0,1),(-1,0),(0,-1)]
    cur={p:2 for p in moves}
    first=[0,0]
    for n in range(2,81):
        nxt={}
        for (x,y),v in cur.items():
            for i,j in moves:
                z=x+i,y+j
                nxt[z]=nxt.get(z,0)+2*v
        first.append(nxt.pop((0,0),0))
        cur=nxt
        def ret(m):
            return 0 if m%2 else comb(m,m//2)**2*2**m
        assert sum(first[j]*ret(n-j) for j in range(2,n+1))==ret(n)
    print('M_0 through M_12', [x//8 for x in first[2:15]], 'reciprocal identity through 80 steps')
if __name__=='__main__':
    check_bounds()
    check_walk()


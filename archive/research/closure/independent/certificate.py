"""Exact rational certificate of a self-avoiding walk bound in the link parameter.

Standard library only. Outward rounding to multiples of 1/10^13 is just
to keep rational arithmetic fast. No input tables are used.
"""
from fractions import Fraction as F
from math import comb
from functools import lru_cache

scale=10**13
def up(a):
    return F(-((-a*scale)//1),scale)

def count_walks(length=10):
    # Fix the first step by symmetry. The stride 32 is larger than twice
    # the walk length, so the integer coding is injective here.
    assert length<=15
    c=[1]+[0]*length
    occ={0,1}
    def visit(k,z):
        c[k]+=6
        if k==length: return
        for w in (z-1,z+1,z-32,z+32,z-1024,z+1024):
            if w not in occ:
                occ.add(w)
                visit(k+1,w)
                occ.remove(w)
    visit(1,1)
    return c

def return_counts(n):
    # R_{2j}=binom(2j,j) * sum_i binom(j,i)^2 binom(2i,i).
    return [comb(2*j,j)*sum(comb(j,i)**2*comb(2*i,i)
              for i in range(j+1)) for j in range(n+1)]

X=F(159,1000)
B=F(1308,1000)
def low(q):
    return 1+q*q*(15+q*q*(310+q*q*7455))

def diagonal():
    n=160
    ret=return_counts(n)
    b=sum(c*X**(2*j) for j,c in enumerate(ret))
    hi=b+(6*X)**(2*n+2)/(1-(6*X)**2)
    assert hi<B and (B-1)/(6*X**2)<F(204,100)
    assert sum(ret[j]*F(15,100)**(2*j) for j in range(4))>F(6,5)
    assert [ret[j]//6 for j in range(1,5)]==[1,15,310,7455]
    assert all(ret[j]%6==0 for j in range(1,5))
    assert b*X>F(20796,10**5)
    print('b(.159) in',float(b),float(hi),'and K in',float(X*b),float(X*hi))

def slab(count,Xhi,blo,n=5000):
    maxprod,maxS,maxrun,maxa=0,0,0,0
    for i in range(n):
        l=F(i,n)
        u=F(i+1,n)
        # α(λ) increases with λ. For fixed λ it is unimodal in b.
        best=min(B,max(blo,u/(1-u))) if u<1 else B
        alpha=up(u*Xhi*best/(u+(1-u)*best)**2)
        q=up((1-l)*Xhi*B/(l+(1-l)*B))
        assert q<=X
        d=up(low(q)+(F(204,100)-low(X))*(q/X)**8)
        t=up(alpha*d)
        assert t<F(21,100)
        # A jump of lattice length l can also pay r**l by charging each
        # microscopic step in its resolvent. The long-jump bound has
        # nonnegative coefficients in q even beyond X.
        r=F(2001,2000)
        R=up(r*alpha*(6/(1-6*q*r)-6*(1+q*r)*low(q*r)))
        # δW row error at most 2e-10. Allow surplus for cavity derivatives.
        a=up(r*(t-t**3/3+2*t**5/15)*F(100001,100000)+F(1,10**6))
        tail=up(R*F(100001,100000)+F(1,10**6))
        run=F(count[10],6)*a**9
        assert run < F(95,100)
        S=1+sum(w*a**j for j,w in enumerate(count[1:10],1))/(1-run)
        assert S<250 and S*tail<F(99,100)
        maxprod=max(maxprod,S*tail)
        maxS=max(maxS,S)
        maxrun=max(maxrun,run)
        maxa=max(maxa,a)
    print('X <=',float(Xhi),'b >=',float(blo),'cells',n)
    print('max block ratio %.10f, max S %.10f, max R*S %.10f, max a %.10f' %
          tuple(map(float,(maxrun,maxS,maxprod,maxa))))

if __name__=='__main__':
    diagonal()
    count=count_walks()
    print('self-avoiding counts',count)
    slab(count,F(15,100),F(1))
    slab(count,X,F(6,5))
    print('Exact checks passed. Total inflated path mass < 25000.')

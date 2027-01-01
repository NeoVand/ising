"""Finite independent check by rational spin sums and bond enumeration.
Physical weights use exp(2J), exp(2h) rational. No floating point.
"""
from fractions import Fraction as F
from itertools import product
from functools import cache
from math import prod
V=63
E=[3,6,24,48,9,18,36]
q={e:F(10+i,8) for i,e in enumerate(E)}
@cache
def subs(mask):
    return [i for i in range(V+1) if i&mask==i]
def bits(mask):
    return [i for i in subs(mask) if i.bit_count()==1]
def edges(B):
    return [e for e in E if e&B==e]
def crossing(B):
    return [e for e in E if 0<e&B<e]
@cache
def envelope(B,S):
    w=0
    for states in product(range(3),repeat=len(edges(B))):
        component=bits(B)[0]
        boundary=0
        for e,a in zip(edges(B),states):
            if a==1:boundary ^= e
        if boundary!=S:continue
        for _ in bits(B):
            for e,a in zip(edges(B),states):
                if a and e&component:component|=e
        if component!=B:continue
        weight=F(1,2**(B.bit_count()-1))
        for e,a in zip(edges(B),states):
            if a==1: weight*=(q[e]-1/q[e])/2
            if a==2: weight*=(q[e]+1/q[e]-2)/2
        w+=weight
    return w

@cache
def fields(B,h,pin):
    return {r:h*prod(q[e] for e in crossing(B) if pin and r&e) for r in bits(B)}
@cache
def powers(B,h,pin,D):
    T=B^D
    return [(plus,prod(q[e] for e in edges(T) if plus&e in (0,e))*prod(fields(B,h,pin)[r] for r in bits(plus))) for plus in subs(T)]
@cache
def Z(B,h,pin=False,D=0):
    return sum(v for _,v in powers(B,h,pin,D))
@cache
def spin(B,h,S):
    assert S&B==S
    return F(sum(v*(-1)**((B^plus)&S).bit_count() for plus,v in powers(B,h,False,0)),Z(B,h))
def cov(B,h,A,C):
    return spin(B,h,A^C)-spin(B,h,A)*spin(B,h,C)
@cache
def tau2(B,h,D,pin=False):
    assert D&B==D
    return 4**D.bit_count()*F(Z(B,h,pin,D),Z(B,h,pin))**2*prod(q[e] for e in edges(B) if e&D)*prod(fields(B,h,pin)[r] for r in bits(D))

n1=n2=n3=n4=n5=n6=0
for h in [F(1),F(11,10),F(6,5),F(9,4)]:
    for B in subs(V):
        for D in subs(B):
            assert tau2(B,h,D,True)<=tau2(V,h,D)
            n1+=1
            assert tau2(V,h,B)>=tau2(V,h,D)*tau2(V,h,B^D)
            n2+=1
        for e in edges(B):
            for a in bits(B):
                assert 0<=cov(B,h,a,e)<=max(spin(B,h,i) for i in bits(e))*sum(cov(B,h,a,i) for i in bits(e))
                n3+=1
        for a in bits(B):
            for b in bits(B):
                S=a|b
                Y=sum(envelope(D,a^b)*tau2(B,h,D) for D in subs(B) if D&S==S)
                assert Y==cov(B,h,a,b)
                n4+=1
        for e in edges(B):
            for f in edges(B):
                if e&f or f<e:continue
                W=e|f
                single=double=0
                for D in subs(B):
                    if (D&e).bit_count()!=(D&f).bit_count() or (D&e).bit_count()!=1:continue
                    A=envelope(D,D&W)
                    if not A: continue
                    T=B^D
                    single+=A*tau2(B,h,D)*spin(T,h,T&e)*spin(T,h,T&f)
                    if bits(e)[0]&D:
                        double+=sum(A*envelope(R,R&W)*tau2(B,h,R|D) for R in subs(T) if R&W==T&W)
                assert single+double==cov(B,h,e,f)
                n5+=1
                a,b=bits(e)
                x,y=bits(f)
                assert double<=cov(B,1,a,x)*cov(B,1,b,y)+cov(B,1,a,y)*cov(B,1,b,x)
                assert single<=max(spin(B,h,i) for i in bits(B))**2*sum(cov(B,h,i,j) for i in bits(e) for j in bits(f))
                n6+=1
print('plus comparison:',n1,'joint deletion:',n2,'spin vs bond:',n3,'one component identity:',n4,'bond covariance identity:',n5,'two branch bounds:',n6)


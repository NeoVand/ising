"""Exact rational checks for the 7/8 pressure envelope. Run with python3."""
from fractions import Fraction as F
from math import factorial, comb

# Rational upper bounds for the two moments on the five bins.
D = [226,807,2169,2753,901]
G = [6704,6083,4300,1544,149]
bounds = [F(1,8),F(1,4),F(1,2),F(1),F(2),F(8)]
rates = [(F(1,5),885),(F(2,5),6861),(F(4,5),56317),(F(3),91335)]

def check_integrals():
    N, Q, m = 2048, 10**10, 12
    den = (2*N)**(2*m)*factorial(2*m)
    coeff = [den//((2*N)**(2*j)*factorial(2*j)) for j in range(m+1)]
    for a,b,d,g in zip(bounds,bounds[1:],D,G):
        sd=sg=0
        for j in range(int(N*a),int(N*b)):
            r=2*j+1
            z=0
            for c in reversed(coeff): z=z*r*r+c
            sd+=1+(Q*r*den**2)//(2*N*z**2)
            sg+=1+(Q*2*N*den**2)//(r*z**2)
        # |(s sech^2 s)''| <= 4+4b and
        # |(sech^2 s/s)''| <= 4/a+4/a^2+2/a^3.
        err=(b-a)/(24*N*N)
        # For s>8 both tails are at most 17 exp(-16) < 2e-6.
        assert sum(F(16)**i/factorial(i) for i in range(41))>8500000
        tail = F(2,10**6) if b==8 else 0
        up=F(sd,N*Q)+(4+4*b)*err+tail
        vp=F(sg,N*Q)+(4/a+4/a**2+2/a**3)*err+tail
        print('moment bounds',a,b,float(up),float(vp))
        assert up<=F(d,10000) and vp<=F(g,10000)

# Polynomial arithmetic in ascending powers over the rationals.
def add(a,b):
    c=[0]*max(len(a),len(b))
    for i,v in enumerate(a): c[i]+=v
    for i,v in enumerate(b): c[i]+=v
    return c

def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c

def numerator(s):
    # 3/4 P_3 - sum e_b P'_b - (1-S) sum d/(y+d/g) + S/(1+128 y)
    a,b=[F(9,4)],[9,1]
    def include(n,m):
        nonlocal a,b
        a,b=add(mul(a,m),mul(n,b)),mul(b,m)
    for t,e in rates:
        include(mul([F(e,100000)],[t*t,-1]),mul([t*t,1],[t*t,1]))
    for d,g in zip(D,G):
        include(mul([F(d,10000)],add(s,[-1])),[F(d,g),1])
    include(s,[1,128])
    return a

def pos(a,l,r=None,depth=0):
    # y=(l+r*z)/(1+z), or y=l+z on the last ray.
    n=len(a)-1
    c=[0]*(n+1)
    for j,w in enumerate(a):
        for k in range(j+1):
            v=w*comb(j,k)*l**(j-k)*(r**k if r!=None else 1)
            if r==None: c[k]+=v
            else:
                for h in range(n-j+1): c[h+k]+=v*comb(n-j,h)
    if min(c)>=0: return [(l,r)]
    assert r!=None and depth<30 and c[0]>=0 and c[-1]>=0, (l,r,c[0],c[-1])
    m=(l+r)/2
    return pos(a,l,m,depth+1)+pos(a,m,r,depth+1)

if __name__=='__main__':
    check_integrals()
    q=[1,F(-1,6),F(1,120),F(-1,5040)]
    S=[0]+mul(q,q)
    assert F(1)-F(9,6)+F(81,120)-F(729,5040)>0
    print('positive intervals',pos(numerator(S),F(0),F(9)))
    print('positive ray',pos(numerator([0]),F(9)))

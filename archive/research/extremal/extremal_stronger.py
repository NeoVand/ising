"""Exact rational checks for the 5/6 and 4/5 pressure envelopes. Run with python3."""
from fractions import Fraction as F
from math import factorial, comb, lcm

# Rational upper bounds for the two moments on the seven bins.
D = [3027,14633,54421,166451,287389,153009,12281]
G = [466972,678395,636910,504180,239802,37874,915]
bounds = list(map(F,['1/16','0.1','0.2','0.4','0.8','1.6','3.2','8']))
def table(x,y): return list(zip(map(F,x.split()),map(F,y.split()),strict=True))

def weights(ghs):
    if not ghs:
        P=[(11,F('.486')),(20,F(5,6)-F(1,16)-F('.486'))]
        D1=table('.1 .25 .35 .75 .85 5 12 15',
            '.00249269 .04828199 .00469021 .15929404 .67964632 5.01121108 2.19050449 2.17749673')
        D2=[]
    else:
        P=[(20,F(4,5)-F(1,16))]
        D1=table('12 18','4.45270068 9.52230928')
        D2=table('.1 .15 .25 .45 .6 1.2 1.5 5 6 12 18',
            '.0000261663 .0002101326 .0027490713 .0104433136 .0519629521 .20608323 1.22909054 3.85040474 15.63138974 44.25369445 13.33964026')
    assert all(t>0 and e>0 for t,e in P+D1+D2)
    assert F(1,16)+sum(e for _,e in P)==(F(4,5) if ghs else F(5,6))
    return P,D1,D2

def check_integrals():
    N, Q, m = 5120, 10**11, 16
    den = (2*N)**(2*m)*factorial(2*m)
    coeff = [den//((2*N)**(2*j)*factorial(2*j)) for j in range(m+1)]
    for a,b,d,g in zip(bounds,bounds[1:],D,G):
        assert (N*a).denominator==(N*b).denominator==1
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
        assert up<=F(d,10**6) and vp<=F(g,10**6)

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

def numerator(s,ghs):
    a,b=[0],[1]
    def include(n,m):
        nonlocal a,b
        a,b=add(mul(a,m),mul(n,b)),mul(b,m)
    P,D1,D2=weights(ghs)
    for t,e in P:
        include([e*t],[t*t,1])
    for t,e in D1:
        include(mul([e],[t*t,-1]),mul([t*t,1],[t*t,1]))
    for t,e in D2:
        include(mul([e*2*t],[t*t,-3]),mul(mul([t*t,1],[t*t,1]),[t*t,1]))
    for d,g in zip(D,G):
        include(mul([F(d,10**6)],add(s,[-1])),[F(d,g),1])
    include(s,[1,512])
    den=lcm(*(v.denominator for v in a))
    return [int(den*v) for v in a]

def pos(a,l,r,depth=0):
    # Substitute y=(l+r*z)/(1+z), homogeneous integer scaling.
    n=len(a)-1
    d=lcm(l.denominator,r.denominator)
    L,R=int(l*d),int(r*d)
    c=[0]*(n+1)
    for j,w in enumerate(a):
        for k in range(j+1):
            v=w*comb(j,k)*L**(j-k)*R**k*d**(n-j)
            for h in range(n-j+1): c[h+k]+=v*comb(n-j,h)
    if min(c)>=0: return 1
    assert depth<30 and c[0]>=0 and c[-1]>=0, (float(l),float(r))
    m=(l+r)/2
    return pos(a,l,m,depth+1)+pos(a,m,r,depth+1)

if __name__=='__main__':
    check_integrals()
    q=[F((-1)**i,factorial(2*i+1)) for i in range(6)]
    S=[0]+mul(q,q)
    b=F('9.8')
    # q(y)>0 on [0,b], by shifting and reversing y.
    assert pos(q,F(0),b)
    for ghs in [False,True]:
        print('GHS',ghs)
        print('positive intervals',pos(numerator(S,ghs),F(0),b))
        print('positive intervals in 1/y',pos(numerator([0],ghs)[::-1],F(0),1/b))
